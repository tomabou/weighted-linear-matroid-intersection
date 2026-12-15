import WMI.SearchBuildInstall

/-!
# Basis separators from the current signed tape

The two orientations of a basis endpoint have ranks 2t+1 (left
source) and 2t (right target). The *same* separator 2t+1 suffices for
both. We scan all ranked records and keep precisely the basis ones.
This is rerun at every epoch, even when the Step-native packed column
permutation is retained, so no assumption about unchanged basis levels
after a successful exchange is required.
-/
namespace WMI.Search.Cuts
open WMI.RAM
variable {b a p n l k q i j r d w g h u v m z : ℕ} {s t y : State b}

structure Key where
  side : Bool
  tag : ℕ
  tier : ℕ
  slot : ℕ

def Key.idx (x : Key) := 2*x.tag+x.side.toNat
def Key.cut (x : Key) := 2*x.tier+1
def Key.inverse (x : Key) (u v : ℕ) := if x.side then v else u

variable {x : Key} {xs : List Key}

def selected (r : ℕ) (xs : List Key) := (xs.filter fun x => decide (x.slot<r)).map Key.cut

structure Source (s : State b) (p a u v d : ℕ) (x : Key) : Prop where
  idx : s.mem (word b p)=word b x.idx
  tier : s.mem (word b (a+4*x.idx))=word b x.tier
  slot : s.mem (word b (x.inverse u v+x.tag))=word b x.slot
  low : p<d
  tape : a+4*x.idx<d
  inverse : x.inverse u v+x.tag<d
  bound : x.slot<2^b

structure Pins (s : State b) (p n a u v r d q w : ℕ) : Prop where
  src : s.reg 60=word b p
  rem : s.reg 61=word b n
  base : s.reg 62=word b a
  left : s.reg 63=word b u
  right : s.reg 64=word b v
  rows : s.reg 65=word b r
  out : s.reg 66=word b d
  header : s.reg 67=word b q
  stride : s.reg 68=word b w
  one : s.reg 69=word b 1
  four : s.reg 70=word b 4

def fetch : List Op :=
  [.load 71 60,.alu .add 60 60 69,.alu .sub 61 61 69,
   .alu .mul 73 71 70,.alu .add 73 62 73,.load 73 73,.alu .add 73 73 73,
   .alu .add 73 73 69,.alu .band 72 71 69,.alu .shr 71 71 69]
def orient : Cmd := .branch 72 (.op (.mov 74 64)) (.op (.mov 74 63))
def inspect : List Op := [.alu .add 74 74 71,.load 74 74,.alu .lt 74 74 65]
def emit : List Op := [.store 66 73,.alu .add 66 66 69,.store 66 67,.alu .add 66 66 69,
  .alu .add 67 67 68]
def step := Cmd.seq (block fetch) (.seq orient
  (.seq (block inspect) (.branch 74 (block emit) .skip)))
def code := Cmd.loop 61 step

theorem indices (small : x.idx<2^b) (big : 1<b) :
    Bin.eval .band (word b x.idx) (word b 1)=word b x.side.toNat ∧
    Bin.eval .shr (word b x.idx) (word b 1)=word b x.tag := by
  have u := big.trans Nat.lt_two_pow_self
  rw [Bin.eval,Bin.eval,word_exact small,word_exact u,Nat.and_one_is_mod,ite_eq_left big,
    Nat.shiftRight_eq_div_pow,pow_one]
  have m : x.idx%2=x.side.toNat := by unfold Key.idx;cases x.side <;> simp
  have d : x.idx/2=x.tag := by unfold Key.idx;cases x.side <;> simp;omega
  rw [m,d];exact ⟨rfl,rfl⟩

theorem fetch_exec (pins : Pins s p (n+1) a u v r d q w) (src : Source s p a u v d x)
    (big : 1<b) (size : n+1<2^b) (fit : d<2^b) :
    let t := execute fetch s
    Pins t (p+1) n a u v r d q w ∧ t.mem=s.mem ∧
      t.reg 71=word b x.tag ∧ t.reg 72=word b x.side.toNat ∧ t.reg 73=word b x.cut := by
  intro t
  have ix := indices (x:=x) (by have := src.tape;omega) big
  refine ⟨⟨?_,?_,pins.base,pins.left,pins.right,pins.rows,pins.out,pins.header,
    pins.stride,pins.one,pins.four⟩,rfl,?_,?_,?_⟩
  · change Bin.eval .add (s.reg 60) (s.reg 69)=_
    rw [pins.src,pins.one,Parser.add]
  · change Bin.eval .sub (s.reg 61) (s.reg 69)=_
    rw [pins.rem,pins.one,Parser.sub (by omega) size,Nat.add_sub_cancel]
  · change Bin.eval .shr (s.mem (s.reg 60)) (s.reg 69)=_
    rw [pins.src,pins.one,src.idx,ix.2]
  · change Bin.eval .band (s.mem (s.reg 60)) (s.reg 69)=_
    rw [pins.src,pins.one,src.idx,ix.1]
  · let h := s.mem (Bin.eval .add (s.reg 62) (Bin.eval .mul (s.mem (s.reg 60)) (s.reg 70)))
    have val : h=word b x.tier := by
      unfold h;rw [pins.base,pins.src,pins.four,src.idx,Trials.mul,Parser.add,
        Nat.mul_comm x.idx,src.tier]
    change Bin.eval .add (Bin.eval .add h h) (s.reg 69)=_
    rw [val,pins.one,Parser.add,Parser.add,Key.cut,two_mul]

theorem pick (pins : Pins s p n a u v r d q w)
    (tag : s.reg 71=word b x.tag) (side : s.reg 72=word b x.side.toNat)
    (cut : s.reg 73=word b x.cut) (big : 1<b) :
    ∃ t k, Exec orient s k t ∧ k≤3 ∧ Pins t p n a u v r d q w ∧
      t.mem=s.mem ∧ t.reg 71=word b x.tag ∧ t.reg 73=word b x.cut ∧
      t.reg 74=word b (x.inverse u v) := by
  cases eq : x.side
  · rw [eq] at side
    rw [Key.inverse,eq]
    exact ⟨_,_,.no side .op,by decide,
      ⟨pins.src,pins.rem,pins.base,pins.left,pins.right,pins.rows,pins.out,pins.header,
        pins.stride,pins.one,pins.four⟩,rfl,tag,cut,pins.left⟩
  · rw [eq] at side
    rw [Key.inverse,eq]
    have nz : s.reg 72≠word b 0 := by rw [side];exact Trials.nz (big.trans Nat.lt_two_pow_self)
    exact ⟨_,_,.yes nz .op,by decide,
      ⟨pins.src,pins.rem,pins.base,pins.left,pins.right,pins.rows,pins.out,pins.header,
        pins.stride,pins.one,pins.four⟩,rfl,tag,cut,pins.right⟩

theorem output (pins : Pins s p n a u v r d q w) (cut : s.reg 73=word b z)
    (fit : d+2<2^b) :
    let t := execute emit s
    Pins t p n a u v r (d+2) (q+w) w ∧ Parser.Frame s t d 2 ∧
      t.mem (word b d)=word b z ∧ t.mem (word b (d+1))=word b q := by
  have vals : Trials.Values s [73,67] [z,q] := ⟨cut,pins.header,trivial⟩
  obtain ⟨data,fr,addr,_⟩ := Trials.store_exec vals pins.out pins.one
    (by decide) (by decide) fit
  intro t
  refine ⟨⟨pins.src,pins.rem,pins.base,pins.left,pins.right,pins.rows,addr,?_,
    pins.stride,pins.one,pins.four⟩,fr,data.1,data.2.1⟩
  change Bin.eval .add (s.reg 67) (s.reg 68)=_
  rw [pins.header,pins.stride,Parser.add]

theorem inspect_exec (pins : Pins s p (n+1) a u v r d q w)
    (src : Source s p a u v d x) (big : 1<b) (size : n+1<2^b) (fit : d<2^b)
    (rows : r<2^b) :
    ∃ t k, Exec orient (execute fetch s) k t ∧ k≤3 ∧
      let y := execute inspect t
      Pins y (p+1) n a u v r d q w ∧ y.mem=s.mem ∧
        y.reg 73=word b x.cut ∧ y.reg 74=word b (if x.slot<r then 1 else 0) := by
  obtain ⟨pre,fr,tag,side,cut⟩ := fetch_exec pins src big size fit
  obtain ⟨t,k,go,price,post,mem,read,rk,adr⟩ := pick pre tag side cut big
  refine ⟨t,k,go,price,
    ⟨post.src,post.rem,post.base,post.left,post.right,post.rows,post.out,post.header,
      post.stride,post.one,post.four⟩,mem.trans fr,rk,?_⟩
  change Bin.eval .lt (t.mem (Bin.eval .add (t.reg 74) (t.reg 71))) (t.reg 65)=_
  rw [adr,read,post.rows,Parser.add,mem,fr,src.slot,Trials.lt src.bound rows]

end WMI.Search.Cuts
