import WMI.SearchLeafMateGate
import WMI.GXEditMeaning

/-! A packed-layout leaf does not assume a preloaded mate oracle. For each
permanent tag this command reads its current inverse basis/free slot,
the signed weight, and the two live prices. Dummies beyond the ground
labels take a real zero-word branch and never read non-existent weights.
Both directed bits are written into one two-word tag record. -/
namespace WMI.Search.LeafCursor.MateTape
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.GX
open WMI.GX.Net.Physical.Book.Link
set_option maxRecDepth 4096
variable {b j n iv wb kb p r real : ℕ} {s t : State b}

def compare : List Op := [.alu .lt 130 115 122]

def prep : List Op :=
  [.alu .add 131 117 115,.load 131 131,.alu .lt 223 131 121,
   .alu .add 131 118 115,.load 220 131,.alu .mul 131 115 127,.alu .add 131 119 131,
   .load 221 131,.alu .add 131 131 126,.load 222 131,.lit 102 0,.lit 230 1]

def liveStore : List Op := [.store 120 101,.alu .add 131 120 124,.store 131 223]
def nilStore : List Op := [.lit 101 0,.store 120 101,.alu .add 131 120 124,.store 131 101]

def body : Cmd := .seq (block compare) (.branch 130
  (.seq (block prep) (.seq MateGate.program (block liveStore))) (block nilStore))

def advance : List Op :=
  [.alu .add 115 115 124,.alu .sub 116 116 124,.alu .add 120 120 125]

def iteration : Cmd := .seq body (block advance)
def code : Cmd := .loop 116 iteration

structure Value where
  slot : ℕ
  weight : Int
  left : Key
  right : Key

def Value.bit (v : Value) (r : ℕ) (isReal side : Bool) :=
  MateGate.gate (decide (v.slot<r)) isReal side v.weight v.left v.right

structure Args (s : State b) (j n iv wb kb p r real : ℕ) : Prop where
  tag : s.reg 115=word b j
  left : s.reg 116=word b n
  inverse : s.reg 117=word b iv
  weights : s.reg 118=word b wb
  keys : s.reg 119=word b kb
  dest : s.reg 120=word b p
  rows : s.reg 121=word b r
  real : s.reg 122=word b real
  one : s.reg 124=word b 1
  two : s.reg 125=word b 2
  four : s.reg 126=word b 4
  eight : s.reg 127=word b 8

structure Reading (s : State b) (j iv wb kb : ℕ) (v : Value) : Prop where
  slot : s.mem (word b (iv+j))=word b v.slot
  liveWt : Signed.dec (s.mem (word b (wb+j)))=v.weight
  liveLP : Signed.dec (s.mem (word b (kb+8*j)))=v.left.p
  liveRP : Signed.dec (s.mem (word b (kb+8*j+4)))=v.right.p
  slotFit : v.slot<2^b
  gapFit : Signed.Fits b (v.left.p-v.right.p)
  wtFit : Signed.Fits b (v.weight-1)

def Output (s : State b) (p : ℕ) (l r : Bool) : Prop :=
  s.mem (word b p)=word b l.toNat ∧ s.mem (word b (p+1))=word b r.toNat

abbrev Frame (s t : State b) (p n : ℕ) := ∀ z : Word b, z.val<p ∨ p+n≤z.val → t.mem z=s.mem z

private theorem Bounded.signed {p : Word b} {x : Int} (h : Signed.dec p=x) : p=Signed.enc b x := by
  rw [←h,Edit.enc_dec]

theorem prep_exec {v : Value} (A : Args s j n iv wb kb p r real)
    (I : Reading s j iv wb kb v) (hf : r<2^b) :
    let t := execute prep s
    Signed.Pair t v.left v.right v.weight (decide (v.slot<r)) ∧ t.reg 102=word b 0 ∧
      t.reg 230=word b 1 ∧ t.mem=s.mem := by
  intro t
  have aW : t.reg 220=Signed.enc b v.weight := by
    change s.mem (Bin.eval .add (s.reg 118) (s.reg 115))=_
    rw [A.weights,A.tag,wAdd,Bounded.signed I.liveWt]
  let addr := Bin.eval .add (s.reg 119) (Bin.eval .mul (s.reg 115) (s.reg 127))
  have A' : addr=word b (kb+8*j) := by unfold addr;rw [A.keys,A.tag,A.eight,wMul,wAdd,Nat.mul_comm j 8]
  have aL : t.reg 221=Signed.enc b v.left.p := by
    change s.mem addr=_
    rw [A',Bounded.signed I.liveLP]
  have aR : t.reg 222=Signed.enc b v.right.p := by
    change s.mem (Bin.eval .add addr (s.reg 126))=_
    rw [A',A.four,wAdd,Bounded.signed I.liveRP]
  have aB : t.reg 223=word b (Bool.toNat (decide (v.slot<r))) := by
    change Bin.eval .lt (s.mem (Bin.eval .add (s.reg 117) (s.reg 115))) (s.reg 121)=_
    rw [A.inverse,A.tag,A.rows,wAdd,I.slot,Bin.eval,word_exact hf,word_exact I.slotFit]
    by_cases h : v.slot<r <;> simp [h]
  exact ⟨⟨aW,aL,aR,aB⟩,rfl,rfl,rfl⟩

theorem bit_true (v : Value) (r : ℕ) :
    v.bit r true true=decide (v.slot<r) := by simp [Value.bit,MateGate.gate]

theorem body_saves (z : Reg) (h : z.val<100 ∨ 132≤z.val ∧ z.val<220 ∨ 230<z.val ∨
    103≤z.val ∧ z.val<130) : Rows.saves z body=true := by
  have ne (x : Reg) (hx : x=101 ∨ x=102 ∨ x=130 ∨ x=131 ∨ 220≤x.val∧x.val≤230) : z≠x := by
    intro E;subst x
    simp only [Fin.ext_iff] at hx
    omega
  simp [body,compare,prep,liveStore,nilStore,MateGate.program,MateGate.trim,Signed.eligible,
    Rows.saves,Rows.silent,block,ne 101 (by decide),ne 102 (by decide),ne 130 (by decide),ne 131 (by decide),
    ne 220 (by decide),ne 221 (by decide),ne 222 (by decide),ne 223 (by decide),
    ne 225 (by decide),ne 226 (by decide),ne 227 (by decide),ne 228 (by decide),ne 229 (by decide),
    ne 230 (by decide)]

theorem body_exec {v : Value} (A : Args s j n iv wb kb p r real)
    (I : j<real → Reading s j iv wb kb v)
    (fit : p+2≤2^b) (bits : 1<2^b) (fj : j<2^b) (fr : r<2^b) (re : real<2^b) :
    ∃ t k, Exec body s k t ∧ k≤31 ∧
      Output t p (v.bit r (decide (j<real)) false) (v.bit r (decide (j<real)) true) ∧ Frame s t p 2 := by
  let u := execute compare s
  have h : u.reg 130=word b (if j<real then 1 else 0) := by
    change Bin.eval .lt (s.reg 115) (s.reg 122)=_
    rw [A.tag,A.real,Bin.eval,word_exact fj,word_exact re]
  have P : (word b p).val=p := word_exact (by omega)
  have PN : (word b (p+1)).val=p+1 := word_exact (by omega)
  have ne : word b p≠word b (p+1) := fun E => by have h := congrArg Fin.val E;rw [P,PN] at h;omega
  have keep (z : State b) (A' : z.mem=s.mem) (l r' : ℕ) :
      Frame s (((z.write (word b p) (word b l)).write (word b (p+1)) (word b r'))) p 2 := by
    intro a h
    rw [State.write_ne _ _ (fun E => by rw [E,PN] at h;omega),
      State.write_ne _ _ (fun E => by rw [E,P] at h;omega),A']
  by_cases yes : j<real
  · let z := execute prep u
    have B : Args u j n iv wb kb p r real :=
      ⟨A.tag,A.left,A.inverse,A.weights,A.keys,A.dest,A.rows,A.real,A.one,A.two,A.four,A.eight⟩
    have F : Reading u j iv wb kb v := by
      let z := I yes
      exact ⟨z.slot,z.liveWt,z.liveLP,z.liveRP,z.slotFit,z.gapFit,z.wtFit⟩
    obtain ⟨M,side,constant,mem⟩ := prep_exec B F fr
    let t := execute MateGate.trim (execute Signed.eligible z)
    obtain ⟨gate,tm,out⟩ := MateGate.exec (side:=false) (real:=true) M side constant bits F.gapFit F.wtFit
    have tm' : t.mem=s.mem := tm.trans mem
    have live : t.reg 223=word b (decide (v.slot<r)).toNat := M.matched
    have Q := out
    change t.reg 101=word b (v.bit r true false).toNat at Q
    let y := execute liveStore t
    have memY : y.mem=((t.write (word b p) (word b (v.bit r true false).toNat)).write
        (word b (p+1)) (word b (decide (v.slot<r)).toNat)).mem := by
      change ((t.write (t.reg 120) (t.reg 101)).write
        (Bin.eval .add (t.reg 120) (t.reg 124)) (t.reg 223)).mem=_
      rw [show t.reg 120=_ from A.dest,show t.reg 124=_ from A.one,Q,live,wAdd]
    have nz : u.reg 130≠word b 0 := by rw [h,ite_eq_left yes];exact wNonzero bits (by decide)
    refine ⟨y,31,.seq (block_exec _ _) (.yes nz (.seq (block_exec _ _) (.seq gate (block_exec _ _)))),
      by decide,?_,?_⟩
    · unfold Output
      rw [memY,State.write_ne _ _ ne,State.write_eq,State.write_eq,decide_eq_true yes,bit_true]
      exact ⟨rfl,rfl⟩
    · intro a ha
      rw [memY]
      exact keep t tm' _ _ a ha
  · let y := execute nilStore u
    have memY : y.mem=((s.write (word b p) (word b 0)).write
        (word b (p+1)) (word b 0)).mem := by
      change ((s.write (s.reg 120) (word b 0)).write
        (Bin.eval .add (s.reg 120) (s.reg 124)) (word b 0)).mem=_
      rw [A.dest,A.one,wAdd]
    have zz : u.reg 130=word b 0 := by rw [h,ite_eq_right yes]
    refine ⟨y,6,.seq (block_exec _ _) (.no zz (block_exec _ _)),by decide,?_,?_⟩
    · unfold Output
      rw [memY,State.write_ne _ _ ne,State.write_eq,State.write_eq,decide_eq_false yes]
      exact ⟨rfl,rfl⟩
    · intro a ha
      rw [memY]
      exact keep s rfl _ _ a ha

def Input (s : State b) (j n iv wb kb real : ℕ) (val : ℕ→Value) : Prop :=
  ∀ a<n, j+a<real → Reading s (j+a) iv wb kb (val (j+a))

def Tape (s : State b) (j n p r real : ℕ) (val : ℕ→Value) : Prop :=
  ∀ a<n, Output s (p+2*a) ((val (j+a)).bit r (decide (j+a<real)) false)
    ((val (j+a)).bit r (decide (j+a<real)) true)

structure Room (b j n iv wb kb p r real : ℕ) : Prop where
  bits : 1<2^b
  count : n<2^b
  idx : j+n≤2^b
  rows : r<2^b
  realFit : real<2^b
  fit : p+2*n≤2^b
  invLo : iv+real≤p
  wtLo : wb+real≤p
  keyLo : kb+8*real≤p

theorem code_saves (z : Reg) (h :
    (z.val<100 ∨ 132≤z.val∧z.val<220 ∨ 230<z.val ∨ 103≤z.val∧z.val<130) ∧
    z≠115 ∧ z≠116 ∧ z≠120) :
    Rows.saves z code=true := by
  simp [code,iteration,advance,block,Rows.saves,Rows.silent,body_saves z h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem write {V : ℕ→Value}
    (A : Args s j n iv wb kb p r real) (I : Input s j n iv wb kb real V)
    (R : Room b j n iv wb kb p r real) :
    ∃ t k, Exec code s k t ∧ k≤1+36*n ∧ Tape t j n p r real V ∧ Frame s t p (2*n) := by
  induction n generalizing j p s with
  | zero =>
    exact ⟨s,1,.stop A.left,by simp,fun i h=>False.elim (Nat.not_lt_zero i h),fun _ _=>rfl⟩
  | succ n ih =>
    have hfit := R.fit
    have hcount := R.count
    have hidx := R.idx
    have hi := R.invLo
    have hw := R.wtLo
    have hk := R.keyLo
    have I₀ : j<real → Reading s j iv wb kb (V j) := by
      intro h; simpa only [Nat.add_zero] using I 0 (Nat.succ_pos _) (by simpa using h)
    obtain ⟨z,k,first,bill,out,fr⟩ := body_exec A I₀ (by omega) R.bits (by omega) R.rows R.realFit
    have pins (x : Reg) (h : 103≤x.val ∧ x.val<130) := Rows.saved first x (body_saves x (.inr (.inr (.inr h))))
    let u := execute advance z
    have A' : Args u (j+1) n iv wb kb (p+2) r real := by
      refine ⟨?_,?_,(pins 117 (by decide)).trans A.inverse,(pins 118 (by decide)).trans A.weights,
        (pins 119 (by decide)).trans A.keys,?_,(pins 121 (by decide)).trans A.rows,
        (pins 122 (by decide)).trans A.real,(pins 124 (by decide)).trans A.one,
        (pins 125 (by decide)).trans A.two,(pins 126 (by decide)).trans A.four,
        (pins 127 (by decide)).trans A.eight⟩
      · change Bin.eval .add (z.reg 115) (z.reg 124)=_
        rw [pins 115 (by decide),pins 124 (by decide),A.tag,A.one,wAdd]
      · change Bin.eval .sub (z.reg 116) (z.reg 124)=_
        rw [pins 116 (by decide),pins 124 (by decide),A.left,A.one,wSub hcount (Nat.succ_pos _)]
        rfl
      · change Bin.eval .add (z.reg 120) (z.reg 125)=_
        rw [pins 120 (by decide),pins 125 (by decide),A.dest,A.two,wAdd]
    have eq : u.mem=z.mem := rfl
    have I' : Input u (j+1) n iv wb kb real V := by
      intro a ha ra
      have E : j+(1+a)=j+1+a := by omega
      have val := I (1+a) (by omega) (by rw [E];exact ra)
      rw [E] at val
      have same (d' : ℕ) (h : d'<p) : u.mem (word b d')=s.mem (word b d') :=
        (congrFun eq _).trans (fr _ (.inl (by rw [word_exact (by omega)];exact h)))
      exact ⟨(same _ (by omega)).trans val.slot,
        (congrArg Signed.dec (same _ (by omega))).trans val.liveWt,
        (congrArg Signed.dec (same _ (by omega))).trans val.liveLP,
        (congrArg Signed.dec (same _ (by omega))).trans val.liveRP,
        val.slotFit,val.gapFit,val.wtFit⟩
    obtain ⟨t,l,tail,paid,data,F⟩ := ih A' I'
      ⟨R.bits,by omega,by omega,R.rows,R.realFit,by omega,by omega,by omega,by omega⟩
    refine ⟨t,1+(k+3)+1+l,.more (A.left ▸ wNonzero hcount (Nat.succ_pos _))
      (.seq first (block_exec _ _)) tail,?_,?_,fun a h => (F a (by omega)).trans (fr a (by omega))⟩
    · omega
    · intro a ha
      cases a with
      | zero =>
        simp only [Nat.mul_zero,Nat.add_zero]
        have p0 : (word b p).val=p := word_exact (by omega)
        have p1 : (word b (p+1)).val=p+1 := word_exact (by omega)
        exact ⟨(F _ (.inl (by rw [p0];omega))).trans out.1,
          (F _ (.inl (by rw [p1];omega))).trans out.2⟩
      | succ a =>
        have A := data a (by omega)
        rw [show p+2*(a+1)=p+2+2*a by rw [Nat.mul_succ];omega,
          show j+(a+1)=j+1+a by omega]
        exact A

end WMI.Search.LeafCursor.MateTape
