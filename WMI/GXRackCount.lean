import WMI.GXRack
import WMI.CostCounter
import WMI.PackedWalk

/-! Native packet counts, price width and selector stride. It discovers
the physical word width from the all-one word; no width advice or
division instruction is used. The packet loops only subtract (b). -/
namespace WMI.GX.Net.Physical.RackCount
open WMI.RAM WMI.Packed.Walk WMI.Packed.Rows WMI.GX.Net.Lane
local notation "CS" => WMI.Cost.Counter.shift
variable {b r n x j v : ℕ} {s t : State b}

def scan := Cmd.loop 188 (block CS)
def init : List Op := [.lit 201 1,.lit 188 0,.alu .sub 188 188 201,.alu .shr 188 188 201,.lit 190 0]
def getWidth : List Op := [.alu .add 136 190 201,.mov 188 190,.alu .shr 188 188 201,.lit 190 0]
def getStride : List Op := [.alu .shl 1 201 190,.lit 2 5,.alu .mul 188 102 2,
  .alu .add 188 188 201,.alu .shr 188 188 201,.lit 190 0]
def getPlanes : List Op := [.alu .add 135 190 190,.lit 2 4,.alu .add 135 135 2]

def prep (src : Reg) : List Op :=
  [.lit 2 1,.alu .sub 5 136 2,.alu .add 3 src 5,.lit 4 0,.alu .lt 6 5 3]
def step : List Op := [.alu .sub 3 3 136,.alu .add 4 4 2,.alu .lt 6 5 3]
def loop := Cmd.loop 6 (block step)
def count (src dst : Reg) := Cmd.seq (block (prep src)) (.seq loop (.op (.mov dst 4)))
def parameters := Cmd.seq (block init) (.seq scan (.seq (block getWidth) (.seq scan
  (.seq (block getStride) (.seq scan (block getPlanes))))))
def code := Cmd.seq parameters (.seq (count 140 133) (count 102 134))

private theorem shift {x : ℕ} (h : x<2^b) (hb : 1<b) :
    Bin.eval .shr (word b x) (word b 1)=word b (x/2) := by
  rw [Bin.eval,word_exact h,word_exact (hb.trans Nat.lt_two_pow_self),ite_eq_left hb,
    Nat.shiftRight_eq_div_pow,pow_one]

private theorem lt {x y : ℕ} (hx : x<2^b) (hy : y<2^b) :
    Bin.eval .lt (word b x) (word b y)=word b (if x<y then 1 else 0) := by
  rw [Bin.eval,word_exact hx,word_exact hy]

private theorem oneBits {b : ℕ} (hb : 0<b) : (2^b-1).log2=b-1 := by
  apply (Nat.log2_eq_iff (by have h : 1<2^b := Nat.one_lt_two_pow (by omega);omega)).2
  constructor
  · have h : 2^(b-1)<2^b := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  · rw [show b-1+1=b by omega]
    have := Nat.two_pow_pos b
    omega

private theorem allOnes (hb : 1<b) : Bin.eval .sub (word b 0) (word b 1)=word b (2^b-1) := by
  rw [Bin.eval,word_exact (hb.trans Nat.lt_two_pow_self),word_val,Nat.zero_mod,Nat.zero_add]

private structure Q (s : State b) (x j : ℕ) : Prop where
  width : s.reg 136=word b b
  one : s.reg 2=word b 1
  limit : s.reg 5=word b (b-1)
  rem : s.reg 3=word b x
  quot : s.reg 4=word b j
  flag : s.reg 6=word b (if b≤x then 1 else 0)

private theorem exchange (I : Q s x j) (hb : 1<b) (hf : x<2^b) (h : b≤x) :
    Q (execute step s) (x-b) (j+1) := by
  have hx : (execute step s).reg 3=word b (x-b) := by
    change Bin.eval .sub (s.reg 3) (s.reg 136)=_
    rw [I.rem,I.width,wSub hf h]
  refine ⟨I.width,I.one,I.limit,hx,?_,?_⟩
  · change Bin.eval .add (s.reg 4) (s.reg 2)=_
    rw [I.quot,I.one,wAdd]
  · change Bin.eval .lt (s.reg 5) ((execute step s).reg 3)=_
    rw [I.limit,hx,lt (by have := Nat.lt_two_pow_self (n:=b);omega) (by omega)]
    congr 1
    split_ifs <;> omega

private theorem divide (I : Q s x j) (hb : 1<b) (hf : x<2^b) :
    ∃ t, Exec loop s (5*(x/b)+1) t ∧ t.reg 4=word b (j+x/b) ∧ t.mem=s.mem := by
  induction x using Nat.strong_induction_on generalizing j s with
  | h x ih =>
    by_cases H : b≤x
    · obtain ⟨t,E,T,M⟩ := ih (x-b) (by omega) (exchange I hb hf H) (by omega)
      have hz : s.reg 6≠word b 0 := by rw [I.flag,ite_eq_left H];exact wNonzero (hb.trans Nat.lt_two_pow_self) (by decide)
      rw [Nat.div_eq_sub_div (by omega : 0<b) H]
      refine ⟨t,?_,?_,M⟩
      · rw [show 5*((x-b)/b+1)+1=1+step.length+1+(5*((x-b)/b)+1) by change _=1+3+1+_;omega]
        exact .more hz (block_exec _ _) E
      · rwa [show j+((x-b)/b+1)=j+1+(x-b)/b by omega]
    · rw [Nat.div_eq_of_lt (by omega : x<b)]
      exact ⟨s,.stop (by rw [I.flag,ite_eq_right H]),by simpa only [Nat.add_zero] using I.quot,rfl⟩

private theorem input (src : Reg) (srcOk : src=102 ∨ src=140)
    (S : s.reg src=word b n) (B : s.reg 136=word b b)
    (hb : 1<b) (hf : n+b<2^b) : Q (execute (prep src) s) (n+b-1) 0 := by
  have f : b<2^b := Nat.lt_two_pow_self
  have M : Bin.eval .sub (s.reg 136) (word b 1)=word b (b-1) := by rw [B,wSub f (by omega)]
  have N : Bin.eval .add (s.reg src) (Bin.eval .sub (s.reg 136) (word b 1))=word b (n+b-1) := by
    rw [S,M,wAdd];congr 1;omega
  have R : (execute (prep src) s).reg 3=word b (n+b-1) := by
    rcases srcOk with rfl|rfl <;> exact N
  have L : (execute (prep src) s).reg 5=word b (b-1) := by
    rcases srcOk with rfl|rfl <;> exact M
  refine ⟨?_,?_,L,R,?_,?_⟩
  · rcases srcOk with rfl|rfl <;> exact B
  · rcases srcOk with rfl|rfl <;> rfl
  · rcases srcOk with rfl|rfl <;> rfl
  · change Bin.eval .lt ((execute (prep src) s).reg 5) ((execute (prep src) s).reg 3)=_
    rw [L,R,lt (by omega) (by omega)]
    congr 1
    split_ifs <;> omega

theorem count_exec {src dst : Reg} (srcOk : src=102 ∨ src=140)
    (S : s.reg src=word b n) (B : s.reg 136=word b b)
    (hb : 1<b) (hf : n+b<2^b) :
    ∃ t, Exec (count src dst) s (7+5*packets n b) t ∧
      t.reg dst=word b (packets n b) ∧ t.mem=s.mem := by
  obtain ⟨t,E,R,M⟩ := divide (input src srcOk S B hb hf) hb (by omega)
  refine ⟨t.put dst (t.reg 4),?_,?_,M⟩
  · rw [show 7+5*packets n b=(prep src).length+(5*((n+b-1)/b)+1+1) by
      unfold packets;change _=5+_;omega]
    exact .seq (block_exec _ _) (.seq E Exec.op)
  · rw [State.put_eq,R,Nat.zero_add];rfl

private theorem widthStart (hb : 1<b) :
    WMI.Cost.Counter.Scanning (execute init s) (2^b-1) 0 := by
  have p := Nat.two_pow_pos b
  refine ⟨rfl,rfl,?_⟩
  change Bin.eval .shr (Bin.eval .sub (word b 0) (word b 1)) (word b 1)=_
  rw [allOnes hb,shift (by omega) hb]

private theorem strideStart (T : t.reg 190=word b (2^b-1).log2) (one : t.reg 201=word b 1) (hb : 1<b) :
    WMI.Cost.Counter.Scanning (execute getWidth t) (b-1) 0 ∧
    (execute getWidth t).reg 136=word b b := by
  rw [oneBits (by omega)] at T
  have B : (execute getWidth t).reg 136=word b b := by
    change Bin.eval .add (t.reg 190) (t.reg 201)=_
    rw [T,one,wAdd,show b-1+1=b by omega]
  refine ⟨⟨rfl,?_,?_⟩,B⟩
  · exact one
  · change Bin.eval .shr (t.reg 190) (t.reg 201)=_
    rw [T,one,shift (by have := Nat.lt_two_pow_self (n:=b);omega) hb]

private theorem planesStart (cnt : t.reg 190=word b (b-1).log2)
    (one : t.reg 201=word b 1) (rows : t.reg 102=word b r)
    (hb : 1<b) (hR : 5*r+1<2^b) :
    WMI.Cost.Counter.Scanning (execute getStride t) (5*r+1) 0 ∧
    (execute getStride t).reg 1=word b (2^((b-1).log2)) := by
  have hlog := (Nat.log2_le_self (b-1)).trans_lt (show b-1<b by omega)
  refine ⟨⟨rfl,one,?_⟩,?_⟩
  · change Bin.eval .shr (Bin.eval .add (Bin.eval .mul (t.reg 102) (word b 5)) (t.reg 201)) (t.reg 201)=_
    rw [rows,one,wMul,wAdd,Nat.mul_comm r 5,shift hR hb]
  · change Bin.eval .shl (t.reg 201) (t.reg 190)=_
    rw [one,cnt,Bin.eval,word_exact (hb.trans Nat.lt_two_pow_self),
      word_exact (hlog.trans Nat.lt_two_pow_self),ite_eq_left hlog,Nat.shiftLeft_eq,one_mul]

private theorem silentScan (j : Reg) (h : j≠188 ∧ j≠190) : saves j scan=true := by
  simp [scan,saves,silent,block,WMI.Cost.Counter.shift,h.1,h.2]

private theorem scan_exact (H : WMI.Cost.Counter.Scanning s x 0)
    (hb : 1<b) (hf : x<2^b) :
    ∃ t, Exec scan s (4*x.log2+1) t ∧ t.reg 190=word b x.log2 ∧
      t.reg 201=word b 1 ∧ t.mem=s.mem := by
  obtain ⟨u,E,T,M⟩ := WMI.Cost.Counter.scan H hb hf
  exact ⟨u,E,by simpa only [Nat.zero_add] using T,
    (saved E _ (silentScan _ (by decide))).trans H.one,M⟩

theorem parameters_exec (rows : s.reg 102=word b r) (hb : 1<b)
    (hR : 5*r+1<2^b) :
    ∃ t k, Exec parameters s k t ∧ k≤32*b+35 ∧
      t.reg 136=word b b ∧ t.reg 135=word b (planes r) ∧
      t.reg 1=word b (2^((b-1).log2)) ∧ t.mem=s.mem := by
  have h₀ : 2^b-1<2^b := by have := Nat.two_pow_pos b;omega
  obtain ⟨u,Eu,Lu,uOne,Mu⟩ := scan_exact (widthStart (s:=s) hb) hb h₀
  obtain ⟨H,Width⟩ := strideStart Lu uOne hb
  obtain ⟨v,Ev,Lv,vOne,Mv⟩ := scan_exact H hb (by have := Nat.lt_two_pow_self (n:=b);omega)
  have vr : v.reg 102=word b r := by
    rw [saved Ev _ (by decide)]
    change u.reg 102=_
    rw [saved Eu _ (by decide)]
    exact rows
  obtain ⟨I,Stride⟩ := planesStart Lv vOne vr hb hR
  obtain ⟨w,Ew,Lw,_,Mw⟩ := scan_exact I hb hR
  let t := execute getPlanes w
  have W : t.reg 136=word b b := by
    change w.reg 136=_
    rw [saved Ew _ (by decide)]
    change v.reg 136=_
    exact (saved Ev _ (by decide)).trans Width
  have P : t.reg 135=word b (planes r) := by
    change Bin.eval .add (Bin.eval .add (w.reg 190) (w.reg 190)) (word b 4)=_
    rw [Lw,wAdd,wAdd]
    unfold planes
    congr 1
    omega
  have S : t.reg 1=word b (2^((b-1).log2)) := by
    change w.reg 1=_
    exact (saved Ew _ (by decide)).trans Stride
  have E : Exec parameters s _ t :=
    .seq (block_exec _ _) (.seq Eu (.seq (block_exec _ _) (.seq Ev
      (.seq (block_exec _ _) (.seq Ew (block_exec _ _))))))
  have P₀ : (5*r+1).log2<b := (Nat.log2_lt (by omega)).2 hR
  have P₁ := Nat.log2_le_self (b-1)
  rw [oneBits (by omega)] at E
  refine ⟨t,_,E,?_,W,P,S,?_⟩
  · change 5+(4*(b-1)+1+(4+(4*(b-1).log2+1+(6+(4*(5*r+1).log2+1+3)))))≤_
    omega
  · exact Mw.trans (Mv.trans Mu)

structure Header (s : State b) (r n : ℕ) : Prop where
  big : 1<b
  free : (s.reg 133).val=packets n b
  basic : (s.reg 134).val=packets r b
  planes : (s.reg 135).val=planes r
  width : (s.reg 136).val=b
  stride : (s.reg 1).val=2^((b-1).log2)

theorem execution (rows : s.reg 102=word b r) (cols : s.reg 140=word b n)
    (hb : 1<b) (hR : 5*r+1<2^b) (hr : r+b<2^b) (hn : n+b<2^b)
    (hpl : planes r<2^b) :
    ∃ t k, Exec code s k t ∧ k≤42*b+5*n+5*r+49 ∧ Header t r n ∧ t.mem=s.mem ∧
      ∀ j, saves j code=true → t.reg j=s.reg j := by
  obtain ⟨u,k,E,Ek,U,P,S,Mu⟩ := parameters_exec rows hb hR
  have uc : u.reg 140=word b n := (saved E _ (by decide)).trans cols
  obtain ⟨v,V,A,Mv⟩ := count_exec (dst:=133) (Or.inr rfl) uc U hb hn
  have vr : v.reg 102=word b r :=
    (saved V _ (by decide)).trans ((saved E _ (by decide)).trans rows)
  have vw : v.reg 136=word b b := (saved V _ (by decide)).trans U
  obtain ⟨t,T,C,Mt⟩ := count_exec (dst:=134) (Or.inl rfl) vr vw hb hr
  have go := Exec.seq E (Exec.seq V T)
  refine ⟨t,_,go,?_,⟨hb,?_,?_,?_,?_,?_⟩,Mt.trans (Mv.trans Mu),fun j h => saved go j h⟩
  · have hn' := Nat.div_le_self (n+b-1) b
    have hr' := Nat.div_le_self (r+b-1) b
    unfold packets
    omega
  · rw [saved T 133 (by decide),A]
    unfold packets
    exact word_exact ((Nat.div_le_self _ _).trans_lt (by omega : n+b-1<2^b))
  · rw [C]
    unfold packets
    exact word_exact ((Nat.div_le_self _ _).trans_lt (by omega : r+b-1<2^b))
  · rw [saved T 135 (by decide),saved V 135 (by decide),P,word_exact hpl]
  · rw [saved T 136 (by decide),vw,word_exact Nat.lt_two_pow_self]
  · rw [saved T 1 (by decide),saved V 1 (by decide),S,
      word_exact (Nat.pow_lt_pow_right (by decide) ((Nat.log2_le_self (b-1)).trans_lt (by omega)))]

end WMI.GX.Net.Physical.RackCount
