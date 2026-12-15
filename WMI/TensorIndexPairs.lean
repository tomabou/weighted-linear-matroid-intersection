import WMI.TensorDivide
import WMI.CostMergeCounted

/-! A fixed RAM scan of a counted tape of selected columns, emitting physical
packet/lane coordinates in the same order into a disjoint compact scratch band. -/
namespace WMI.TensorPrune.IndexPairs
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost.Merge
variable {b : ℕ} {s : State b}

def init : List Op := [.lit 219 1, .load 218 215, .alu .add 215 215 219]
def pull : List Op := [.load 240 215]
def emit : List Op :=
  [.store 216 243,.alu .add 216 216 219,.store 216 244,.alu .add 216 216 219,
    .alu .add 215 215 219,.alu .sub 218 218 219]
def step : Cmd := .seq (block pull) (.seq Divide.whole (block emit))
def loop : Cmd := .loop 218 step
def code : Cmd := .seq (block init) loop

def Pairs (s : State b) (dst L : ℕ) (xs : List ℕ) : Prop :=
  Tape s dst (xs.flatMap fun x => [x/L,x%L])

structure Args (s : State b) (src dst L n : ℕ) : Prop where
  src : s.reg 215=word b src
  dst : s.reg 216=word b dst
  remaining : s.reg 218=word b n
  one : s.reg 219=word b 1
  divisor : s.reg 242=word b L

structure Room (b src dst n : ℕ) : Prop where
  read : src+n<2^b
  write : dst+2*n<2^b
  separate : src+n≤dst ∨ dst+2*n≤src
  bits : 1<b

theorem one {src dst L x n : ℕ} (A : Args s src dst L (n+1))
    (hx : s.mem (word b src)=word b x) (hX : x<2^b)
    (hL : 0<L) (hLf : L<2^b) (R : Room b src dst (n+1)) :
    ∃ t k, Exec step s k t ∧ k≤17*b+14 ∧ Args t (src+1) (dst+2) L n ∧
      t.mem (word b dst)=word b (x/L) ∧
      t.mem (word b (dst+1))=word b (x%L) ∧ Frame s t dst 2 := by
  let u := execute pull s
  have hval : u.reg 240=word b x := by
    change s.mem (s.reg 215) = _
    rw [A.src,hx]
  have hdiv : u.reg 242=word b L := A.divisor
  obtain ⟨v,k,he,hk,hA,hm⟩ := Divide.exec_whole hval hdiv R.bits hX hL hLf
  have hv (z : Reg) (hz : z.val < 240) : v.reg z = u.reg z :=
    Rows.saved he z (Divide.saves z (.inl hz))
  have h215 : v.reg 215=word b src := (hv _ (by decide)).trans A.src
  have h216 : v.reg 216=word b dst := (hv _ (by decide)).trans A.dst
  have h218 : v.reg 218=word b (n+1) := (hv _ (by decide)).trans A.remaining
  have h219 : v.reg 219=word b 1 := (hv _ (by decide)).trans A.one
  let t := execute emit v
  have hwrite : t.mem = ((v.write (word b dst) (word b (x/L))).write
        (word b (dst+1)) (word b (x%L))).mem := by
    change ((v.write (v.reg 216) (v.reg 243)).write
      (Bin.eval .add (v.reg 216) (v.reg 219)) (v.reg 244)).mem = _
    rw [h216,h219,hA.quot,hA.rest,wAdd]
  refine ⟨t,_,.seq (block_exec _ _) (.seq he (block_exec _ _)),?_,⟨?_,?_,?_,h219,hA.divisor⟩,?_,?_,?_⟩
  · have : pull.length=1 := rfl
    have : emit.length=6 := rfl
    omega
  · change Bin.eval .add (v.reg 215) (v.reg 219) = _
    rw [h215,h219,wAdd]
  · change Bin.eval .add (Bin.eval .add (v.reg 216) (v.reg 219)) (v.reg 219) = _
    rw [h216,h219,wAdd,wAdd]
  · change Bin.eval .sub (v.reg 218) (v.reg 219) = _
    have hr := R.read
    rw [h218,h219,wSub (by omega : n+1<2^b) (by omega : 1≤n+1)]
    rfl
  · rw [hwrite,State.write_ne,State.write_eq]
    have hw := R.write
    intro hh
    have hh' := congrArg Fin.val hh
    rw [word_exact (by omega),word_exact (by omega)] at hh'
    omega
  · rw [hwrite,State.write_eq]
  · intro a ha
    have hf := R.write
    have h0 : a ≠ word b dst := by
      intro e
      rw [e,word_exact (by omega)] at ha
      omega
    have h1 : a ≠ word b (dst+1) := by
      intro e
      rw [e,word_exact (by omega)] at ha
      omega
    rw [hwrite,State.write_ne _ _ h1,State.write_ne _ _ h0,hm]
    rfl

theorem iterate {src dst L : ℕ} {xs : List ℕ}
    (A : Args s src dst L xs.length) (H : Tape s src xs)
    (R : Room b src dst xs.length)
    (hX : ∀ x ∈ xs, x<2^b) (hL : 0<L) (hLf : L<2^b) :
    ∃ t k, Exec loop s k t ∧ k≤(17*b+16)*xs.length+1 ∧
      Pairs t dst L xs ∧ Frame s t dst (2*xs.length) := by
  induction xs generalizing s src dst with
  | nil =>
    exact ⟨s,1,.stop A.remaining,by simp,by trivial,fun _ _ => rfl⟩
  | cons x xs ih =>
    have R' : Room b src dst (xs.length+1) := R
    have hr := R'.read
    have hw := R'.write
    have hs := R'.separate
    obtain ⟨u,k,he,hk,hA,hq,hres,hf⟩ := one A H.1 (hX x (by simp)) hL hLf R'
    have hU : Tape u (src+1) xs :=
      H.2.frame hf (by omega) (by unfold Apart; omega)
    have RU : Room b (src+1) (dst+2) xs.length := ⟨by omega,by omega,by omega,R.bits⟩
    obtain ⟨t,kt,ht,hkt,hT,hft⟩ := ih hA hU RU (fun y hy => hX y (by simp [hy]))
    have hg : s.reg 218 ≠ word b 0 := by
      rw [A.remaining]
      apply wNonzero
      · simp; omega
      · simp
    refine ⟨t,_,.more hg he ht,?_,?_,?_⟩
    · simp only [List.length_cons, Nat.mul_succ]
      omega
    · change t.mem (word b dst)=word b (x/L) ∧
        t.mem (word b (dst+1))=word b (x%L) ∧ Pairs t (dst+1+1) L xs
      refine ⟨?_,?_,hT⟩
      · rw [hft _ (.inl (by rw [word_exact (by omega)]; omega)),hq]
      · rw [hft _ (.inl (by rw [word_exact (by omega)]; omega)),hres]
    · intro a ha
      simp only [List.length_cons] at ha
      exact (hft _ (by omega)).trans (hf _ (by omega))

theorem from_counted {src dst L : ℕ} {xs : List ℕ}
    (hS : s.reg 215=word b src) (hD : s.reg 216=word b dst)
    (hN : s.reg 242=word b L) (H : Counted s src xs)
    (R : Room b (src+1) dst xs.length)
    (hX : ∀ x ∈ xs, x<2^b) (hL : 0<L) (hLf : L<2^b) :
    ∃ t k, Exec code s k t ∧ k≤(17*b+16)*xs.length+4 ∧
      Pairs t dst L xs ∧ Frame s t dst (2*xs.length) := by
  let u := execute init s
  have A : Args u (src+1) dst L xs.length := by
    refine ⟨?_,hD,?_,rfl,hN⟩
    · change Bin.eval .add (s.reg 215) (word b 1) = _
      rw [hS,wAdd]
    · change s.mem (s.reg 215) = _
      rw [hS]
      exact H.1
  have hu : u.mem=s.mem := rfl
  have move {xs : List ℕ} {p : ℕ} (hp : Tape s p xs) : Tape u p xs := by
    induction xs generalizing p with
    | nil => trivial
    | cons _ _ ih => exact ⟨by rw [hu]; exact hp.1,ih hp.2⟩
  obtain ⟨t,k,he,hk,hp,hf⟩ := iterate A (move H.2) R hX hL hLf
  have := show init.length=3 from rfl
  exact ⟨t,_,.seq (block_exec _ _) he,by omega,hp,hf⟩

theorem keeps {z : Reg} (hz : z.val<215 ∨ (219<z.val ∧ z.val<240) ∨ 249<z.val) :
    Rows.saves z code = true := by
  have hn (w : Reg) (hw : 215≤w.val ∧ w.val≤219) : z ≠ w := by
    intro e
    rw [e] at hz
    omega
  have hd := Divide.saves z (by omega)
  have hh : z ≠ 240 := by
    intro e
    rw [e] at hz
    have : (240 : Reg).val = 240 := rfl
    omega
  simp [code,init,loop,step,pull,emit,block,Rows.saves,Rows.silent,
    hn 215 (by decide),hn 216 (by decide),hn 218 (by decide),hn 219 (by decide),hd,hh]

end WMI.TensorPrune.IndexPairs
