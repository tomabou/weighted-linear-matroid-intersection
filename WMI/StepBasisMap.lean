import WMI.StepBasisOrder
import WMI.TensorSchurRows

/-! Decode the sorted basis keys to an actual logical-row map and construct
its inverse. It is a separate Step-frozen view, not a permutation of the
mathematical GX basis or its mutable tag arrays. -/
namespace WMI.StepTranspose.BasisMap
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache
open WMI.GX.Net.Physical.Book.Link.Build
open BasisOrder
variable {b r R W K p d n inv : ℕ} {s t : State b}

theorem lex {base a c x y : ℕ} (_hx : x<base) (hy : y<base)
    (H : base*a+x<base*c+y) : a<c ∨ a=c∧x<y := by
  rcases lt_trichotomy a c with h|h|h
  · exact .inl h
  · subst c; exact .inr ⟨rfl,by omega⟩
  · have hm := Nat.mul_le_mul_left base (show c+1≤a by omega)
    rw [Nat.mul_succ] at hm
    omega

theorem order_key {tag tier : Fin r → ℕ} {i j : Fin r}
    (rw : r≤W) (hT : ∀ a, tier a<R) (hG : ∀ a, tag a<R)
    (unique : Function.Injective tag) (H : BasisOrder.K R W tag tier i<BasisOrder.K R W tag tier j) :
    tier j<tier i ∨ tier i=tier j∧tag i<tag j := by
  have h := lex (i.isLt.trans_le rw) (j.isLt.trans_le rw) H
  have hi := hT i
  have hj := hT j
  rcases h with h|⟨h,_⟩
  · rw [Nat.mul_comm _ R,Nat.mul_comm _ R] at h
    rcases lex (hG i) (hG j) h with h|⟨h,k⟩
    · exact .inl (by omega)
    · exact .inr ⟨by omega,k⟩
  · apply False.elim
    have same : tag i=tag j := by
      have z := congrArg (· % R) h
      rw [Nat.mul_comm _ R,Nat.mul_add_mod,Nat.mod_eq_of_lt (hG i),
        Nat.mul_comm _ R,Nat.mul_add_mod,Nat.mod_eq_of_lt (hG j)] at z
      exact z
    have eq := unique same
    subst j
    exact (lt_irrefl _) H

theorem Processed.perm {tag tier : Fin r → ℕ} {xs : List ℕ}
    (S : Processed (BasisOrder.K R W tag tier) r xs) :
    ∃ ρ : Equiv.Perm (Fin r),
      (∀ i : Fin r, xs[i.val]?.getD 0=BasisOrder.K R W tag tier (ρ i)) ∧
      StrictMono (BasisOrder.K R W tag tier ∘ ρ) := by
  classical
  let value (i : Fin r) := xs[i.val]'(by rw [S.1];exact i.isLt)
  have got (i : Fin r) : ∃ j : Fin r, value i=BasisOrder.K R W tag tier j := by
    obtain ⟨j,_,h⟩ := (S.2.2 (value i)).mp (List.getElem_mem (by rw [S.1];exact i.isLt))
    exact ⟨j,h.symm⟩
  let next (i : Fin r) := (got i).choose
  have agree (i : Fin r) : value i=BasisOrder.K R W tag tier (next i) := (got i).choose_spec
  have asc : StrictMono value := by
    intro i j ij
    have H := List.pairwise_iff_getElem.mp S.2.1
    exact H i.val j.val (by rw [S.1];exact i.isLt) (by rw [S.1];exact j.isLt) ij
  have inj : Function.Injective next := by
    intro i j eq
    apply asc.injective
    rw [agree,agree,eq]
  let ρ : Equiv.Perm (Fin r) := Equiv.ofBijective next
    ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨ρ,?_,?_⟩
  · intro i
    rw [List.getElem?_eq_getElem (by rw [S.1];exact i.isLt)]
    exact agree i
  · intro i j lt
    change BasisOrder.K R W tag tier (next i)<BasisOrder.K R W tag tier (next j)
    rw [←agree,←agree]
    exact asc lt

def peel : List Op :=
  [.load 91 86,.alu .band 91 91 89,.store 87 91,
   .alu .add 86 86 90,.alu .add 87 87 90,.alu .sub 88 88 90]
def decode : Cmd := .loop 88 (block peel)

structure Args (s : State b) (p d n W : ℕ) : Prop where
  source : s.reg 86=word b p
  dest : s.reg 87=word b d
  count : s.reg 88=word b n
  mask : s.reg 89=word b (W-1)
  one : s.reg 90=word b 1

theorem decode_saves (z : Reg) (hz : z.val<86 ∨ 91<z.val) : Rows.saves z decode=true := by
  have ne (j : Reg) (hj : 86≤j.val∧j.val≤91) : z≠j := by intro e;subst j;omega
  simp [decode,peel,block,Rows.saves,Rows.silent,ne 86 (by decide),ne 87 (by decide),
    ne 88 (by decide),ne 91 (by decide)]

theorem decode_list {xs : List ℕ} (A : Args s p d xs.length (2^K)) (room : p+xs.length≤d)
    (fit : d+xs.length<2^b) (w : 2^K-1<2^b) (_one : 1<2^b) (D : Words s p xs) :
    ∃ t, Exec decode s (1+8*xs.length) t ∧
      Words t d (xs.map (·%(2^K))) ∧ Frame s t d xs.length := by
  induction xs generalizing s p d with
  | nil => exact ⟨s,.stop A.count,Words.nil _ _,fun _ _=>rfl⟩
  | cons x xs ih =>
    let u := execute peel s
    have hx := D.head
    simp only [List.length_cons] at A fit room ⊢
    have out : u.mem=(s.write (word b d) (word b (x%(2^K)))).mem := by
      change (s.write (s.reg 87) (Bin.eval .band (s.mem (s.reg 86)) (s.reg 89))).mem=_
      rw [A.dest,A.source,hx.2,A.mask,Bin.eval,word_exact hx.1,word_exact w,Nat.and_two_pow_sub_one_eq_mod]
    have st : Args u (p+1) (d+1) xs.length (2^K) := by
      refine ⟨?_,?_,?_,A.mask,A.one⟩
      · change Bin.eval .add (s.reg 86) (s.reg 90)=_
        rw [A.source,A.one,wAdd]
      · change Bin.eval .add (s.reg 87) (s.reg 90)=_
        rw [A.dest,A.one,wAdd]
      · change Bin.eval .sub (s.reg 88) (s.reg 90)=_
        rw [A.count,A.one,wSub (by omega : xs.length+1<2^b) (by omega)]
        rfl
    have Fu := WMI.TensorPrune.SchurRows.frame_write (by omega) out
    have du : Words u (p+1) xs := D.tail.keep (by omega) fun z _ h =>
      Fu z (.inl (by omega))
    obtain ⟨t,run,data,fr⟩ := ih st (by omega) (by omega) du
    have nz : s.reg 88≠word b 0 := A.count ▸ wNonzero (by omega) (by omega)
    rw [show 1+8*(xs.length+1)=1+6+1+(1+8*xs.length) by omega]
    refine ⟨t,.more nz (block_exec _ _) run,?_,?_⟩
    · apply Words.cons (by exact (Nat.mod_le _ _).trans_lt hx.1) _ data
      rw [fr _ (.inl (by rw [word_exact (by omega)];omega)),out,State.write_eq]
    · intro z hz
      exact (fr z (by omega)).trans (Fu z (by omega))

theorem forward {xs : List ℕ} {tag tier : Fin r → ℕ} (A : Args s p d xs.length (2^K)) (room : p+xs.length≤d)
    (fit : d+xs.length<2^b) (w : 2^K-1<2^b) (one : 1<2^b) (D : Words s p xs)
    (S : Processed (BasisOrder.K R (2^K) tag tier) r xs) (hW : r≤2^K) :
    ∃ (t : State b) (ρ : Equiv.Perm (Fin r)),
      Exec decode s (1+8*r) t ∧ Position.Forward t d ρ ∧ Frame s t d r ∧
      StrictMono (BasisOrder.K R (2^K) tag tier ∘ ρ) := by
  obtain ⟨ρ,H,asc⟩ := Processed.perm S
  obtain ⟨t,run,data,frame⟩ := decode_list A room fit w one D
  have nn := S.1
  rw [nn] at run frame
  refine ⟨t,ρ,run,?_,frame,asc⟩
  intro i
  have hi : i.val<xs.length := by rw [nn];exact i.isLt
  have hi' := H i
  simp only [List.getElem?_eq_getElem hi,Option.getD_some] at hi'
  have hs : (xs.map (· % (2^K)))[i.val]?=some (ρ i).val := by
    rw [List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.some.injEq]
    rw [hi',BasisOrder.K,slotCode ((ρ i).isLt.trans_le hW)]
  exact (data _ _ hs).2

end WMI.StepTranspose.BasisMap
