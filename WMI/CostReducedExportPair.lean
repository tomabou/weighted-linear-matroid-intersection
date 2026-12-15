import WMI.CostReducedExportBoot
import WMI.CostReducedCarry

/-! Actual final dual banks can be read back in canonical permanent-tag
order, reusing the frozen maps even when the two permutations differ.
Only compact scalar dictionary storage is touched. -/
namespace WMI.Cost.WideOuter.Reduced.ExportGrid
open WMI.RAM WMI.Contract WMI.Packed WMI.PivotCache
open WMI.PivotCache.TwinDual WMI.PivotCache.TwinDual.PlaceFixed
noncomputable section

variable {F : Type} [Field F] {b q r k g h : ℕ} {s t : State b}
variable {e : F ≃ Fin q} {η : ℝ} {E : Twin.Engines e η g h} {B : Twin.Book F r k}
variable {perm : Bool → Fin (Seed.cols r k) ≃ Fin (Seed.cols r k)} {hb : 1≤b}

def pair (q g h : ℕ) : Cmd := .seq (fromBank q g false) (fromBank q h true)

structure Pair (e : F ≃ Fin q) (B : Twin.Book F r k) (s t : State b) : Prop where
  read : ∀ side (i : Fin r) (j : Fin (Seed.cols r k)),
    t.mem (word b (Bank.src side r k+i.val*Seed.cols r k+j.val)) =
      Word.enc e b ((B.cache side).base i j)
  frame : ∀ v : Word b, v.val<Seed.first r k ∨ Seed.limit r k≤v.val → t.mem v=s.mem v

theorem pair_exec (H : Present E (layout E r k 0 perm) B s 0 hb) :
    ∃ t, Exec (pair q g h) s (fee q g r k false+fee q h r k true) t ∧ Pair e B s t := by
  let R := H.room
  have below (x : Bool) : Seed.limit r k≤lowMap r k x :=
    (Nat.le_add_right _ _).trans (R.mapLow x)
  have src (x : Bool) : Seed.limit r k≤Bank.ptr (Twin.side g h x) k :=
    (Nat.le_add_right _ _).trans (R.old.low x)
  have C : r<2^b ∧ Seed.cols r k<2^b := by
    have lim := R.rfit
    have l := below false
    have h := (R.mapHi false).trans ((R.bankOrder false).trans ((R.bankStop false).trans R.fit))
    change lowMap r k false+Seed.cols r k≤2^b at h
    have z := R.old.header
    omega
  obtain ⟨w,A,M⟩ := export_exec (x:=false) (H.one false).packed (H.one false).pos H.rows H.cols
    (below false) (src false) C
  have high (z : Word b) (lo : Seed.limit r k≤z.val) : w.mem z=s.mem z :=
    M.frame _ (.inr (by change Seed.first r k+r*Seed.cols r k≤_;unfold Seed.limit Seed.second at lo;omega))
  have T := (H.one true).packed.frame (t:=w)
    (fun z l _ => high _ ((src true).trans l))
  have P := (H.one true).pos.frame (t:=w) (fun z l _ => high _ ((below true).trans l))
  have lo (z : Word b) (h : z.val<Seed.first r k) : w.mem z=s.mem z := M.frame _ (.inl h)
  have N := R.old.pos
  have f : 1<Seed.first r k := by unfold Seed.first Slots.base WMI.Cold.scratch;omega
  have h₀ : w.mem (word b 0)=word b r := (lo _ ((Nat.mod_le _ _).trans_lt (by omega))).trans H.rows
  have h₁ : Bank.Header w k := (lo _ ((Nat.mod_le _ _).trans_lt f)).trans H.cols
  obtain ⟨t,D,Q⟩ := export_exec (x:=true) T P h₀ h₁ (below true) (src true) C
  refine ⟨t,.seq A D,⟨?_,?_⟩⟩
  · intro side i j
    have u := Nat.mul_le_mul_right (Seed.cols r k) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at u
    have hj := j.isLt
    have dst : i.val*Seed.cols r k+j.val < r*Seed.cols r k := by omega
    cases side
    · have left : Seed.first r k+i.val*Seed.cols r k+j.val<Seed.second r k := by unfold Seed.second;omega
      have a : Seed.first r k+i.val*Seed.cols r k+j.val<2^b := left.trans_le ((by unfold Seed.limit;omega : Seed.second r k≤Seed.limit r k).trans ((src true).trans
        ((R.bankOrder true).trans ((R.bankStop true).trans R.fit))))
      change t.mem (word b (Seed.first r k+i.val*Seed.cols r k+j.val))=_
      rw [Q.frame _ (.inl (by rw [word_exact a];exact left))]
      exact M.past _ _ dst
    · exact Q.past _ _ dst
  · intro z h
    have hi : Seed.first r k≤Seed.second r k := Nat.le_add_right _ _
    have hj : Seed.second r k≤Seed.limit r k := Nat.le_add_right _ _
    exact (Q.frame _ (h.imp (fun l=>l.trans_le hi) (fun u=>u))).trans
      (M.frame _ (h.imp id (fun u=>hj.trans u)))

end
end WMI.Cost.WideOuter.Reduced.ExportGrid
