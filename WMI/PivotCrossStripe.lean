import WMI.PivotCrossFinish
import WMI.PivotIndexIota

/-! # The numeric output ABI is stripe-major, exactly as the support filter reads -/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} [Field F] {b q rows p L dst out table : ℕ}
  {s t : State b} {e : F ≃ Fin q} {D : Cache F rows (p*L)}

def stripeBoot (q : ℕ) : List Op :=
  [.lit 185 q,.lit 186 1,.mov 199 232,.mov 200 235,.mov 201 235,
   .mov 202 226,.mov 203 224,.lit 204 q,.alu .mul 205 226 185,.mov 206 234]

def stripeOutput (q : ℕ) := Cmd.seq (block (stripeBoot q)) IndexCopy.rectangle

def stripeCost (q rows p : ℕ) := 10+IndexCopy.rectCost q p rows

structure StripeArgs (s : State b) (rows p dst out table : ℕ) : Prop where
  source : s.reg 232=word b dst
  dest : s.reg 234=word b out
  table : s.reg 235=word b table
  rows : s.reg 224=word b rows
  columns : s.reg 226=word b p

def StripeResult (e : F ≃ Fin q) (D : Cache F rows (p*L)) (s : State b) (out : ℕ) : Prop :=
  ∀ (i : Fin rows) (j : Fin p) (l : Fin b), ∀ hl : l.val<L,
    Enc (Image.codec e) s (word b (out+(j.val*rows+i.val)*q)) l
      (D.eval i ⟨j.val*L+l.val,Address.digit_lt j.isLt hl⟩)

theorem stripe_ready (A : StripeArgs s rows p dst out table) :
    IndexCopy.RectArgs (execute (stripeBoot q) s) q dst table table q (p*q) out p rows := by
  refine ⟨rfl,rfl,A.source,A.table,A.table,A.columns,A.rows,rfl,?_,A.dest⟩
  change Bin.eval .mul (s.reg 226) (word b q)=_
  rw [A.columns,wMul]

theorem stripe_exec (A : StripeArgs s rows p dst out table)
    (R : IndexCopy.RectRoom b q dst table table q (p*q) out p rows id id)
    (I₀ : IndexCopy.Index s table p id) (I₁ : IndexCopy.Index s table rows id)
    (values : ∀ (i : Fin rows) (j : Fin p) (l : Fin b), ∀ hl : l.val<L,
      Enc (Image.codec e) s (word b (dst+i.val*(p*q)+j.val*q)) l
        (D.eval i ⟨j.val*L+l.val,Address.digit_lt j.isLt hl⟩)) :
    ∃ t, Exec (stripeOutput q) s (stripeCost q rows p) t ∧
      Gather.Outside s t out (p*(rows*q)) ∧ StripeResult e D t out := by
  obtain ⟨t,he,_,hf,dat⟩ := IndexCopy.rect_exec (stripe_ready A) R I₀ I₁
  refine ⟨t,.seq (block_exec _ _) he,hf,?_⟩
  intro i j l hl
  apply Gather.copy_enc e l _ (values i j l hl)
  intro z hz
  have hOut : out+(j.val*rows+i.val)*q+z=out+j.val*(rows*q)+i.val*q+z := by ring
  have hIn : dst+j.val*q+i.val*(p*q)+z=dst+i.val*(p*q)+j.val*q+z := by omega
  rw [hOut]
  have h := dat j.val j.isLt i.val i.isLt z hz
  change t.mem (word b (out+j.val*(rows*q)+i.val*q+z)) =
    s.mem (word b (dst+j.val*q+i.val*(p*q)+z)) at h
  rwa [hIn] at h

/-- The support filter reads this physical cell address; the zero symbol
is `e 0`, which need not have natural code zero. -/
theorem StripeResult.zero_plane (H : StripeResult e D t out) (i : Fin rows) (j : Fin p)
    (lane : Fin b) (hl : lane.val<L) :
    hit t (word b (out+(e 0).val+(j.val*rows+i.val)*q)) lane ↔
      D.eval i ⟨j.val*L+lane.val,Address.digit_lt j.isLt hl⟩ = 0 := by
  have he := H i j lane hl (0:F)
  change hit t (Bin.eval .add (word b (out+(j.val*rows+i.val)*q)) (word b (e 0).val)) lane ↔ _ at he
  rw [wAdd,show out+(j.val*rows+i.val)*q+(e 0).val=out+(e 0).val+(j.val*rows+i.val)*q by omega] at he
  exact he.trans eq_comm

end WMI.PivotCache.CrossBlock

