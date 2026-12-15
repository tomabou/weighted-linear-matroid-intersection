import WMI.GXSelector
import WMI.GXMateBill

/-!
# Charging the four real bank scans

The physical scan uses at most four times the ideal packet count and
has a larger constant header. The existing unsegmented bill therefore
pays for the fixed selector after a factor of ten, including every
saved register, cursor and partial packet. This comparison is made
on the actual waves of the two schedulers.
-/
namespace WMI.GX.Net.Physical
open WMI.GX.Dist WMI.GX.Bits.Front Lane Lane.Stream

variable {E K : Type} {n r b : ℕ}

theorem monotone {x y b : ℕ} (h : x ≤ y) : packets x b ≤ packets y b :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

def frontBill (n r b count : ℕ) :=
  Emit.ticks b (planes r) (packets (2*(n+r)) b) count + (25*planes r+20)*count

def pickerBill (n r b count : ℕ) :=
  Book.Select.ticks n r b count + (25*planes r+20)*count

theorem paid (n r b count : ℕ) : pickerBill n r b count ≤ 10*frontBill n r b count := by
  have hp := monotone (b:=b) (show r ≤ 2*(n+r) by omega)
  have hn := monotone (b:=b) (show n ≤ 2*(n+r) by omega)
  have hm := Nat.mul_le_mul_left (11*planes r+26)
    (show 2*(packets r b+packets n b) ≤ 4*packets (2*(n+r)) b by omega)
  rw [mul_left_comm _ 4] at hm
  unfold pickerBill Book.Select.ticks frontBill Emit.ticks
  omega

theorem over_waves (n b : ℕ) (ws : List (List (V E r))) :
    (ws.map (fun vs => pickerBill n r b vs.length)).sum ≤
      10*(Rate.withMate r b).total n r b ws.length ws.flatten.length := by
  induction ws with
  | nil => simp [Rate.total]
  | cons vs ws ih =>
    have hp := paid n r b vs.length
    rw [List.map_cons,List.sum_cons,List.length_cons,List.flatten_cons,List.length_append]
    apply (Nat.add_le_add hp ih).trans_eq
    simp only [frontBill,Emit.ticks,Rate.total,Rate.withMate,Rate.selection]
    ring

variable [Field K] [DecidableEq E] [DecidableEq K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : Labels E r} {Δ : ℕ}

def invoice (s : c.At) (g : Book E K r b) (ws : List (List (V E r))) :=
  let n := g.labels.length
  (ws.map (fun vs => pickerBill n r b vs.length)).sum + maskedCharge s ws.flatten n b

theorem reserves (hp : Prices c s x y Δ) (g : Book E K r b) :
    let ws := (physicalWaves s x y g.left g.right g.labels).1
    let ref := (shortWaves s x y g.labels).1
    invoice s g ws ≤ 10*((Rate.withMate r b).total g.labels.length r b ref.length ref.flatten.length +
      maskedCharge s ref.flatten g.labels.length b) := by
  intro ws ref
  obtain ⟨l,m,h⟩ := metered (b:=b) hp g.left g.right g.cover g.unique
  change ws.length = ref.length at l
  change ws.flatten.length = ref.flatten.length at m
  have hm := over_waves g.labels.length b ws
  rw [l,m] at hm
  unfold invoice
  dsimp only
  change maskedCharge s ws.flatten _ _ = maskedCharge s ref.flatten _ _ at h
  rw [h]
  omega

end WMI.GX.Net.Physical
