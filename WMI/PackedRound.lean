import WMI.PackedStage
import WMI.PackedApply
import WMI.PackedArena

/-! # Combining the three fixed tensor stage codes with a common arena -/
namespace WMI.Packed.Round
open WMI.RAM WMI.Packed.Tape WMI.Packed.Emit WMI.Packed.Form WMI.Packed.Walk
open WMI.Packed.Tensor WMI.Packed.Arena WMI.Packed.Apply WMI.Packed.Coeff

variable {F : Type} [CommSemiring F] {m b pc bank A B C scratch z0 d e h r i j k q : ℕ}
variable {s : State b}

def address (side : Stage.Side) (A B C : ℕ) : ℕ :=
  match side with | .left => A | .right => B | .out => C

def coefficients (R : Recipe F i j k r) (code : F ≃ Fin q) (side : Stage.Side) : List (List ℕ) :=
  match side with
  | .left => Coeff.table code (leftMatrix R)
  | .right => Coeff.table code (rightMatrix R)
  | .out => Coeff.table code (outMatrix R)

def terms (side : Stage.Side) (i j k r : ℕ) : ℕ :=
  match side with | .left => i*k | .right => k*j | .out => r

def arity (side : Stage.Side) (i j r : ℕ) : ℕ :=
  match side with | .left => r | .right => r | .out => i*j

@[simp] theorem coeff_length (R : Recipe F i j k r) (code : F ≃ Fin q) (side : Stage.Side) :
    (coefficients R code side).length = arity side i j r := by
  cases side <;> simp [coefficients,arity]

theorem lengths (R : Recipe F i j k r) (code : F ≃ Fin q) (side : Stage.Side)
    (row : List ℕ) (hr : row ∈ coefficients R code side) : row.length = terms side i j k r := by
  cases side <;> exact row_length _ _ _ hr

theorem coeff_bound (R : Recipe F i j k r) (code : F ≃ Fin q) (side : Stage.Side)
    (row : List ℕ) (hr : row ∈ coefficients R code side) (a : ℕ) (ha : a ∈ row) : a < q := by
  cases side <;> exact bound _ _ _ hr a ha

def phase (R : Recipe F i j k r) (code : F ≃ Fin q) (side : Stage.Side) : Cmd :=
  Stage.code q r (i*k) (k*j) (i*j) side (terms side i j k r) (coefficients R code side)

def charge (side : Stage.Side) (i j k r d e : ℕ) :=
  Stage.charge r (i*k) (k*j) (i*j) side (terms side i j k r) (arity side i j r) d e

def record (side : Stage.Side) (i j k r d e : ℕ) :=
  r^d * Transform.mapGateCount (arity side i j r) (terms side i j k r) ((side.width (i*k) (k*j) (i*j))^e)

theorem phase_preserves (R : Recipe F i j k r) (code : F ≃ Fin q) (side : Stage.Side) :
    Walk.Preserves (phase R code side) := by
  unfold Walk.Preserves phase
  exact ⟨Stage.saves _ _ _ _ _ _ _ _ 60 (by decide) (by decide),
    Stage.saves _ _ _ _ _ _ _ _ 61 (by decide) (by decide),
    Stage.saves _ _ _ _ _ _ _ _ 62 (by decide) (by decide)⟩

theorem phase_exec (c : Codec F) (enc : F ≃ Fin q) (hcq : c.symbols.length = q)
    (R : Recipe F i j k r) (side : Stage.Side)
    (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r) (hr : 0 < r)
    (hs : Space m bank q A B C scratch z0 r h) (H : Entry s bank A B C scratch z0 r h)
    (hd : Depth s d e) (hde : d+e+1 = h) (hp : s.reg 20 = word b pc)
    (hf : h < 2^b) (hsz : r^h < 2^b)
    (fit : pc+4*record side i j k r d e ≤ 2^b) :
    ∃ t steps gs, Exec (phase R enc side) s steps t ∧ steps ≤ charge side i j k r d e ∧
      gs.length = record side i j k r d e ∧ Written c s t pc gs ∧
      Entry t bank A B C scratch z0 r h ∧
      ∀ (v : Values F m) (f : ℕ → F) (X : ℕ → ℕ → Fin ((side.width (i*k) (k*j) (i*j))^e) → F),
        (∀ row ∈ coefficients R enc side, ∀ a ∈ row, At v (bank+a) (f a)) →
        (∀ j' < r^d, ∀ k' < terms side i j k r, ∀ u : Fin ((side.width (i*k) (k*j) (i*j))^e),
          At v (side.source (address side A B C) d (r^h)+j'*(terms side i j k r*((side.width (i*k) (k*j) (i*j))^e))+
            k'*((side.width (i*k) (k*j) (i*j))^e)+u.val) (X j' k' u)) →
        At v z0 0 →
        Layer.Effect v gs (coefficients R enc side) (r^d) ((side.width (i*k) (k*j) (i*j))^e)
          (side.dest (address side A B C) d (r^h)) scratch f X := by
  have hA : Stage.Anchor s side bank (address side A B C) (r^h) scratch z0 :=
    ⟨H.coeff,by cases side <;> first | exact H.left | exact H.right | exact H.out,H.stride,H.heap,H.zero⟩
  have h₁ : side.width (i*k) (k*j) (i*j) ≤ r := by cases side <;> first | exact hi | exact hj | exact hk
  have h₂ : terms side i j k r ≤ r := by cases side <;> first | exact hi | exact hj | exact Nat.le_refl _
  have h₃ : (coefficients R enc side).length ≤ r := by rw [coeff_length]; cases side <;> first | exact hk | exact Nat.le_refl _
  have hAB : A ≤ B := by have := hs.left; omega
  have hBC : B ≤ C := by have := hs.right; omega
  have hbase : A ≤ address side A B C := by cases side <;> simp [address] <;> omega
  have hslab : address side A B C+(h+1)*r^h ≤ scratch := by
    have h₀ := hs.left; have h₁ := hs.right; have h₂ := hs.out
    cases side <;> simp [address] <;> omega
  have Hroom := Stage.layout side hde rfl h₁ hr h₂ h₃ (lengths R enc side)
    (fun row hm x hx => Nat.lt_of_lt_of_le (Nat.add_lt_add_left (coeff_bound R enc side row hm x hx) _)
      (hs.coeff.trans hbase)) (hs.zero.trans_le hbase) hslab hs.heap
  have hpow : r^d < 2^b := (Nat.pow_le_pow_right hr (by omega)).trans_lt hsz
  obtain ⟨t,steps,gs,he,ht,hg,hw,hy⟩ := Stage.exec_stage c side hA hd hp (by omega) hpow Hroom
    (by simpa only [coeff_length,record] using fit)
  rw [hcq] at he
  exact ⟨t,steps,gs,he,by simpa [charge] using ht,by simpa [record] using hg,hw,
    H.of_regs (fun z hz => Rows.saved he z (Stage.saves _ _ _ _ _ _ _ _ z (by omega) (by
      intro he; rw [he] at hz; omega))),hy⟩

end WMI.Packed.Round

