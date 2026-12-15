import WMI.SearchBandSlots

/-!
# One physical tag tape serves every contiguous target window

Only the full-bank image has to be constructed. Cropping a tape shifts
its two array pointers, not the permanent-price or live-bit directories.
-/
namespace WMI.Search.Build.Band
open WMI.RAM WMI.Search.Cut WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {b r n H k l x j : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache WMI.PivotCache.Seed
variable {side : Bool} {C : Slots b} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
variable {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
open WMI.GX.Net.Priority.Stage
variable {pos : Node → ℕ} {w : ℕ} {v₀ v₁ : Node}
variable {hb : 2^H≤b} {xs : ℕ → Stripe.Item} {a p q h d e : ℕ} {s t : State b}

structure Labels (A : Priority.Stage c F₀ F₁) (side : Bool) (w : ℕ)
    (pos : Node → ℕ) (xs : ℕ → Stripe.Item) : Prop where
  name : ∀ x, Stripe.Eligible A side x → x=.target side (xs (pos x)).label
  enabled : ∀ x, Stripe.Eligible A side x → (xs (pos x)).active=true
  hits : ∀ j, j<w → (xs j).active=true → ∃ x, Stripe.Eligible A side x ∧ pos x=j
  valid : ∀ x, Stripe.Eligible A side x → ∀ z, x=.target side (A.p.tag z) →
    (xs (pos x)).price=Stripe.token A side z

theorem Labels.crop (desc : Labels A side w pos xs) (inc : Ascending A side w pos) :
    Stripe.Plan A side (slots inc l k hb)
      (first A side w pos l-first A side w pos k)
      (fun j => xs (first A side w pos k+j)) := by
  refine ⟨fun _ hv => slot_size inc hv,?_,?_,fun x hx => ((target_mem x).mp hx).1,?_,?_⟩
  · intro v hv
    rw [slot_position inc hv]; exact desc.name v ((target_mem v).mp hv).1
  · intro v hv
    rw [slot_position inc hv]; exact desc.enabled v ((target_mem v).mp hv).1
  · intro j hj hit
    have le := first_le (A:=A) (side:=side) (pos:=pos) (w:=w) (k:=l)
    obtain ⟨x,eligible,eq⟩ := desc.hits _ (by omega) hit
    exact ⟨x,(inc.interval _).mpr ⟨eligible,by omega,by omega⟩,by rw [slots_key];omega⟩
  · intro v hv z eq
    rw [slot_position inc hv]; exact desc.valid v ((target_mem v).mp hv).1 _ eq

omit [DecidableEq E] [DecidableEq K] in
theorem window (tape : Stripe.Tape s a p q h d (planes r) w xs)
    (fit : d<2^b) (le : d≤e)
    (mem : ∀ z : Word b, z.val<d → t.mem z=s.mem z)
    (len : l≤w) :
    Stripe.Tape t (a+k) (p+k) q h e (planes r) (l-k) (fun j => xs (k+j)) := by
  intro j hj
  rw [Nat.add_assoc,Nat.add_assoc]
  exact (tape _ (by omega)).keep le fit mem

omit [DecidableEq E] [DecidableEq K] in
theorem packet_count (y : ℕ) : Stripe.Count y (2^H) (WMI.Packed.Rows.parts y (2^H)) := by
  have hl := Nat.two_pow_pos H
  constructor
  · unfold WMI.Packed.Rows.parts
    have eq := Nat.div_add_mod (y+2^H-1) (2^H)
    have small := Nat.mod_lt (y+2^H-1) hl
    rw [Nat.mul_comm];omega
  · intro j hj
    rw [WMI.Packed.Rows.parts,Nat.lt_div_iff_mul_lt hl] at hj
    omega

end WMI.Search.Build.Band
