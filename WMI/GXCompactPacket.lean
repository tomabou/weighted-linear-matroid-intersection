import WMI.GXCompactBits

/-! # Synchronous low and high words in a packet of q planes -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Compact
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {F : Type} {b q x d k L j a m n i H r w : ℕ}
  {s t v : State b} {e : F ≃ Fin q}

def Outside2 (s t : State b) (d a j : ℕ) :=
  ∀ z : Word b, (z.val < d ∨ d+j ≤ z.val) → (z.val < a ∨ a+j ≤ z.val) → t.mem z=s.mem z

def Pair (s t : State b) (x d a j k : ℕ) :=
  ∀ l < j, t.mem (word b (d+l))=join (s.mem (word b (d+l))) (s.mem (word b (x+l))) k ∧
    t.mem (word b (a+l))=spill (s.mem (word b (x+l))) k

theorem packet (A : Plane s x d a j k)
    (fit : x+j ≤ 2^b) (low : d+j ≤ a) (room : a+j ≤ x) (count : j < 2^b) :
    ∃ t, Exec packets s (1+14*j) t ∧ Outside2 s t d a j ∧ Pair s t x d a j k := by
  induction j generalizing s x d a with
  | zero => exact ⟨_,.stop A.len,fun _ _ _ => rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ j ih =>
    let v := execute atom s
    obtain ⟨t,run,fr,data⟩ := ih (A.next count) (by omega) (by omega) (by omega) (by omega)
    have wd := word_exact (b:=b) (show d<2^b by omega)
    have wa := word_exact (b:=b) (show a<2^b by omega)
    have apart : word b d ≠ word b a := by
      intro eq;rw [eq] at wd;omega
    have safe (v' : Word b) (hd : v'.val ≠ d) (ha : v'.val ≠ a) : v.mem v'=s.mem v' := by
      have d' : v' ≠ word b d := by intro h;rw [h] at hd;contradiction
      have a' : v' ≠ word b a := by intro h;rw [h] at ha;contradiction
      rw [show v.mem = _ from A.mem,State.write_ne _ _ a',State.write_ne _ _ d']
    refine ⟨t,?_,?_,?_⟩
    · rw [show 1+14*(j+1)=1+atom.length+1+(1+14*j) by simp [atom];omega]
      exact .more (A.len ▸ wNonzero count (by omega)) (block_exec _ _) run
    · intro z hd ha
      exact (fr z (by omega) (by omega)).trans (safe _ (by omega) (by omega))
    · rintro (_|l) hl
      · simp only [Nat.add_zero]
        rw [fr _ (by rw [wd];omega) (by rw [wd];omega),
          fr _ (by rw [wa];omega) (by rw [wa];omega),A.mem,
          State.write_ne _ _ apart,State.write_eq,State.write_eq]
        exact ⟨rfl,rfl⟩
      · have res := data l (by omega)
        rw [show d+1+l=d+(l+1) by omega,show a+1+l=a+(l+1) by omega,
          show x+1+l=x+(l+1) by omega] at res
        have mem : ∀ i, i<2^b → i ≠ d → i ≠ a → v.mem (word b i)=s.mem (word b i) :=
          fun i hi h₀ h₁ => safe _ (by rw [word_exact hi];exact h₀) (by rw [word_exact hi];exact h₁)
        rw [mem (d+(l+1)) (by omega) (by omega) (by omega),
          mem (x+(l+1)) (by omega) (by omega) (by omega)] at res
        exact res

end WMI.GX.Net.Physical.Book.Link.Build.Compact
