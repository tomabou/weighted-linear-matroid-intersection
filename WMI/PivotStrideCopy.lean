import WMI.PackedWalk

/-! # A bounded, disjoint Word-RAM copy for packed symbol-plane blocks -/
namespace WMI.PivotCache.StrideCopy
open WMI.RAM WMI.Packed.Load WMI.Packed.Walk

variable {b src dst n : ℕ} {s : State b}

def body : List Op :=
  [.load 159 155,.store 156 159,.alu .add 155 155 157,.alu .add 156 156 157,
    .alu .sub 158 158 157]

def code : Cmd := .loop 158 (block body)

structure Ready (s : State b) (src dst n : ℕ) : Prop where
  source : s.reg 155 = word b src
  target : s.reg 156 = word b dst
  one : s.reg 157 = word b 1
  left : s.reg 158 = word b n

structure Copied (s t : State b) (src dst n : ℕ) : Prop where
  values : ∀ j < n, t.mem (word b (dst+j)) = s.mem (word b (src+j))
  frame : Outside s t dst n

theorem copy_exec (H : Ready s src dst n)
    (hS : src+n ≤ 2^b) (hD : dst+n ≤ 2^b) (hn : n < 2^b)
    (sep : src+n ≤ dst ∨ dst+n ≤ src) :
    ∃ t, Exec code s (1+7*n) t ∧ Copied s t src dst n ∧ Ready t (src+n) (dst+n) 0 := by
  induction n generalizing s src dst with
  | zero =>
    exact ⟨s,.stop H.left,⟨fun j hj => False.elim (Nat.not_lt_zero j hj),fun _ _ => rfl⟩,H⟩
  | succ n ih =>
    let u := execute body s
    have hmem (a : Word b) :
        u.mem a = if a = word b dst then s.mem (word b src) else s.mem a := by
      change (s.write (s.reg 156) (s.mem (s.reg 155))).mem a = _
      simp [H.source,H.target,State.write]
    have hR : Ready u (src+1) (dst+1) n := ⟨by
      change Bin.eval .add (s.reg 155) (s.reg 157) = _
      rw [H.source,H.one,wAdd], by
      change Bin.eval .add (s.reg 156) (s.reg 157) = _
      rw [H.target,H.one,wAdd],H.one,by
      change Bin.eval .sub (s.reg 158) (s.reg 157) = _
      rw [H.left,H.one,wSub hn (by omega)]
      rfl⟩
    obtain ⟨t,hx,cp,ht⟩ := ih hR (by omega) (by omega) (by omega) (by omega)
    have he : Exec code s (1+7*(n+1)) t := by
      rw [show 1+7*(n+1)=1+body.length+1+(1+7*n) by simp [body]; omega]
      exact .more (H.left ▸ wNonzero hn (by omega)) (block_exec _ _) hx
    refine ⟨t,he,⟨?_,?_⟩,by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht⟩
    · intro j hj
      by_cases hj' : j=0
      · subst j
        simp only [Nat.add_zero]
        rw [cp.frame _ (Or.inl (by rw [word_exact (by omega)]; omega)),hmem,ite_eq_left rfl]
      · have hj₁ : j-1<n := by omega
        have hp (p : ℕ) : p+j = p+1+(j-1) := by omega
        rw [hp dst,hp src,cp.values _ hj₁,hmem]
        apply ite_eq_right
        intro eq
        have hh := congrArg Fin.val eq
        rw [word_exact (by omega),word_exact (by omega)] at hh
        omega
    · intro a ha
      rw [cp.frame a (by omega),hmem]
      apply ite_eq_right
      intro eq
      rw [eq,word_exact (by omega)] at ha
      omega

end WMI.PivotCache.StrideCopy

