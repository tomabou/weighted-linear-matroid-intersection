import WMI.GXPlate

/-!
# One linear pass over descriptor rows

The local encoder may use a lookup table, but cannot write memory
and cannot alter the cursor. Thus forward arrays below the output
are read from the original state, not from a potentially modified one.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Plate
open WMI.RAM Rank Atlas

variable {b f p z w N i k D : ℕ} {s t : State b} {rs : List Reg} {c : Cmd}
variable {P : ℕ → State b → Prop}

def Row (rs : List Reg) (s : State b) (p : ℕ) (P : State b → Prop) :=
  ∃ v, P v ∧ ∀ j k, rs[j]? = some k → Desc.field s p j = v.reg k

def Records (rs : List Reg) (s : State b) (p N : ℕ) (P : ℕ → State b → Prop) :=
  ∀ i < N, Row rs s (p+10*i) (P i)

theorem Records.keep (result : Records rs s p N P) (size : rs.length = 10)
    (room : p+10*N < 2^b) (hold : ∀ x, p ≤ x.val → x.val < p+10*N → t.mem x = s.mem x) :
    Records rs t p N P := by
  intro i hi
  obtain ⟨v,read,hits⟩ := result i hi
  refine ⟨v,read,?_⟩
  intro j k hk
  have := (List.getElem?_eq_some_iff.mp hk).choose
  rw [Desc.field,hold _ (by rw [word_exact (by omega)];omega)
    (by rw [word_exact (by omega)];omega)]
  exact hits j k hk

structure Preserves (s t : State b) (p D : ℕ) : Prop where
  mem : Frame s t p (10*D)
  reg : ∀ j, written j = false → t.reg j = s.reg j

def Generates (c : Cmd) (s : State b) (f p z w N k : ℕ) (P : ℕ → State b → Prop) :=
  ∀ i < N, ∀ v, Preserves s v p i →
    Cursor v (f+i) (p+10*i) (z+w*i) w (N-i) →
    ∃ t l, Exec c v l t ∧ l ≤ k ∧ t.mem = v.mem ∧ P i t

theorem scan (generate : Generates c s f p z w N k P) (check₁ : check tmp c = true)
    (check₂ : check written (body c rs) = true) (size : rs.length = 10) (ok : 42 ∉ rs)
    (room : p+10*N < 2^b) (start : Preserves s t p i)
    (cur : Cursor t (f+i) (p+10*i) (z+w*i) w D) (len : i+D=N) :
    ∃ u l, Exec (loop c rs) t l u ∧ l ≤ fee k D ∧
      Frame t u (p+10*i) (10*D) ∧
      ∀ j, i ≤ j → j < N → Row rs u (p+10*j) (P j) := by
  induction D generalizing i t with
  | zero =>
    exact ⟨t,1,.stop cur.rest,by simp [fee],fun _ _ => rfl,by intros;omega⟩
  | succ d ih =>
    have lt : i<N := by omega
    have lim : d+1 < 2^b := by omega
    obtain ⟨v,l,e,hl,mem,read⟩ := generate i lt t start (by rwa [show N-i=d+1 by omega])
    obtain ⟨a,exec,hit,next,fr⟩ := emit cur lim size ok (by omega) e check₁ mem
    have pres : Preserves s a p (i+1) := by
      constructor
      · intro x hx;rw [fr _ (by omega),start.mem _ (by omega)]
      · intro j hj;rw [frame exec check₂ _ hj,start.reg _ hj]
    rw [Nat.add_assoc f,show p+10*i+10=p+10*(i+1) by omega,
        show z+w*i+w=z+w*(i+1) by rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc]] at next
    obtain ⟨u,m,run,hm,fr',rows⟩ := ih pres next (by omega)
    have pos : t.reg 31 ≠ word b 0 := by
      rw [cur.rest];exact nonzero lim (Nat.succ_pos _)
    refine ⟨_,_,.more pos exec run,?_,?_,?_⟩
    · unfold fee at hm ⊢
      rw [Nat.mul_add,Nat.mul_one];omega
    · intro x hx;rw [fr' _ (by omega),fr _ (by omega)]
    · intro j ij jN
      rcases eq_or_lt_of_le ij with eq|ne
      · subst j
        refine ⟨v,read,?_⟩
        intro l r hr
        have := (List.getElem?_eq_some_iff.mp hr).choose
        rw [Desc.field,fr' _ (by rw [word_exact (by omega)];omega),hit.field _ _ hr]
      · exact rows _ ne jN

theorem populate (generate : Generates c s f p z w N k P) (check₁ : check tmp c = true)
    (check₂ : check written (body c rs) = true) (size : rs.length = 10) (ok : 42 ∉ rs)
    (room : p+10*N < 2^b) (cur : Cursor s f p z w N) :
    ∃ t l, Exec (loop c rs) s l t ∧ l ≤ fee k N ∧
      Preserves s t p N ∧ Records rs t p N P := by
  obtain ⟨u,l,e,h,fr,rows⟩ := scan generate check₁ check₂ size ok room
    (i:=0) (t:=s) (D:=N) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ (by simpa using cur) (Nat.zero_add _)
  exact ⟨_,_,e,h,⟨fr,frame e check₂⟩,fun j hj => rows j (Nat.zero_le _) hj⟩

end WMI.GX.Net.Physical.Book.Link.Build.Plate
