import WMI.PivotSweep

/-!
# Fixed arithmetic table initializer

The four lookup tables depend only on the finite field and its fixed
encoding. Their cells are expressed as ordinary fixed immediates and
stored by a finite program. No table is part of the input or a source of
size-dependent control advice.
-/
namespace WMI.PivotCache.FieldInit

open WMI.RAM WMI.PivotCache.Word

variable {F : Type} [Field F] {q b : Nat} {s t : State b} {p : Nat}

/-- The same table bank is read by both the scalar and the packed updates. -/
def plus (q p : Nat) := p + q*q
def times (q p : Nat) := p + (q*q+q*q)
def minus (_q p : Nat) := p
def inverse (q p : Nat) := p + (q*q+q*q+q*q)
def span (q : Nat) := q*q+q*q+q*q+q

def pairs (q : Nat) : List (Fin q × Fin q) :=
  (List.finRange q).flatMap fun x => (List.finRange q).map fun y => (x,y)

theorem pairs_mem (x y : Fin q) : (x,y) ∈ pairs q := by
  apply List.mem_flatMap.mpr
  exact ⟨x,List.mem_finRange _,List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩⟩

theorem pairs_length (q : Nat) : (pairs q).length = q*q := by
  unfold pairs
  have h : ∀ ys : List (Fin q), (ys.flatMap (fun x =>
      (List.finRange q).map (fun y => (x,y)))).length = ys.length*q := by
    intro ys
    induction ys with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,ih,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [h,List.length_finRange]

def binary (e : F ≃ Fin q) (op : F → F → F) (base : Nat) : List (Nat × Nat) :=
  (pairs q).map fun x => (address q base x.1.val x.2.val, (e (op (e.symm x.1) (e.symm x.2))).val)

def unary (e : F ≃ Fin q) (base : Nat) : List (Nat × Nat) :=
  (List.finRange q).map fun x => (base+x.val,(e (e.symm x)⁻¹).val)

def init (e : F ≃ Fin q) : List (Nat × Nat) :=
  binary e (·+·) (plus q 0) ++ binary e (·*·) (times q 0) ++
    binary e (·-·) (minus q 0) ++ unary e (inverse q 0)

def cell (x : Nat × Nat) : List Op :=
  [.lit 96 x.1, .alu .add 96 95 96, .lit 97 x.2, .store 96 97]

def emit (xs : List (Nat × Nat)) : List Op := xs.flatMap cell

def code (e : F ≃ Fin q) : Cmd := block (emit (init e))

variable (e : F ≃ Fin q)

theorem code_len : (emit (init e)).length = 4*span q := by
  have h : ∀ xs : List (Nat × Nat), (emit xs).length = 4*xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (cell x ++ emit xs).length = _
      rw [List.length_append, ih, List.length_cons, Nat.mul_succ, show (cell x).length = 4 from rfl]
      omega
  rw [h]
  simp [init,binary,unary,pairs_length,span,Nat.add_assoc]

private theorem add {b : Nat} (x y : Nat) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem frameCell {s : State b} (x : Nat × Nat) (hp : s.reg 95 = word b p) :
    (execute (cell x) s).mem = (s.write (word b (p+x.1)) (word b x.2)).mem := by
  change (s.write (Bin.eval .add (s.reg 95) (word b x.1)) (word b x.2)).mem = _
  rw [hp,add]

private theorem emit_mem {s : State b} (xs : List (Nat × Nat)) :
    (execute (emit xs) s).reg 95 = s.reg 95 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [emit, List.flatMap_cons, execute_append]
    exact ih (s := execute (cell x) s)

private theorem emit_frame {s : State b} {a : Word b} (xs : List (Nat × Nat))
    (hp : s.reg 95 = word b p) (h : ∀ x ∈ xs, a ≠ word b (p+x.1)) :
    (execute (emit xs) s).mem a = s.mem a := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change (execute (cell x ++ emit xs) s).mem a = s.mem a
    rw [execute_append, ih (show (execute (cell x) s).reg 95 = _ from hp)
      (fun z hz => h z (List.mem_cons_of_mem x hz)),
      frameCell x hp, State.write_ne _ _ (h x List.mem_cons_self)]

/-- Correct even if duplicate writes of the same value appear in the list. -/
private theorem emit_value {s : State b} {a v : Word b} (xs : List (Nat × Nat))
    (hp : s.reg 95 = word b p) (valid : ∀ x ∈ xs, a = word b (p+x.1) → word b x.2 = v)
    (hit : ∃ x ∈ xs, a = word b (p+x.1)) : (execute (emit xs) s).mem a = v := by
  induction xs generalizing s with
  | nil => simp at hit
  | cons x xs ih =>
    change (execute (cell x ++ emit xs) s).mem a = v
    rw [execute_append]
    by_cases he : ∃ z ∈ xs, a = word b (p+z.1)
    · exact ih (show (execute (cell x) s).reg 95 = _ from hp)
        (fun z hz hh => valid z (List.mem_cons_of_mem x hz) hh) he
    · rw [emit_frame xs (show (execute (cell x) s).reg 95 = _ from hp)
        (fun z hz ha => he ⟨z,hz,ha⟩), frameCell x hp]
      obtain ⟨z,hz,hza⟩ := hit
      have hz' := (List.mem_cons.mp hz).resolve_right (fun hz' => he ⟨z,hz',hza⟩)
      subst z
      rw [hza, State.write_eq]
      exact valid x List.mem_cons_self hza

omit [Field F] in
private theorem binary_mem (op : F → F → F) (base : Nat) (x y : F) :
    (address q base (e x).val (e y).val,(e (op x y)).val) ∈ binary e op base := by
  apply List.mem_map.mpr
  exact ⟨(e x,e y),pairs_mem _ _,by simp⟩

private theorem unary_mem (base : Nat) (x : F) :
    (base+(e x).val,(e x⁻¹).val) ∈ unary e base := by
  apply List.mem_map.mpr
  exact ⟨e x,List.mem_finRange _,by simp⟩

omit [Field F] in
private theorem binary_range {op : F → F → F} {base : Nat} {z : Nat × Nat}
    (h : z ∈ binary e op base) : base ≤ z.1 ∧ z.1 < base+q*q := by
  obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp h
  have h := Address.digit_lt x.isLt y.isLt
  unfold Address.digit at h
  rw [Nat.mul_comm x.val q] at h
  simp only [address]
  omega

private theorem unary_range {base : Nat} {z : Nat × Nat}
    (h : z ∈ unary e base) : base ≤ z.1 ∧ z.1 < base+q := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  have := x.isLt
  simp only
  omega

omit [Field F] in
private theorem binary_inj {op : F → F → F} {base : Nat} {z t : Nat × Nat}
    (hz : z ∈ binary e op base) (ht : t ∈ binary e op base) (he : z.1 = t.1) : z = t := by
  obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp hz
  obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp ht
  have h : Address.digit q x.val y.val = Address.digit q u.val v.val := by
    simp only [address] at he
    unfold Address.digit
    rw [Nat.mul_comm x.val q, Nat.mul_comm u.val q]
    omega
  obtain ⟨r,s⟩ := Address.digit_inj y.isLt v.isLt h
  cases Fin.ext (a:=x) (b:=u) r
  cases Fin.ext (a:=y) (b:=v) s
  rfl

private theorem unary_inj {base : Nat} {z t : Nat × Nat}
    (hz : z ∈ unary e base) (ht : t ∈ unary e base) (he : z.1 = t.1) : z = t := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp ht
  have h : x = y := Fin.ext (by simpa only [Nat.add_right_inj] using he)
  subst y
  rfl

private theorem in_span {z : Nat × Nat} (h : z ∈ init e) : z.1 < span q := by
  simp only [init,List.mem_append] at h
  rcases h with ((h|h)|h)|h
  all_goals first
    | have hh := (binary_range e h).2; simp only [plus,times,minus] at hh; unfold span; omega
    | have hh := (unary_range e h).2; unfold inverse at hh; unfold span; omega

private theorem no_collision {z t : Nat × Nat} (hz : z ∈ init e) (ht : t ∈ init e)
    (he : z.1 = t.1) : z = t := by
  simp only [init,List.mem_append] at hz ht
  rcases hz with ((ha|ha)|ha)|ha <;> rcases ht with ((hb|hb)|hb)|hb
  all_goals first
    | exact binary_inj e ha hb he
    | exact unary_inj e ha hb he
    | exfalso
      have u := binary_range e ha
      have v := binary_range e hb
      simp only [plus,times,minus] at u v
      omega
    | exfalso
      have u := unary_range e ha
      have v := binary_range e hb
      simp only [plus,times,minus,inverse] at u v
      omega
    | exfalso
      have u := binary_range e ha
      have v := unary_range e hb
      simp only [plus,times,minus,inverse] at u v
      omega

private theorem stored (hp : s.reg 95 = word b p) (fit : p+span q ≤ 2^b)
    {z : Nat × Nat} (hz : z ∈ init e) :
    (execute (emit (init e)) s).mem (word b (p+z.1)) = word b z.2 := by
  apply emit_value (init e) hp _ ⟨z,hz,rfl⟩
  intro v hv hp'
  have h1 := in_span e hz
  have h2 := in_span e hv
  have h := congrArg Fin.val hp'
  rw [word_exact (by omega : p+z.1 < 2^b), word_exact (by omega : p+v.1 < 2^b)] at h
  rw [no_collision e hv hz (by omega)]

theorem install (hp : s.reg 95 = word b p) (fit : p+span q ≤ 2^b) :
    let t := execute (emit (init e)) s
    Exec (code e) s (4*span q) t ∧ t.reg 95 = s.reg 95 ∧
    Table e (·+·) t (plus q p) ∧ Table e (·*·) t (times q p) ∧
    Table e (·-·) t (minus q p) ∧ Append.Inverses e t (inverse q p) ∧
    ∀ a : Word b, a.val < p ∨ p+span q ≤ a.val → t.mem a = s.mem a := by
  intro t
  refine ⟨by rw [← code_len e]; exact block_exec _ _,emit_mem _,?_,?_,?_,?_,?_⟩
  · intro x y
    have h := stored e hp fit (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (binary_mem e (·+·) (plus q 0) x y))))
    simpa only [t, enc, plus, address, Nat.zero_add, ← Nat.add_assoc] using h
  · intro x y
    have h := stored e hp fit (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (binary_mem e (·*·) (times q 0) x y))))
    simpa only [t, enc, times, address, Nat.zero_add, ← Nat.add_assoc] using h
  · intro x y
    have h := stored e hp fit (List.mem_append_left _
      (List.mem_append_right _ (binary_mem e (·-·) (minus q 0) x y)))
    simpa only [t, enc, minus, address, Nat.zero_add, ← Nat.add_assoc] using h
  · intro x
    have h := stored e hp fit (List.mem_append_right _ (unary_mem e (inverse q 0) x))
    simpa only [t, enc, inverse, Nat.zero_add, ← Nat.add_assoc] using h
  · intro a ha
    apply emit_frame _ hp
    intro z hz he
    have hh := in_span e hz
    rw [he,word_exact (by omega : p+z.1 < 2^b)] at ha
    omega

end WMI.PivotCache.FieldInit
