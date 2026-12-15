import WMI.SearchStackDecode

/-!
# In-place physical move queue and launch of a numerical pivot

Consumes the parser's root-to-terminal labels, updates the active
cursor from the *first physical leaving index*, and stages the first
exchange with the register convention of PivotCache.Move.
-/
namespace WMI.Search.Parser
open WMI.RAM WMI.GX

variable {b r n u h l k a : ℕ} {s t : State b}
variable {F₀ F₁ : Type} {B₀ B₁ : Fin r → ℕ} {G₀ : F₀ → ℕ} {G₁ : F₁ → ℕ}
variable {σ₀ : F₀ ≃ Fin n} {σ₁ : F₁ ≃ Fin n}
variable {ms : List (Table.Move (Fin r) F₀)} {ns : List (Table.Move F₁ (Fin r))}

/-- The input stream has the tag order of the accepted path rather than
the physical move order. No priority is needed by the numerical kernel. -/
def Tags (s : State b) (B₀ B₁ : Fin r → ℕ) (G₀ : F₀ → ℕ) (G₁ : F₁ → ℕ) :
    ℕ → List (Table.Move (Fin r) F₀) → List (Table.Move F₁ (Fin r)) → Prop
  | _,[],[] => True
  | u,x::xs,y::ys => Cells s u (B₀ x.g) (G₀ x.h) (G₁ y.g) (B₁ y.h) ∧
       Tags s B₀ B₁ G₀ G₁ (u+4) xs ys
  | _,_,_ => False

def Queue (s : State b) (σ₀ : F₀ ≃ Fin n) (σ₁ : F₁ ≃ Fin n) :
    ℕ → List (Table.Move (Fin r) F₀) → List (Table.Move F₁ (Fin r)) → Prop
  | _,[],[] => True
  | u,x::xs,y::ys => Cells s u x.g.val (σ₀ x.h).val y.h.val (σ₁ y.g).val ∧
      Queue s σ₀ σ₁ (u+4) xs ys
  | _,_,_ => False

theorem Tags.stable (h : Tags s B₀ B₁ G₀ G₁ u ms ns)
    (fr : ∀ z : Word b, u ≤ z.val → t.mem z = s.mem z) (hi : u+4*ms.length < 2^b) :
    Tags t B₀ B₁ G₀ G₁ u ms ns := by
  induction ms generalizing u ns with
  | nil => exact (by cases ns <;> exact h)
  | cons x xs ih =>
    cases ns with
    | nil => exact h
    | cons y ys =>
      rw [List.length_cons] at hi
      obtain ⟨⟨a,d,e,f⟩,tail⟩ := h
      refine ⟨⟨?_,?_,?_,?_⟩,ih tail (fun z hz => fr _ (by omega)) (by omega)⟩
      all_goals rwa [fr _ (by rw [word_exact (by omega)] <;> omega)]

theorem Queue.stable (h : Queue s σ₀ σ₁ u ms ns) (fr : t.mem = s.mem) :
    Queue t σ₀ σ₁ u ms ns := by
  induction ms generalizing u ns with
  | nil => cases ns <;> exact h
  | cons x xs ih =>
    cases ns with
    | nil => exact h
    | cons y ys =>
      obtain ⟨c,tail⟩ := h
      refine ⟨?_,ih tail⟩
      unfold Cells
      rw [fr]
      exact c

theorem run_queue (g : Moving s u l h r (4*ms.length))
    (L : Bank s l u B₀ G₀ σ₀) (R : Bank s h u B₁ G₁ σ₁)
    (inp : Tags s B₀ B₁ G₀ G₁ u ms ns)
    (space : u+4*ms.length < 2^b) :
    ∃ t, Exec (.loop 164 (block decode)) s (26*ms.length+1) t ∧
      Queue t σ₀ σ₁ u ms ns ∧ Frame s t u (4*ms.length) := by
  induction ms generalizing u s ns with
  | nil =>
    cases ns with
    | nil => exact ⟨s,.stop g.todo,trivial,fun _ _ => rfl⟩
    | cons => contradiction
  | cons x xs ih =>
    cases ns with
    | nil => contradiction
    | cons y ys =>
      rw [List.length_cons,Nat.mul_add,Nat.mul_one] at space g ⊢
      obtain ⟨cells,more⟩ := inp
      obtain ⟨gu,data,fr⟩ := decoded g L R x.g y.h x.h y.g cells space
      have keep := fun z hz => fr z (Or.inl hz)
      have Lu := L.shift (k:=u+4) (by omega) keep (by omega)
      have Ru := R.shift (k:=u+4) (by omega) keep (by omega)
      have tail := Tags.stable more (fun z hz => fr z (Or.inr hz)) (by omega)
      obtain ⟨t,he,hq,ht⟩ := ih gu Lu Ru tail (by omega)
      have test : s.reg 164 ≠ word b 0 := by
        intro eq
        have hx := congrArg Fin.val (g.todo.symm.trans eq)
        rw [word_exact (by omega),word_val,Nat.zero_mod] at hx
        omega
      have len : 26*xs.length + 26 + 1 = 1+decode.length+1+(26*xs.length+1) := by
        rw [show decode.length = 24 from rfl];omega
      rw [len,Nat.mul_add,Nat.mul_one]
      refine ⟨t,.more test (block_exec _ _) he,⟨?_,hq⟩,?_⟩
      · obtain ⟨a,d,e,f⟩ := data
        constructor
        · rw [ht _ (by rw [word_exact (by omega)];omega)];exact a
        · refine ⟨?_,?_,?_⟩ <;> rw [ht _ (by rw [word_exact (by omega)];omega)] <;> assumption
      · intro z hz
        rw [ht z (by omega),fr z (by omega)]

def prep : List Op := [.mov 162 163,.mov 164 165]
def select : List Op :=
  [.mov 101 178,.load 103 163,.alu .add 141 103 166,.alu .add 162 163 166,.load 104 162]
def launch : Cmd :=
  .seq (block prep) (.seq (.loop 164 (block decode)) (block select))

theorem launch_preserves {m : ℕ} (run : Exec launch s m t) (z : Reg)
    (hz : z.val < 101 ∨ z.val = 102 ∨ (104 < z.val ∧ z.val < 141) ∨
      (141 < z.val ∧ z.val < 162) ∨ z.val = 163 ∨ z.val = 165 ∨ z.val = 166 ∨
      z.val = 170 ∨ 176 < z.val) : t.reg z = s.reg z := by
  apply PivotCache.Move.Preserves.value run
  have ne (j : Reg) (hj : j.val = 101 ∨ j.val = 103 ∨ j.val = 104 ∨ j.val = 141 ∨
      j.val = 162 ∨ j.val = 164 ∨ (167 ≤ j.val ∧ j.val ≤ 169) ∨
      (171 ≤ j.val ∧ j.val ≤ 176)) : z ≠ j := by rintro rfl;omega
  simp only [launch,prep,decode,select,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)


theorem launch_queue {x : Table.Move (Fin r) F₀} {y : Table.Move F₁ (Fin r)}
    (L : Bank s l u B₀ G₀ σ₀) (R : Bank s h u B₁ G₁ σ₁)
    (inp : Tags s B₀ B₁ G₀ G₁ u (x::ms) (y::ns))
    (space : u+4*(x::ms).length < 2^b)
    (labels : s.reg 100 = word b a) (rows : s.reg 102 = word b r)
    (ptr : s.reg 163 = word b u) (depth : (s.reg 165).val = 4*(x::ms).length)
    (one : s.reg 166 = word b 1) (left : s.reg 178 = word b l) (right : s.reg 179 = word b h) :
    ∃ t, Exec launch s (26*(x::ms).length+8) t ∧
      Queue t σ₀ σ₁ u (x::ms) (y::ns) ∧ Frame s t u (4*(x::ms).length) ∧
      PivotCache.Labels.Args t a l x.g (σ₀ x.h) ∧ (t.reg 141).val = x.g.val+1 := by
  have g : Moving (execute prep s) u l h r (4*(x::ms).length) :=
    ⟨ptr,by change s.reg 165 = _;rw [←depth,word_round],one,left,right,rows⟩
  have Lu := L.shift (t:=execute prep s) (by omega) (fun _ _ => rfl) le_rfl
  have Ru := R.shift (t:=execute prep s) (by omega) (fun _ _ => rfl) le_rfl
  have input := inp.stable (t:=execute prep s) (fun _ _ => rfl) space
  obtain ⟨v,he,hq,fr⟩ := run_queue g Lu Ru input space
  let t := execute select v
  have run : Exec launch s (26*(x::ms).length+8) t := by
    rw [show 26*(x::ms).length+8=prep.length+((26*(x::ms).length+1)+select.length) by
      rw [show prep.length = 2 from rfl,show select.length = 5 from rfl];omega]
    exact .seq (block_exec _ _) (.seq he (block_exec _ _))
  have first : t.reg 103 = word b x.g.val := by
    change v.mem (t.reg 163) = _
    rw [launch_preserves run 163 (by decide),ptr];exact hq.1.1
  have second : t.reg 104 = word b (σ₀ x.h).val := by
    change v.mem (Bin.eval .add (t.reg 163) (t.reg 166)) = _
    rw [launch_preserves run 163 (by decide),launch_preserves run 166 (by decide),ptr,one,add]
    exact hq.1.2.1
  have inv : t.reg 101 = word b l := by
    change t.reg 178 = _
    rw [launch_preserves run 178 (by decide),left]
  have hh := L.low
  refine ⟨_,run,hq.stable rfl,fr,⟨(launch_preserves run 100 (by decide)).trans labels,inv,
    (launch_preserves run 102 (by decide)).trans rows,first,second⟩,?_⟩
  change (Bin.eval .add (t.reg 103) (t.reg 166)).val = _
  rw [first,launch_preserves run 166 (by decide),one,add,word_exact (by omega)]

end WMI.Search.Parser

