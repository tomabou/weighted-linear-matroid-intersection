import WMI.PivotTwinIssue

/-!
# Executing both sides of a whole accepted stream

The data movement and both guards are real instructions. The unsigned
depth register counts *words* and is decreased by four per iteration.
`Replay` records the price of each threshold branch on that same trace.
-/
namespace WMI.PivotCache.Twin
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.GX
variable {F : Type} [Field F] {b q r n g h u a k : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ}
  {B T : Book F r n} {x : Bool} {P : Engines e η g h}
  {L R : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)}
  {ms : List (Table.Move (Fin r) L)} {ns : List (Table.Move R (Fin r))}

def Engines.play (P : Engines e η g h) : Cmd :=
  .loop 165 (.seq (P.issue false) (.seq (P.issue true) (block bump)))

inductive Replay (P : Engines e η g h) (σ : L ≃ Fin (n+r)) (τ : R ≃ Fin (n+r)) :
    Book F r n → List (Table.Move (Fin r) L) → List (Table.Move R (Fin r)) →
    Book F r n → ℕ → Prop
  | done (B : Book F r n) : Replay P σ τ B [] [] B 1
  | more {B T : Book F r n} {i j k : ℕ} {ms ns}
      (l : Table.Move (Fin r) L) (z : Table.Move R (Fin r))
      (sl : B.slack) (p₀ : Price P false r n ((B.cache false).history.length+1) i)
      (p₁ : Price P true r n ((B.cache true).history.length+1) j)
      (tail : Replay P σ τ ((B.advance false l.g (σ l.h)).advance true z.h (τ z.g)) ms ns T k) :
      Replay P σ τ B (l::ms) (z::ns) T
        (1+((12+(B.ticks q g h false (σ l.h)+i))+((12+(B.ticks q g h true (τ z.g)+j))+3))+1+k)

theorem Book.stays (B : Book F r n) {x y : Bool} (different : y ≠ x)
    (i : Fin r) (j : Fin (n+r)) :
    (B.advance x i j).layout y = B.layout y := by
  rw [Book.advance,Book.limit_labels]
  simp [Book.exchange,Book.put,different]

theorem Book.takes (B : Book F r n) (x : Bool) (i : Fin r) (j : Fin (n+r)) :
    (B.advance x i j).layout x = (B.layout x).swap i j := by
  rw [Book.advance,Book.limit_labels]
  simp [Book.exchange,Book.put]

theorem Book.ticks_eq (B : Book F r n) (q g h : ℕ) {x y : Bool} (different : y ≠ x)
    (i : Fin r) (j l : Fin (n+r)) :
    (B.advance x i j).ticks q g h y l = B.ticks q g h y l := by
  unfold Book.ticks
  rw [Book.stays _ different,Book.untouched _ different]

theorem Present.play (H : Present e B s hb g h) (width : P.Fits n b)
    (sl : B.slack) (K : Pins s r n u (4*ms.length)) (G : Band P b r n u (4*ms.length))
    (Q : Search.Parser.Queue s σ τ u ms ns) :
    ∃ t T cpu, Exec P.play s cpu t ∧ Present e T t hb g h ∧ T.slack ∧
      Replay P σ τ B ms ns T cpu ∧ Saved P s t r n ∧
      Pins t r n (u+4*ms.length) 0 ∧ Guarded s t := by
  induction ms generalizing B s u ns with
  | nil =>
    cases ns with
    | nil => exact ⟨s,B,1,.stop K.count,H,sl,.done B,fun _ _ => rfl,K,rfl,rfl⟩
    | cons _ _ => exact False.elim Q
  | cons l ls ih =>
    cases ns with
    | nil => exact False.elim Q
    | cons z zs =>
      rw [List.length_cons] at K G ⊢
      have fit := G.fit
      have flag : s.reg 165 ≠ word b 0 := by rw [K.count];exact wNonzero (by omega) (by omega)
      have cell₀ : PairAt s u false l.g (σ l.h) := ⟨Q.1.1,Q.1.2.1⟩
      obtain ⟨v,i,he₀,V,fr₀,Kv,U₀,p₀,sl₀⟩ := H.issue width sl K cell₀
      have Q' := G.queue fr₀ Q
      have cell₁ : PairAt v u true z.h (τ z.g) := ⟨Q'.1.2.2.1,Q'.1.2.2.2⟩
      obtain ⟨w,j,he₁,W,fr₁,Kw,U₁,p₁,sl₁⟩ := V.issue width sl₀ Kv cell₁
      rw [Book.ticks_eq B q g h (by decide : true ≠ false)] at he₁
      rw [Book.untouched B (by decide : true ≠ false)] at p₁
      obtain ⟨he₂,mem,K',U₂⟩ := Kw.bump (by omega)
      have QQ := (G.queue (fr₀.trans fr₁) Q).2.stable mem
      obtain ⟨t,T,cpu,he₃,H',sl',tail,fr₃,Kt,U₃⟩ := ih (W.mem mem) sl₁ K' G.next QQ
      refine ⟨t,T,_,.more flag (.seq he₀ (.seq he₁ he₂)) he₃,H',sl',
        .more l z sl p₀ p₁ tail,?_,?_,((U₀.trans U₁).trans U₂).trans U₃⟩
      · exact (fr₀.trans fr₁).trans (fun a ha => (fr₃ a ha).trans (congrFun mem a))
      · rw [show u+4*(ls.length+1)=u+4+4*ls.length by omega]
        exact Kt

variable {E : Type} {π : E ≃ Fin (cols r n)} {c : Grid F r n}
  {z : Layout E L F r} {w : Layout E R F r}

/-- Absolute permanent label encoding, slot encoding and the whole
dictionary, not merely its current nonbasic support, commute. -/
structure View (π : E ≃ Fin (cols r n)) (σ : L ≃ Fin (n+r))
    (c : Grid F r n) (z : Layout E L F r) : Prop where
  basic : ∀ i, c.basic i = π (z.basic i)
  free : ∀ j, c.free (σ j) = π (z.free j)
  field : ∀ i j, c.A i (π j) = z.A i j

theorem View.exchange [DecidableEq L] (H : View π σ c z) (i : Fin r) (j : L) :
    View π σ (c.swap i (σ j)) (z.swap i j) := by
  constructor
  · intro t
    rw [Layout.swap_basic,Layout.swap_basic]
    by_cases h : t=i
    · subst t;simp [H.free]
    · rw [Function.update_of_ne h,Function.update_of_ne h,H.basic]
  · intro t
    rw [Layout.swap_free,Layout.swap_free]
    by_cases h : t=j
    · subst t;simp [H.basic]
    · rw [Function.update_of_ne (σ.injective.ne h),Function.update_of_ne h,H.free]
  · intro l a
    simp only [Layout.swap,GX.pivot,Matrix.of_apply,H.free,H.field]

theorem Replay.layouts [DecidableEq L] [DecidableEq R] (A : Replay P σ τ B ms ns T k)
    (left : View π σ (B.layout false) z) (right : View π τ (B.layout true) w) :
    View π σ (T.layout false) (z.applyLeft ms) ∧
    View π τ (T.layout true) (w.applyRight ns) := by
  induction A generalizing z w with
  | done => exact ⟨left,right⟩
  | @more B T i j k ms ns a c _ _ _ _ ih =>
    apply ih (z:=z.swap a.g a.h) (w:=w.swap c.h c.g)
    · rw [Book.stays _ (by decide : false ≠ true),Book.takes]
      exact left.exchange _ _
    · rw [Book.takes,Book.stays _ (by decide : true ≠ false)]
      exact right.exchange _ _

end WMI.PivotCache.Twin
