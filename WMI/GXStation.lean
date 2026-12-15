import WMI.GXSelector
import WMI.GXBroadcast

/-!
# Persistent read-only data inside the four relaxation arenas

For each orientation one of the two price vectors varies with the
destination; it must survive every invocation. The other operand and
the clock are replaced by a scalar broadcast before the operation.
-/
namespace WMI.GX.Net.Physical.Book
open WMI.RAM WMI.GX.Bits WMI.GX.Dist Lane Lane.Stream

variable {E K : Type} {r b : ℕ} {g : Book E K r b} {s t z : State b} {a : Bank}

theorem end_unique {c : Cmd} {l n : ℕ} (h : Exec c s l t) (e : Exec c s n z) : t = z := by
  induction h generalizing n z with
  | skip => cases e;rfl
  | op => cases e;rfl
  | seq _ _ ih₀ ih₁ =>
    cases e with
    | seq e₀ e₁ => cases ih₀ e₀;exact ih₁ e₁
  | yes hn _ ih =>
    cases e with
    | yes _ e => exact ih e
    | no he _ => contradiction
  | no hn _ ih =>
    cases e with
    | no _ e => exact ih e
    | yes he _ => contradiction
  | stop hn =>
    cases e with
    | stop => rfl
    | more he _ _ => contradiction
  | more hn _ _ ih₀ ih₁ =>
    cases e with
    | more _ e₀ e₁ => cases ih₀ e₀;exact ih₁ e₁
    | stop he => contradiction

def moving (a : Bank) : Reg := if a.1 then 100 else 102
def fixed (a : Bank) : Reg := if a.1 then 102 else 100

def Guard (g : Book E K r b) (x : ℕ) : Prop :=
  x < g.space.base ∨ g.time ≤ x ∨
  ∃ a j, j ≤ g.count a ∧ (g.space.plan a).atP j (moving a) ≤ x ∧
    x < (g.space.plan a).atP j (moving a) + planes r

def Still (g : Book E K r b) (s t : State b) :=
  ∀ x : Word b, g.Guard x.val → t.mem x = s.mem x

theorem Still.trans (h : g.Still s t) (k : g.Still t z) : g.Still s z :=
  fun x hx => (k x hx).trans (h x hx)

theorem Still.of_mem (he : t.mem = s.mem) : g.Still s t := fun x _ => congrFun he x

theorem inside_port {p : Reg} {j : ℕ} (hj : j ≤ g.count a) (hp : Port p) :
    g.space.lo a ≤ (g.space.plan a).atP j p ∧
    (g.space.plan a).atP j p + planes r ≤ g.space.hi a := by
  unfold count at hj
  rw [g.group_size] at hj
  exact ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
    (offset hj _ _ _ hp.2).trans (Nat.le_add_right _ _)⟩

theorem Guard.localize {x : ℕ} (h : g.Guard x) (lo : g.space.lo a ≤ x) (hi : x < g.space.hi a) :
    ∃ j, j ≤ g.count a ∧ (g.space.plan a).atP j (moving a) ≤ x ∧
      x < (g.space.plan a).atP j (moving a) + planes r := by
  have hl : g.space.base ≤ g.space.lo a := Nat.le_add_right _ _
  have hu := g.frame_hi a
  rcases h with hx|hx|⟨u,j,hj,hl',hu'⟩
  · omega
  · omega
  by_cases he : a = u
  · subst u;exact ⟨j,hj,hl',hu'⟩
  obtain ⟨h₁,h₂⟩ := inside_port hj (p:=moving u) (by unfold moving;split <;> decide)
  have hs := g.space.sep he
  omega

theorem Guard.avoid {x : ℕ} {p : Reg} {i : ℕ} (h : g.Guard x) (hi : i ≤ g.count a)
    (hp : Port p) (hne : p ≠ moving a) :
    x < (g.space.plan a).atP i p ∨ (g.space.plan a).atP i p + planes r ≤ x := by
  by_contra! bad
  obtain ⟨hl,hu⟩ := inside_port hi hp
  obtain ⟨j,hj,hl',hu'⟩ := h.localize (hl.trans bad.1) (bad.2.trans_le hu)
  have hj' : j ≤ packets (extent g.labels.length r a) b := by
    simpa only [count,g.group_size] using hj
  have hi' : i ≤ packets (extent g.labels.length r a) b := by
    simpa only [count,g.group_size] using hi
  have hh := Stream.apart a.1 (g.space.lo a) (planes r) hi' hj' hp
    (v:=moving a) (by unfold moving;split <;> decide) hne
  change (g.space.plan a).atP i p + planes r ≤ (g.space.plan a).atP j (moving a) ∨
    (g.space.plan a).atP j (moving a) + planes r ≤ (g.space.plan a).atP i p at hh
  omega

theorem Still.masked {u v da dc : ℕ} {a : Bank}
    (inputs : Inputs s (g.space.lo a) (packets (extent g.labels.length r a) b) (planes r) u v da dc)
    (e : Exec (maskedCode a.1) s (Stream.total r (packets (extent g.labels.length r a) b)) t) :
    g.Still s t := by
  obtain ⟨w,t',e',_,_,_,fr,_,sw,_⟩ := maskedRow a.1 (g.space.fit a) inputs
  cases end_unique e e'
  intro x hx
  by_cases out : x.val < g.space.lo a ∨ g.space.hi a ≤ x.val
  · exact mask_frame (g.space.fit a) fr sw _ out
  push Not at out
  obtain ⟨j,hj,_,hu⟩ := hx.localize out.1 out.2
  have hu' : (g.space.plan a).atP j (moving a) + planes r ≤ (g.space.plan a).mask := by
    unfold count at hj
    rw [g.group_size] at hj
    exact offset hj _ _ _ (by unfold moving;split <;> decide)
  rw [sw x ?_,fr x (.inl (hu.trans_le hu'))]
  intro i _ hi p h₁ h₂
  exact hx.avoid (show i ≤ g.count a by rw [count,g.group_size];exact hi.le)
    ⟨by omega,h₂⟩ (by unfold moving;split <;> rintro rfl <;> revert h₁ <;> decide)

variable [DecidableEq E] {d : V E r → ℕ}

theorem Still.mate {v : V E r} (h : Frame s t (g.directory.addr v) (planes r)) :
    g.Still s t := by
  intro x hx
  apply h.mem
  have hj : (g.pos v).2 / b ≤ g.count (g.pos v).1 := by
    rw [count,g.group_size]
    exact (packet g.space.positive (g.valid v)).le
  have ha := hx.avoid hj (p:=103) (by decide) (by unfold moving; split <;> decide)
  rw [g.space.head] at ha
  exact ha

theorem broadcast_keeps {p : Reg} (hp : p = fixed a ∨ p = 101)
    (h : Frame s t ((g.space.plan a).atP 0 p) (planes r)) (img : Mate.Image g.directory s d) :
    g.Still s t ∧ Mate.Image g.directory t d := by
  have port : Port p := by rcases hp with rfl|rfl <;> first | decide | unfold fixed;split <;> decide
  have ne : p ≠ moving a := by
    rcases hp with rfl|rfl <;> rcases a with ⟨i,j⟩ <;> cases i <;> cases j <;> decide
  refine ⟨fun x hx => h.mem x (hx.avoid (Nat.zero_le _) port ne),?_⟩
  intro v
  have hs := g.directory.fits v
  have hv := img v
  refine ⟨hv.1,?_⟩
  intro j hj
  rw [h.mem _ ?_]
  · exact hv.2 j hj
  rw [word_exact (by omega)]
  change g.space.addr (g.pos v).1 (g.pos v).2 + j < _ ∨
    _ ≤ g.space.addr (g.pos v).1 (g.pos v).2 + j
  by_cases he : (g.pos v).1 = a
  · have hq := packet g.space.positive (g.valid v)
    rw [he] at hq ⊢
    have ho := Stream.apart a.1 (g.space.lo a) (planes r) (Nat.zero_le _) hq.le port
      (v:=103) (by decide) (by rcases hp with rfl|rfl <;> first | decide | unfold fixed;split <;> decide)
    change (g.space.plan a).atP 0 p + planes r ≤ (g.space.plan a).atP ((g.pos v).2/b) 103 ∨
      (g.space.plan a).atP ((g.pos v).2/b) 103 + planes r ≤ (g.space.plan a).atP 0 p at ho
    rw [g.space.head] at ho
    omega
  · have h₁ := g.space.sep he
    have h₂ := g.space.inside _ (g.valid v)
    have h₃ := inside_port (Nat.zero_le (g.count a)) port
    omega

end WMI.GX.Net.Physical.Book
