import WMI.Signed

/-!
# The in-place Hungarian update over an arbitrary endpoint tape

Each endpoint, including a placeholder, has four consecutive words:
oriented signed price, priority, saturated distance and edit bit.
A single program handles both orientations and restores the edit bits
to zero. It does not compute the distances or sort the updated priorities.
-/

namespace WMI.Adjust

open WMI.RAM WMI.GX

structure Entry where
  key : Key
  dist : Nat

def update (top D : Nat) (e : Entry) : Entry :=
  ⟨liftBy top D e.dist e.key, e.dist⟩

def Legal (b top D : Nat) (e : Entry) : Prop :=
  e.key.t ≤ top ∧ e.dist < 2^b ∧ Signed.Fits b (update top D e).key.p

variable {b p n top D : Nat} {s t : State b} {e : Entry} {es : List Entry}

structure At (s : State b) (p : Nat) (e : Entry) : Prop where
  price : Signed.dec (s.mem (word b p)) = e.key.p
  priority : (s.mem (word b (p+1))).val = e.key.t
  distance : (s.mem (word b (p+2))).val = e.dist
  edited : (s.mem (word b (p+3))).val = e.key.edited.toNat

def Tape (s : State b) : Nat → List Entry → Prop
  | _, [] => True
  | p, e :: es => At s p e ∧ Tape s (p+4) es

def Outside (s t : State b) (p k : Nat) : Prop :=
  ∀ a : Word b, a.val < p ∨ p + k ≤ a.val → t.mem a = s.mem a

structure Ready (s : State b) (p n top D : Nat) : Prop where
  cursor : s.reg 230 = word b p
  rem : s.reg 231 = word b n
  high : s.reg 223 = word b top
  cutoff : s.reg 224 = word b D
  one : s.reg 232 = word b 1
  step : s.reg 233 = word b 4

def setup : List Op := [.lit 232 1, .lit 233 4]

def read : List Op :=
  [.load 221 230, .alu .add 234 230 232, .load 222 234,
   .alu .add 235 234 232, .load 225 235]

def write : List Op :=
  [.store 230 221, .store 234 222, .alu .add 236 235 232,
   .store 236 229, .alu .add 230 230 233, .alu .sub 231 231 232]

def body : List Op := read ++ Signed.lift ++ write

def code : Cmd := .seq (block setup) (.loop 231 (block body))

private theorem add (x y : Nat) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem round (x : Word b) : Signed.enc b (Signed.dec x) = x := by
  unfold Signed.dec
  split
  · rw [Signed.enc_nat, word_round]
  · unfold Signed.enc
    rw [Int.sub_emod_right, ← Int.natCast_mod, Int.toNat_natCast,
      Nat.mod_eq_of_lt x.isLt, word_round]

private theorem At.congr (h : At s p e)
    (frame : ∀ i < 4, t.mem (word b (p+i)) = s.mem (word b (p+i))) : At t p e :=
  ⟨by rw [show p = p + 0 by rfl, frame 0 (by decide)]; exact h.price,
    by rw [frame 1 (by decide)]; exact h.priority,
    by rw [frame 2 (by decide)]; exact h.distance,
    by rw [frame 3 (by decide)]; exact h.edited⟩

private theorem Tape.congr (h : Tape s p es) (fit : p + 4*es.length < 2^b)
    (frame : ∀ a : Word b, p ≤ a.val → t.mem a = s.mem a) : Tape t p es := by
  induction es generalizing p with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨hh, ht⟩ := h
    rw [List.length_cons] at fit
    refine ⟨hh.congr ?_, ih ht (by omega) (by intro a ha; apply frame; omega)⟩
    intro i hi
    apply frame
    rw [word_exact (by omega)]
    omega

private theorem distinct {i j : Nat} (fit : p + 4 < 2^b)
    (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    word b (p+i) ≠ word b (p+j) := by
  intro he
  have h := congrArg Fin.val he
  rw [word_exact (by omega : p+i < 2^b), word_exact (by omega : p+j < 2^b)] at h
  omega

private theorem one (hr : Ready s p (n+1) top D) (ha : At s p e) (hl : Legal b top D e)
    (fit : p+4 < 2^b) (hn : n+1 < 2^b) (ht : (D+1)*(top+1) ≤ 2^b) (hd : D < 2^b) :
    let t := execute body s
    Ready t (p+4) n top D ∧ At t p (update top D e) ∧ Outside s t p 4 := by
  intro t
  let u := execute read s
  let v := execute Signed.lift u
  have h1 : u.reg 234 = word b (p+1) := by
    change Bin.eval .add (s.reg 230) (s.reg 232) = _
    rw [hr.cursor, hr.one, add]
  have h2 : u.reg 235 = word b (p+2) := by
    change Bin.eval .add (u.reg 234) (s.reg 232) = _
    rw [h1, hr.one, add]
  have h3 : Bin.eval .add (u.reg 235) (s.reg 232) = word b (p+3) := by
    rw [h2, hr.one, add]
  have abi : Signed.LiftABI u e.key top D e.dist := by
    refine ⟨?_, ?_, hr.high, hr.cutoff, ?_⟩
    · change s.mem (s.reg 230) = _
      rw [hr.cursor, ← ha.price, round]
    · change s.mem (u.reg 234) = _
      rw [h1, ← ha.priority, word_round]
    · change s.mem (u.reg 235) = _
      rw [h2, ← ha.distance, word_round]
  obtain ⟨_, _, hp, hv, he, _⟩ := Signed.lift_exact abi (by omega) hd hl.2.1 hl.1 ht hl.2.2
  have mem : t.mem =
      (((s.write (word b p) (v.reg 221)).write (word b (p+1)) (v.reg 222)).write
       (word b (p+3)) (v.reg 229)).mem := by
    change (((s.write (s.reg 230) (v.reg 221)).write (u.reg 234) (v.reg 222)).write
      (Bin.eval .add (u.reg 235) (s.reg 232)) (v.reg 229)).mem = _
    rw [hr.cursor, h1, h3]
  have h01 : word b p ≠ word b (p+1) := distinct (i := 0) fit (by decide) (by decide) (by decide)
  have h03 : word b p ≠ word b (p+3) := distinct (i := 0) fit (by decide) (by decide) (by decide)
  have h13 : word b (p+1) ≠ word b (p+3) := distinct fit (by decide) (by decide) (by decide)
  have h23 : word b (p+2) ≠ word b (p+3) := distinct fit (by decide) (by decide) (by decide)
  have h21 : word b (p+2) ≠ word b (p+1) := distinct fit (by decide) (by decide) (by decide)
  have h20 : word b (p+2) ≠ word b p := distinct (j := 0) fit (by decide) (by decide) (by decide)
  refine ⟨⟨?_, ?_, hr.high, hr.cutoff, hr.one, hr.step⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · change Bin.eval .add (s.reg 230) (s.reg 233) = _
    rw [hr.cursor, hr.step, add]
  · change Bin.eval .sub (s.reg 231) (s.reg 232) = _
    rw [hr.rem, hr.one, Bin.eval, word_exact hn, word_exact (by omega : 1 < 2^b)]
    apply Fin.ext
    rw [word_val, word_val, show n+1+2^b-1 = n+2^b by omega, Nat.add_mod_right]
  · rw [mem, State.write_ne _ _ h03, State.write_ne _ _ h01, State.write_eq]
    exact hp
  · rw [mem, State.write_ne _ _ h13, State.write_eq]
    exact hv
  · rw [mem, State.write_ne _ _ h23, State.write_ne _ _ h21, State.write_ne _ _ h20]
    exact ha.distance
  · rw [mem, State.write_eq]
    exact he
  · intro a arg
    have ne (i : Nat) (hi : i < 4) : a ≠ word b (p+i) := by
      intro h
      rw [h, word_exact (by omega : p+i < 2^b)] at arg
      omega
    rw [mem, State.write_ne _ _ (ne 3 (by decide)), State.write_ne _ _ (ne 1 (by decide)),
      State.write_ne _ _ (show a ≠ word b p from ne 0 (by decide))]

private theorem sweep (hr : Ready s p es.length top D) (ha : Tape s p es)
    (hl : ∀ e ∈ es, Legal b top D e)
    (fit : p+4*es.length < 2^b) (ht : (D+1)*(top+1) ≤ 2^b) (hd : D < 2^b) :
    ∃ t, Exec (.loop 231 (block body)) s (23*es.length+1) t ∧
      Tape t p (es.map (update top D)) ∧ Outside s t p (4*es.length) := by
  induction es generalizing p s with
  | nil => exact ⟨s, .stop hr.rem, trivial, fun _ _ => rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at fit hr ⊢
    obtain ⟨hx, hxs⟩ := ha
    obtain ⟨hr', hx', frame⟩ := one hr hx (hl x (by simp)) (by omega) (by omega) ht hd
    have tail := hxs.congr (t := execute body s) (by omega) (fun a h => frame a (Or.inr h))
    obtain ⟨u, run, output, rest⟩ := ih hr' tail (fun y hy => hl y (List.mem_cons_of_mem x hy))
      (by omega)
    have nonzero : s.reg 231 ≠ word b 0 := by
      rw [hr.rem]
      intro h
      have hv := congrArg Fin.val h
      rw [word_exact (by omega : xs.length+1 < 2^b), word_exact (by omega : 0 < 2^b)] at hv
      omega
    have tick : Exec (block body) s 21 (execute body s) := block_exec _ _
    rw [show 23*(xs.length + 1)+1 = 1+21+1+(23*xs.length+1) by omega]
    refine ⟨u, .more nonzero tick run, ⟨hx'.congr ?_, output⟩, ?_⟩
    · intro i hi
      apply rest
      rw [word_exact (by omega : p+i < 2^b)]
      omega
    · intro a arg
      exact (rest a (by omega)).trans (frame a (by omega))

theorem program (ha : Tape s p es) (hl : ∀ e ∈ es, Legal b top D e)
    (fit : p+4*es.length < 2^b) (ht : (D+1)*(top+1) ≤ 2^b) (hd : D < 2^b)
    (hp : s.reg 230 = word b p) (hn : s.reg 231 = word b es.length)
    (hm : s.reg 223 = word b top) (hc : s.reg 224 = word b D) :
    ∃ t, Exec code s (23*es.length+3) t ∧
      Tape t p (es.map (update top D)) ∧ Outside s t p (4*es.length) := by
  let u := execute setup s
  have ready : Ready u p es.length top D := ⟨hp, hn, hm, hc, rfl, rfl⟩
  have arg : Tape u p es := ha.congr fit (by intros; rfl)
  obtain ⟨v, loop, out, frame⟩ := sweep ready arg hl fit ht hd
  rw [show 23*es.length+3 = 2+(23*es.length+1) by omega]
  exact ⟨v, .seq (block_exec setup _) loop, out, frame⟩

theorem compiled (ha : Tape s p es) (hl : ∀ e ∈ es, Legal b top D e)
    (fit : p+4*es.length < 2^b) (ht : (D+1)*(top+1) ≤ 2^b) (hd : D < 2^b)
    (hp : s.reg 230 = word b p) (hn : s.reg 231 = word b es.length)
    (hm : s.reg 223 = word b top) (hc : s.reg 224 = word b D)
    (text : code.span < 2^b) :
    ∃ t, run (compile code) (23*es.length+4) (word b 0) s = some t ∧
      Tape t p (es.map (update top D)) ∧ Outside s t p (4*es.length) := by
  obtain ⟨t, h, out, frame⟩ := program ha hl fit ht hd hp hn hm hc
  exact ⟨t, h.run_compile text, out, frame⟩

variable {E K : Type} [Field K] {r : Nat}
  {D₀ D₁ : Matrix (Fin r) E K}
  {c : Scale D₀ D₁} {g : c.At} {x y : E ⊕ Fin r → Int} {Δ : Nat}
  {d₀ d₁ : E ⊕ Fin r → Nat}

/-- Row order and endpoint labels are fixed independently of the numerical
prices. A single tape may mix left and right records in any order. -/
structure Endpoint (E : Type) where
  side : Bool
  label : E
  priority : Nat
  edited : Bool

def image {A : Type} (x y : A → Int) (d₀ d₁ : A → Nat) (a : Endpoint A) : Entry :=
  ⟨⟨if a.side then -(y a.label) else x a.label, a.priority, a.edited⟩,
    if a.side then d₁ a.label else d₀ a.label⟩

def renew {A : Type} (top D : Nat) (d₀ d₁ : A → Nat) (a : Endpoint A) : Endpoint A :=
  {a with priority := priorityKey top (D - (if a.side then d₁ a.label else d₀ a.label)) a.priority,
          edited := false}

theorem image_update {A : Type} (x y : A → Int) (d₀ d₁ : A → Nat)
    (top D : Nat) (a : Endpoint A) :
    update top D (image x y d₀ d₁ a) =
    image (lowerPrice x d₀ D) (raisePrice y d₁ D) d₀ d₁ (renew top D d₀ d₁ a) := by
  cases a with
  | mk side label priority edited =>
    cases side
    · rfl
    · simp only [update, liftBy, image, renew, ite_true, raisePrice]
      rw [neg_add, sub_eq_add_neg]

/-- The in-place tape uses exactly the two price vectors licensed by the
GX adjustment lemma. This theorem consumes distance labels and Bellman
inequalities; finding those labels is not part of the adjustment pass. -/
theorem adjust (a : List (Endpoint (E ⊕ Fin r))) (prices : Prices c g x y Δ)
    (bell : Bellman c g x y d₀ d₁)
    (term : ∀ i k, g.b₁ i = .inr k → D ≤ d₁ (.inr k))
    (ha : Tape s p (a.map (image x y d₀ d₁)))
    (hl : ∀ e ∈ a, Legal b top D (image x y d₀ d₁ e))
    (fit : p+4*a.length < 2^b) (ht : (D+1)*(top+1) ≤ 2^b) (hd : D < 2^b)
    (hp : s.reg 230 = word b p) (hn : s.reg 231 = word b a.length)
    (hm : s.reg 223 = word b top) (hc : s.reg 224 = word b D) (text : code.span < 2^b) :
    let x' := lowerPrice x d₀ D
    let y' := raisePrice y d₁ D
    Prices c g x' y' (Δ+D) ∧
      ∃ t, run (compile code) (23*a.length+4) (word b 0) s = some t ∧
        Tape t p ((a.map (renew top D d₀ d₁)).map (image x' y' d₀ d₁)) ∧
        Outside s t p (4*a.length) := by
  intro x' y'
  refine ⟨prices.adjust bell D term, ?_⟩
  have mem : ∀ z ∈ a.map (image x y d₀ d₁), Legal b top D z := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    exact hl v hv
  have h := compiled ha mem (by rwa [List.length_map]) ht hd hp (by rwa [List.length_map]) hm hc text
  simp only [List.length_map, List.map_map, Function.comp_def, image_update] at h
  simpa only [List.map_map, Function.comp_def] using h
end WMI.Adjust
