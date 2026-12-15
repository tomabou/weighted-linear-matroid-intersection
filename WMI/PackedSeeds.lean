import WMI.PackedArbitrary
import WMI.PackedImage

/-!
# Contiguous seed layout for fast multiplication

The left and right input cells are row major with no gaps. The literal bank
comes first. An arbitrary number of wires may be reserved before these
banks for caller data. The last p*w wires hold the answers in row-major
order. The tape remains shape-dependent; generating it is not free.
-/
namespace WMI.Packed.RowMajor

open WMI.RAM WMI.Packed.MatrixTape WMI.Packed.Tape WMI.Packed.Build

variable {F : Type} {q p k w a b t : ℕ}

abbrev Bank (F : Type) (p k w : ℕ) := F ⊕ Port p k w
abbrev span (q p k w : ℕ) := q + (p*k + k*w)
abbrev wires (a q p k w t : ℕ) := (a + span q p k w) + t

def order (e : F ≃ Fin q) (p k w : ℕ) : Bank F p k w ≃ Fin (span q p k w) :=
  (Equiv.sumCongr e ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans
    finSumFinEquiv)).trans finSumFinEquiv

def addr (e : F ≃ Fin q) (a t : ℕ) (x : Bank F p k w) : Fin (wires a q p k w t) :=
  Fin.castAdd t (Fin.natAdd a (order e p k w x))

def seed (e : F ≃ Fin q) (a t : ℕ) :
    Fin (wires a q p k w t) → Input F p k w :=
  Fin.addCases (Fin.addCases (fun _ => .blank)
    (fun i => write ((order e p k w).symm i))) (fun _ => .blank)

@[simp] theorem seed_addr (e : F ≃ Fin q) (a t : ℕ) (x : Bank F p k w) :
    seed e a t (addr e a t x) = write x := by
  simp [seed, addr]

theorem addr_value (e : F ≃ Fin q) (a t : ℕ) (x : Bank F p k w) :
    (addr e a t x).val = a + (order e p k w x).val := rfl

theorem addr_left (e : F ≃ Fin q) (a t w : ℕ) (i : Fin p) (h : Fin k) :
    (addr e a t (Sum.inr (.inl (i,h)) : Bank F p k w)).val =
      a + q + i.val * k + h.val := by
  change a + (q + (h.val + k * i.val)) = _
  rw [Nat.mul_comm k i.val]
  omega

theorem addr_right (e : F ≃ Fin q) (a t p : ℕ) (h : Fin k) (j : Fin w) :
    (addr e a t (Sum.inr (.inr (h,j)) : Bank F p k w)).val =
      a + q + p*k + h.val * w + j.val := by
  change a + (q + (p*k + (j.val + w * h.val))) = _
  rw [Nat.mul_comm w h.val]
  omega

theorem addr_literal (e : F ≃ Fin q) (a t p k w : ℕ) (x : F) :
    (addr e a t (Sum.inl x : Bank F p k w)).val = a + (e x).val := rfl

theorem seed_covered (e : F ≃ Fin q) (a t : ℕ) (i : Fin (wires a q p k w t)) :
    seed (p := p) (k := k) (w := w) e a t i = .blank ∨
      ∃ x : Bank F p k w, i = addr e a t x := by
  induction i using Fin.addCases with
  | right i => left; simp [seed]
  | left i =>
    induction i using Fin.addCases with
    | left i => left; simp [seed]
    | right i =>
      right
      exact ⟨(order e p k w).symm i, by simp [addr]⟩

theorem represents (e : F ≃ Fin q) {C : Circuit F p k w (wires a q p k w t)}
    (h : C.seed = seed e a t)
    (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin w) F)
    (s : State b) (l : Fin b)
    (hc : ∀ x : F, Enc (Image.codec e) s (word b ((a + (e x).val)*q)) l x)
    (ha : ∀ i u, Enc (Image.codec e) s (word b ((a+q+i.val*k+u.val)*q)) l (A i u))
    (hb : ∀ u j, Enc (Image.codec e) s (word b ((a+q+p*k+u.val*w+j.val)*q)) l (B u j)) :
    Represents (Image.codec e) s l (C.init A B) := by
  intro i x hx
  rw [Circuit.init, h] at hx
  rcases seed_covered e a t i with h₀ | ⟨y, rfl⟩
  · simp [h₀, Input.read] at hx
  · rw [seed_addr] at hx
    rw [base, Image.codec_len]
    rcases y with y | (⟨i,u⟩ | ⟨u,j⟩)
    · rw [addr_literal]
      cases (Option.some.inj hx)
      exact hc _
    · rw [addr_left]
      cases (Option.some.inj hx)
      exact ha i u
    · rw [addr_right]
      cases (Option.some.inj hx)
      exact hb u j

variable [Semiring F]

theorem budget {f : (Port p k w → F) → Cell p w → F}
    (h : Budget f t) (e : F ≃ Fin q) (a : ℕ)
    (hfun : ∀ (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin w) F)
      (i : Fin p) (j : Fin w), f (feed A B) (i,j) = (A * B) i j) :
    ∃ C : Circuit F p k w (wires a q p k w t),
      C.seed = seed e a t ∧ C.Correct ∧ C.gates.length ≤ t := by
  let d := fun z : F => addr (p := p) (k := k) (w := w) e a t (.inl z)
  let x := fun j : Port p k w => addr e a t (.inr j)
  have hd : Low d (a + span q p k w) := fun z =>
    Nat.add_lt_add_left ((order e p k w) (.inl z)).isLt a
  have hx : Low x (a + span q p k w) := fun j =>
    Nat.add_lt_add_left ((order e p k w) (.inr j)).isLt a
  obtain ⟨gs,y,hg,_,hv⟩ := h d x hd hx le_rfl
  let C : Circuit F p k w (wires a q p k w t) := ⟨seed e a t,gs,fun i j => y (i,j)⟩
  refine ⟨C,rfl,?_,hg⟩
  intro A B i j
  have hl : Reads (C.init A B) d id := by
    intro z
    simp [Circuit.init, C, d, write, Input.read]
  have hr : Reads (C.init A B) x (feed A B) := by
    rintro (⟨i,u⟩|⟨u,j⟩) <;> simp [Circuit.init, C, x, write, Input.read, feed]
  rw [← hfun]
  exact (hv _ _ hl hr).2 (i,j)

/-- The last p*w wires are the answer, in ordinary row-major order. -/
def Placed {m : ℕ} (C : Circuit F p k w m) : Prop :=
  p*w ≤ m ∧ ∀ (i : Fin p) (j : Fin w), (C.output i j).val = m-p*w + i.val*w+j.val

private def finalWire {m : ℕ} (h : p*w ≤ m) (x : Cell p w) : Fin m :=
  ⟨m-p*w + (finProdFinEquiv x).val, by have := (finProdFinEquiv x).isLt; omega⟩

private theorem finalWire_inj {m : ℕ} (h : p*w ≤ m) : Function.Injective (finalWire h) := by
  intro i j he
  apply finProdFinEquiv.injective
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val he)

private def copy {m : ℕ} (h : p*w ≤ m) (y : Cell p w → Fin m) (d : Fin m)
    (hy : Low y (m-p*w)) (hd : d.val < m-p*w) (z : Cell p w) : Gate m :=
  ⟨false, y z, d, finalWire h z,
    Fin.ne_of_val_ne (by unfold finalWire; simp only; have := hy z; omega),
    Fin.ne_of_val_ne (by unfold finalWire; simp only; omega)⟩

private theorem copy_correct {m : ℕ} (h : p*w ≤ m) (y : Cell p w → Fin m) (d : Fin m)
    (hy : Low y (m-p*w)) (hd : d.val < m-p*w) (zs : List (Cell p w))
    (v : Values F m) (f : Cell p w → F) (hv : Reads v y f) (hv₀ : v d = some 0)
    (i : Cell p w) :
    exec (zs.map (copy h y d hy hd)) v (finalWire h i) =
      if i ∈ zs then some (f i) else v (finalWire h i) := by
  induction zs generalizing v with
  | nil => simp [exec,eval]
  | cons z zs ih =>
    let g := copy h y d hy hd z
    let u := g.step (· + ·) (· * ·) v
    have hlo : Holds v u (m-p*w) := by
      intro j hj
      have hn : j ≠ finalWire h z := Fin.ne_of_val_ne (by unfold finalWire; simp only; omega)
      simp [u,g,Gate.step,copy,hn]
    have hr : exec ((z :: zs).map (copy h y d hy hd)) v =
        exec (zs.map (copy h y d hy hd)) u := rfl
    rw [hr, ih u (hlo.reads hy hv) ((hlo _ hd).trans hv₀)]
    simp only [List.mem_cons]
    by_cases h₀ : i ∈ zs
    · simp [h₀]
    by_cases hz : i = z
    · subst z
      simp [u,h₀,g,Gate.step,copy,Gate.op,hv i,hv₀]
    have hn : finalWire h i ≠ finalWire h z := (finalWire_inj h).ne hz
    simp [h₀,hz,u,g,Gate.step,copy,hn]

theorem placed_budget {f : (Port p k w → F) → Cell p w → F} {bound : ℕ}
    (h : Budget f t) (e : F ≃ Fin q) (a : ℕ) (hbound : t + p*w ≤ bound)
    (hfun : ∀ (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin w) F)
      (i : Fin p) (j : Fin w), f (feed A B) (i,j) = (A * B) i j) :
    ∃ C : Circuit F p k w (wires a q p k w bound),
      C.seed = seed e a bound ∧ Placed C ∧ C.Correct ∧ C.gates.length ≤ bound := by
  let n := a + span q p k w
  let m := wires a q p k w bound
  have hm : m = n + bound := rfl
  have hfit : p*w ≤ m := by omega
  let d := fun z : F => addr (p := p) (k := k) (w := w) e a bound (.inl z)
  let x := fun j : Port p k w => addr e a bound (.inr j)
  have hd : Low d n := fun z =>
    Nat.add_lt_add_left ((order e p k w) (.inl z)).isLt a
  have hx : Low x n := fun j =>
    Nat.add_lt_add_left ((order e p k w) (.inr j)).isLt a
  obtain ⟨gs,y,hg,hy,hv⟩ := h d x hd hx (by change n+t ≤ m; omega)
  have hd₀ : (d 0).val < m-p*w := (hd 0).trans_le (by omega)
  have hy' : Low y (m-p*w) := hy.weaken (by omega)
  let ys := Elementary.cells p w
  let out := ys.map (copy hfit y (d 0) hy' hd₀)
  let C : Circuit F p k w m :=
    ⟨seed e a bound,gs ++ out,fun i j => finalWire hfit (i,j)⟩
  refine ⟨C,rfl,⟨hfit,?_⟩,?_,?_⟩
  · intro i j
    change m-p*w+(j.val+w*i.val) = m-p*w+i.val*w+j.val
    rw [Nat.mul_comm w i.val]; omega
  · intro A B i j
    have hl : Reads (C.init A B) d id := by
      intro z
      simp [Circuit.init, C, d, write, Input.read]
    have hr : Reads (C.init A B) x (feed A B) := by
      rintro (⟨i,u⟩|⟨u,j⟩) <;> simp [Circuit.init, C, x, write, Input.read, feed]
    obtain ⟨hframe,hvals⟩ := hv _ _ hl hr
    have hmem : (i,j) ∈ ys :=
      List.mem_map.mpr ⟨finProdFinEquiv (i,j),List.mem_finRange _,Equiv.symm_apply_apply _ _⟩
    have hcopy := copy_correct hfit y (d 0) hy' hd₀ ys _ _ hvals
      ((hframe _ (hd 0)).trans (hl 0)) (i,j)
    rw [ite_eq_left hmem,hfun] at hcopy
    change eval (· + ·) (· * ·) (gs ++ out) (C.init A B) (finalWire hfit (i,j)) = _
    rw [eval,List.foldl_append]
    exact hcopy
  · change (gs ++ out).length ≤ bound
    have hl : out.length = p*w := by simp [out,ys,Elementary.cells]
    rw [List.length_append,hl]
    omega

variable {p' k' w' : ℕ}

def pad (p k w : ℕ) : Port p' k' w' → Bank F p k w
  | .inl (i,u) => if h : i.val < p ∧ u.val < k then
      .inr (.inl (⟨i.val,h.1⟩,⟨u.val,h.2⟩)) else .inl 0
  | .inr (u,j) => if h : u.val < k ∧ j.val < w then
      .inr (.inr (⟨u.val,h.1⟩,⟨j.val,h.2⟩)) else .inl 0

def expand (p' k' w' : ℕ) (v : Port p k w → F) (x : Port p' k' w') : F :=
  Sum.elim id v (pad p k w x)

theorem expand_feed (p' k' w' : ℕ)
    (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin w) F) :
    expand p' k' w' (feed A B) = feed (zeroExtend p' k' A) (zeroExtend k' w' B) := by
  funext z
  rcases z with ⟨i,u⟩ | ⟨u,j⟩
  · by_cases h : i.val < p ∧ u.val < k <;> simp [expand, pad, h, feed, zeroExtend]
  · by_cases h : u.val < k ∧ j.val < w <;> simp [expand, pad, h, feed, zeroExtend]

theorem resize {f : (Port p' k' w' → F) → Cell p' w' → F}
    (h : Budget f t) (hp : p ≤ p') (k : ℕ) (hw : w ≤ w') :
    Budget (fun v : Port p k w → F => fun y : Cell p w =>
      f (expand p' k' w' v) (Fin.castLE hp y.1, Fin.castLE hw y.2)) t := by
  intro m n d x hd hx space
  let idx := fun z : Port p' k' w' => Sum.elim d x (pad p k w z)
  have hi : Low idx n := by
    intro z
    unfold idx
    cases pad (F := F) p k w z with
    | inl y => exact hd y
    | inr y => exact hx y
  obtain ⟨gs,y,hg,hy,hv⟩ := h d idx hd hi space
  refine ⟨gs, fun z => y (Fin.castLE hp z.1, Fin.castLE hw z.2), hg, fun _ => hy _, ?_⟩
  intro s v hs hu
  have hread : Reads s idx (expand p' k' w' v) := by
    intro z
    unfold idx expand
    cases pad (F := F) p k w z with
    | inl y => exact hs y
    | inr y => exact hu y
  obtain ⟨hf,hout⟩ := hv _ _ hs hread
  exact ⟨hf, fun _ => hout _⟩

open WMI.TensorSeeds

variable {G : Type} [Field G] {i j r n : ℕ}

theorem from_recipe (e : G ≃ Fin q) (R : Tensor.Recipe G i j k r)
    (a : ℕ) (hp : p' ≤ i^n) (hk : k' ≤ k^n) (hw : w' ≤ j^n) :
    ∃ C : Circuit G p' k' w' (wires a q p' k' w' (work i j k r n)),
      C.seed = seed e a (work i j k r n) ∧ C.Correct ∧ C.gates.length ≤ work i j k r n ∧
      Kernel.OnRAM C (work i j k r n) := by
  have hb := resize (Fast.budget R n) hp k' hw
  have hv : ∀ (A : Matrix (Fin p') (Fin k') G) (B : Matrix (Fin k') (Fin w') G)
      (u : Fin p') (v : Fin w'),
      Fast.spec R n (expand (i^n) (k^n) (j^n) (feed A B)) (Fin.castLE hp u, Fin.castLE hw v)
        = (A * B) u v := by
    intro A B u v
    rw [expand_feed, Fast.spec, R.correct]
    exact zeroExtend_product A B hp hk hw u v
  obtain ⟨C,hc,hg,ht⟩ := budget hb e a hv
  exact ⟨C,hc,hg,ht,Kernel.onRAM hg ht⟩

theorem placed_recipe (e : G ≃ Fin q) (R : Tensor.Recipe G i j k r) {bound : ℕ}
    (a : ℕ) (hp : p' ≤ i^n) (hk : k' ≤ k^n) (hw : w' ≤ j^n)
    (hbound : work i j k r n + p'*w' ≤ bound) :
    ∃ C : Circuit G p' k' w' (wires a q p' k' w' bound),
      C.seed = seed e a bound ∧ Placed C ∧ C.Correct ∧ C.gates.length ≤ bound ∧
      Kernel.OnRAM C bound := by
  have hb := resize (Fast.budget R n) hp k' hw
  have hv : ∀ (A : Matrix (Fin p') (Fin k') G) (B : Matrix (Fin k') (Fin w') G)
      (u : Fin p') (v : Fin w'),
      Fast.spec R n (expand (i^n) (k^n) (j^n) (feed A B)) (Fin.castLE hp u, Fin.castLE hw v)
        = (A * B) u v := by
    intro A B u v
    rw [expand_feed, Fast.spec, R.correct]
    exact zeroExtend_product A B hp hk hw u v
  obtain ⟨C,hc,ho,hg,ht⟩ := placed_budget hb e a hbound hv
  exact ⟨C,hc,ho,hg,ht,Kernel.onRAM hg ht⟩

private theorem extra {u t e : ℕ} {s D : ℝ} (hu : 0 < u)
    (ht : (t:ℝ) ≤ D*(u:ℝ)^s) (he : (e:ℝ) ≤ s) :
    ((t+u^e:ℕ):ℝ) ≤ (D+1)*(u:ℝ)^s := by
  rw [Nat.cast_add,Nat.cast_pow,add_mul,one_mul]
  apply add_le_add ht
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hu) he

def Tapes (e : G ≃ Fin q) (shape : ℕ → ℕ → ℕ → ℕ → Prop) (s : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ u : ℕ, 0 < u → ∃ t : ℕ, (t:ℝ) ≤ D*(u:ℝ)^s ∧
    ∀ p k w : ℕ, shape u p k w → ∀ a : ℕ,
    ∃ C : Circuit G p k w (wires a q p k w t),
      C.seed = seed e a t ∧ Placed C ∧ C.Correct ∧ C.gates.length ≤ t ∧ Kernel.OnRAM C t

/-- Both accelerated families admit consecutive input banks and row-major
output at the end of workspace, including partial rectangles. Padding
references are redirected to zero. Output placement costs p*w gates. -/
theorem rectangular (e : G ≃ Fin q) {η : ℝ} (hη : 0 < η) :
    Tapes e (fun u p k w => p ≤ u ∧ k ≤ Nat.sqrt (u-1)+1 ∧ w ≤ u) (2+η/2) ∧
    ∃ C : ℕ, 0 < C ∧ 1 / (4 * (C:ℝ)) < η / 4 ∧
    Tapes e (fun u p k w => p ≤ u ∧ k ≤ u ∧ w ≤ u^C) (1+(C:ℝ)+η/2) := by
  obtain ⟨C,hc,hc',H⟩ := TensorSeeds.accelerated G hη
  obtain ⟨⟨m,r,_,_,⟨R,_⟩,D,hD,hq⟩,⟨v,s,_,_,⟨S,_⟩,E,hE,hr⟩⟩ := H 1
  refine ⟨⟨D+1,by positivity,fun u hu => ?_⟩, C,hc,hc',E+1,by positivity,fun u hu => ?_⟩
  · obtain ⟨n,hn,_,ht⟩ := hq u hu
    refine ⟨_,extra (e := 2) hu ht (by push_cast; linarith),fun p k w h a =>
      placed_recipe e R a (h.1.trans hn) (h.2.1.trans ?_) (h.2.2.trans hn) ?_⟩
    · apply Nat.sqrt_lt'.mpr
      rw [← pow_mul, Nat.mul_comm n, pow_mul]
      omega
    · rw [pow_two u]
      exact Nat.add_le_add_left (Nat.mul_le_mul h.1 h.2.2) _
  · obtain ⟨n,hn,_,ht⟩ := hr u hu
    refine ⟨_,extra (e := C+1) hu ht (by push_cast; linarith),fun p k w h a =>
      placed_recipe e S a (h.1.trans hn) (h.2.1.trans hn) (h.2.2.trans ?_) ?_⟩
    · rw [← pow_mul, Nat.mul_comm C, pow_mul]
      exact Nat.pow_le_pow_left hn C
    · rw [pow_succ' u C]
      exact Nat.add_le_add_left (Nat.mul_le_mul h.1 h.2.2) _

end WMI.Packed.RowMajor
