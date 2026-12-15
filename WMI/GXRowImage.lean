import WMI.GXLaunch

/-!
# Complete array-to-array row statements

Take the packed lane for each original label directly by quotient and
remainder. The conclusion holds for all coordinates of the destination
array in one and the same execution, not for a designated test lane.
-/
namespace WMI.GX.Net.Lane.Stream
open WMI.GX.Dist WMI.GX.Bits WMI.RAM

variable {E K : Type} [Field K] {r b base n w Δ : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {s : c.At} {x y : Labels E r} {labels : List E}
variable [DecidableEq E] [DecidableEq K]

def lane (hb : 0 < b) (j : ℕ) : Fin b := ⟨j%b,Nat.mod_lt _ hb⟩

theorem packet (hb : 0 < b) {j : ℕ} (hj : j < n) : j/b < packets n b := by
  rw [Nat.div_lt_iff_lt_mul hb]
  exact hj.trans_le (covers _ _ hb).1

def mask (L : Plan b w) (st : State b) (hb : 0 < b) (j : ℕ) :=
  bit (st.mem (word b (L.mask+j/b))) (lane hb j)

def At (L : Plan b w) (st : State b) (hb : 0 < b) (j : ℕ) (p : Reg) (x : ℕ) :=
  Bits.Lane st (L.atP (j/b) p) w (lane hb j) x

def LeftImage (L : Plan b (planes r)) (st : State b) (hb : 0 < b)
    (s : c.At) (x : Labels E r) (labels : List E) (d : V E r → ℕ) (i : Fin r) :=
  ∀ (j : ℕ) (hj : j < labels.length),
    let e := labels[j]
    let z := x ∘ s.b₀
    At L st hb j 100 (serial z (z i)) ∧
    At L st hb j 101 (d (false,s.b₀ i)) ∧
    At L st hb j 102 (serial z (x (.inl e))) ∧
    At L st hb j 103 (d (false,.inl e)) ∧
    (mask L st hb j ↔ ¬matched s e ∧ s.A₀ i (.inl e) ≠ 0)

def RightImage (L : Plan b (planes r)) (st : State b) (hb : 0 < b)
    (s : c.At) (y : Labels E r) (d : V E r → ℕ) (e : E) :=
  ∀ i : Fin r,
    let z := y ∘ s.b₁
    At L st hb i.val 100 (serial z (z i)) ∧
    At L st hb i.val 101 (d (true,.inl e)) ∧
    At L st hb i.val 102 (serial z (y (.inl e))) ∧
    At L st hb i.val 103 (d (true,s.b₁ i)) ∧
    (mask L st hb i.val ↔ ¬matched s e ∧ s.A₁ i (.inl e) ≠ 0)

variable {st : State b} {d : V E r → ℕ} {i : Fin r} {e : E}

theorem left_array (hp : Prices c s x y Δ) (hl : ∀ e, e ∈ labels)
    (cap : ∀ v, d v ≤ 5*r+1) (hb : 0 < b)
    (fit : endAddr base (packets labels.length b) (planes r) < 2^b)
    (h₀ : (st.reg 100).val = base) (h₁ : (st.reg 106).val = planes r)
    (h₂ : (st.reg 109).val = packets labels.length b)
    (image : LeftImage (layout false fit) st hb s x labels d i) :
    let L := layout false fit
    let d' := sweep (rows s x y labels (false,s.b₀ i)) d
    ∃ t, Exec (rowProgram false) st (work r (packets labels.length b)) t ∧
      Preserved st t ∧ Swept L 0 st t ∧
      ∀ (j : ℕ) (hj : j < labels.length),
        At L t hb j 103 (d' (false,.inl labels[j])) := by
  intro L d'
  obtain ⟨t,run,reg,mem,done⟩ := row_exec false fit h₀ h₁ h₂
  refine ⟨t,run,reg,mem,?_⟩
  intro j hj
  obtain ⟨la,lt,lf,lo,hm⟩ := image j hj
  have hx := done _ (packet hb hj) (lane hb j) (x ∘ s.b₀) i (x (.inl labels[j])) _ _
    la lt lf lo (fun h => hp.left i labels[j] (hm.mp h).2) (cap _) (cap _)
  change At L t hb j 103 (if mask L st hb j then
    min (d (false,s.b₀ i)+(x (s.b₀ i)-x (.inl labels[j])).toNat)
      (d (false,.inl labels[j])) else d (false,.inl labels[j])) at hx
  unfold d'
  rw [row_left hl]
  simpa only [L,hm] using hx

theorem right_array (hp : Prices c s x y Δ) (hl : ∀ e, e ∈ labels)
    (cap : ∀ v, d v ≤ 5*r+1) (hb : 0 < b)
    (fit : endAddr base (packets r b) (planes r) < 2^b)
    (h₀ : (st.reg 100).val = base) (h₁ : (st.reg 106).val = planes r)
    (h₂ : (st.reg 109).val = packets r b)
    (image : RightImage (layout true fit) st hb s y d e) :
    let L := layout true fit
    let d' := sweep (rows s x y labels (true,.inl e)) d
    ∃ t, Exec (rowProgram true) st (work r (packets r b)) t ∧
      Preserved st t ∧ Swept L 0 st t ∧
      ∀ i : Fin r, At L t hb i.val 103 (d' (true,s.b₁ i)) := by
  intro L d'
  obtain ⟨t,run,reg,mem,done⟩ := row_exec true fit h₀ h₁ h₂
  refine ⟨t,run,reg,mem,?_⟩
  intro i
  obtain ⟨la,lt,lf,lo,hm⟩ := image i
  have hx := done _ (packet hb i.isLt) (lane hb i.val) (y ∘ s.b₁) i (y (.inl e)) _ _
    la lt lf lo (fun h => hp.right i e (hm.mp h).2) (cap _) (cap _)
  change At L t hb i.val 103 (if mask L st hb i.val then
    min (d (true,.inl e)+(y (s.b₁ i)-y (.inl e)).toNat)
      (d (true,s.b₁ i)) else d (true,s.b₁ i)) at hx
  unfold d'
  rw [row_right hl]
  simpa only [L,hm] using hx

end WMI.GX.Net.Lane.Stream
