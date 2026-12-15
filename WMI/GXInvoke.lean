import WMI.GXPlanes

/-!
# Bounded plane-address ABI and arithmetic calls

Registers 100..105 hold the six buffer addresses, 106 holds the
number of planes, and 107 a support/availability mask. All calls
preserve this ABI. The select gate uses the borrow from the previous
subtraction restricted to supported positions.
-/
namespace WMI.GX.Bits
open WMI.RAM

variable {b w : Nat} {s t : State b} {p q u : Reg} {P : Reg → Nat}

def Port (p : Reg) := 100 ≤ p.val ∧ p.val ≤ 105
instance (p : Reg) : Decidable (Port p) := by unfold Port;infer_instance

structure ABI (s : State b) (P : Reg → Nat) (w : Nat) : Prop where
  ptr : ∀ p, Port p → (s.reg p).val = P p
  count : (s.reg 106).val = w
  fits : ∀ p, Port p → P p + w < 2^b
  sep : ∀ p q, Port p → Port q → p ≠ q → P p + w ≤ P q ∨ P q + w ≤ P p

theorem ABI.safe (h : ABI s P w) (hp : Port p) (hq : Port q) :
    P p = P q ∨ P p + w ≤ P q ∨ P q + w ≤ P p := by
  by_cases he : p=q
  · exact .inl (congrArg P he)
  · exact .inr (h.sep p q hp hq he)

theorem preserve (h : ABI s P w) (hu : Port u) (hp : Port p) (hne : p ≠ u)
    (fr : Frame s t (P u) w) {i : Fin b} {x : Nat}
    (l : Lane s (P p) w i x) : Lane t (P p) w i x := by
  refine ⟨l.1,?_⟩
  intro j hj
  rw [fr.mem]
  · exact l.2 _ hj
  · have := h.fits _ hp
    have := h.sep _ _ hp hu hne
    rw [word_exact (by omega)]
    omega

def arrange (g : Gate) (p q u : Reg) : List Op :=
  [.mov 110 p,.mov 111 q,.mov 112 u,.mov 113 106,
   if g = .select then .alu .band 114 114 107 else .lit 114 0]

def call (g : Gate) (p q u : Reg) : Cmd := .seq (block (arrange g p q u)) (code g)

def input (g : Gate) (s : State b) (i : Fin b) :=
  if g = .select then bit (s.reg 114) i && bit (s.reg 107) i else false

theorem setup (h : ABI s P w) (g : Gate) (hp : Port p) (hq : Port q) (hu : Port u) :
    let a := execute (arrange g p q u) s
    Ready a (P p) (P q) (P u) w ∧ a.mem = s.mem ∧
    (∀ i, bit (a.reg 114) i = input g s i) ∧
    (∀ j : Reg, j.val < 110 ∨ 121 < j.val → a.reg j = s.reg j) := by
  have hq₀ : q ≠ 110 := by intro he;subst q;revert hq;decide
  have hu₀ : u ≠ 110 := by intro he;subst u;revert hu;decide
  have hu₁ : u ≠ 111 := by intro he;subst u;revert hu;decide
  have pr : Ready (execute (arrange g p q u) s) (P p) (P q) (P u) w := by
    refine ⟨?_,?_,?_,?_,h.fits _ hp,h.fits _ hq,h.fits _ hu,h.safe hp hu,h.safe hq hu⟩
    · cases g <;> exact h.ptr _ hp
    · have hs : ((s.put 110 (s.reg p)).reg q).val = P q := by rw [State.put_ne _ _ hq₀,h.ptr _ hq]
      cases g <;> exact hs
    · have hs : (((s.put 110 (s.reg p)).put 111 ((s.put 110 (s.reg p)).reg q)).reg u).val = P u :=
        by rw [State.put_ne _ _ hu₁,State.put_ne _ _ hu₀,h.ptr _ hu]
      cases g <;> exact hs
    · cases g <;> exact h.count
  refine ⟨pr,?_,?_,?_⟩
  · cases g <;> rfl
  · intro i
    cases g
    · change bit (word b 0) i = false
      simp [bit]
    · change bit (word b 0) i = false
      simp [bit]
    · change bit (Bin.eval .band (s.reg 114) (s.reg 107)) i = _
      simp [input,bit,Bin.eval,Nat.testBit_mod_two_pow,Nat.testBit_and,i.isLt]
  · intro j hj
    have he : (arrange g p q u).all privateOp = true := by cases g <;> rfl
    generalize arrange g p q u = xs at he ⊢
    clear pr
    have aux (xs : List Op) (a : State b) (safe : xs.all privateOp = true) :
          (execute xs a).reg j = a.reg j := by
        induction xs generalizing a with
        | nil => rfl
        | cons z zs rec =>
          rw [List.all_cons,Bool.and_eq_true] at safe
          rw [execute_cons,rec _ safe.2]
          have hh := safe.1
          cases z with
          | store => rfl
          | lit d | mov d | alu _ d | load d =>
            have hd : 110 ≤ d.val ∧ d.val ≤ 121 := of_decide_eq_true hh
            exact State.put_ne a _ (by rintro rfl;omega)
    exact aux _ _ he

def Acts (g : Gate) (s t : State b) (P : Reg → Nat) (p q u : Reg) (w : Nat) :=
  ∀ (i : Fin b) x y, Lane s (P p) w i x → Lane s (P q) w i y →
    ∃ z, Lane t (P u) w i z ∧ Spec g w x y (input g s i) z (bit (t.reg 114) i)

theorem invoke (h : ABI s P w) (g : Gate) (hp : Port p) (hq : Port q) (hu : Port u) :
    ∃ t, Exec (call g p q u) s (5+clocks g w) t ∧ ABI t P w ∧
      Frame s t (P u) w ∧ Acts g s t P p q u w := by
  obtain ⟨pr,mem,mask,stable⟩ := setup h g hp hq hu
  obtain ⟨t,exec,fr,eff⟩ := run g pr
  have st (j : Reg) (hj : j.val < 110 ∨ 121 < j.val) := (fr.reg _ hj).trans (stable j hj)
  refine ⟨t,.seq (block_exec _ _) exec,⟨?_,?_,h.fits,h.sep⟩,
    ⟨st,fun a ha => (fr.mem _ ha).trans (congrFun mem a)⟩,?_⟩
  · intro j hj
    rw [st j (by unfold Port at hj;omega),h.ptr _ hj]
  · rw [st 106 (by decide),h.count]
  · intro i x y l r
    obtain ⟨z,lz,hz⟩ := eff i x y (by unfold Lane;rw [mem];exact l) (by unfold Lane;rw [mem];exact r)
    rw [mask] at hz
    exact ⟨z,lz,hz⟩

end WMI.GX.Bits
