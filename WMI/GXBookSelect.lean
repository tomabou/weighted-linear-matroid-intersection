import WMI.GXBookSpace

/-!
# Reading a physical segment at the correct threshold

Open bits are interpreted only for allocated slots. For a position in
this segment, removal from the open set according to the local front
is exactly removal according to the full wave. No conversion between
logical vertex numbers and slot numbers is performed by the scan.
-/
namespace WMI.GX.Net.Physical.Book
open WMI.RAM WMI.GX.Bits WMI.GX.Dist WMI.Search.Lanes Lane Lane.Stream

variable {E K : Type} {r b : ℕ} (g : Book E K r b) (u : Bank)

def memory (x : Word b) := g.work u ≤ x.val ∧ x.val < g.doneAt u

def Live (s : State b) (closed : Finset (V E r)) :=
  ∀ j < g.count u, ∀ i : Fin b, bit (s.mem (word b (g.work u+2*j))) i = true ↔
    ∃ v, Front.slot (g.group u) j i = some v ∧ v ∉ closed

def Broadcast (s : State b) (delta : ℕ) :=
  ∀ i : Fin b, Bits.Lane s g.time (planes r) i delta

variable [DecidableEq E]

def close (m : Wave.Mark (V E r)) :=
  m.closed ∪ (Wave.front (order g.left g.right g.labels) m).toFinset

def listed (m : Wave.Mark (V E r)) := Wave.front (g.group u) m
def cost (m : Wave.Mark (V E r)) :=
  Front.Emit.ticks b (planes r) (g.count u) (g.listed u m).length

def Posts (s : State b) (m : Wave.Mark (V E r)) :=
  g.Live u s (g.close m) ∧ Written s (g.output u) (Front.Emit.keys (g.group u) m)

variable {g u} {s t : State b} {m : Wave.Mark (V E r)}

omit [DecidableEq E] in
theorem in_group {j : ℕ} {i : Fin b} {v : V E r}
    (h : Front.slot (g.group u) j i = some v) : v ∈ order g.left g.right g.labels := by
  have hv := Front.slot_mem h
  rw [g.grouped]
  rcases u with ⟨a,c⟩
  cases a <;> cases c <;> simp only [List.mem_append] <;> tauto

theorem retire (h : Front.Output t (g.group u) m (g.work u) (g.count u)) :
    g.Live u t (g.close m) := by
  intro j hj i
  rw [h.pending j hj i]
  apply exists_congr
  intro v
  apply and_congr_right
  intro hv
  have h₀ := Front.slot_mem hv
  have h₁ := in_group hv
  simp [close,Wave.front,h₀,h₁]

theorem input (u : Bank) (img : Mate.Image g.directory s m.label)
    (clock : g.Broadcast s m.time) (live : g.Live u s m.closed) :
    Front.Input s (g.group u) m (g.space.dist u) g.time (g.work u) (planes r) (g.count u) := by
  refine ⟨live,?_,clock⟩
  intro j _ i v hv
  unfold Front.slot at hv
  have hj : j*b+i.val < (g.group u).length := by
    by_contra! h
    rw [List.getElem?_eq_none h] at hv
    contradiction
  rw [List.getElem?_eq_getElem hj,Option.some.injEq] at hv
  subst v
  have ha := represented img u _ hj
  have hd : (j*b+i.val)/b = j := by
    rw [Nat.mul_comm j b,Nat.mul_add_div g.space.positive,Nat.div_eq_of_lt i.isLt,Nat.add_zero]
  have hl : lane g.space.positive (j*b+i.val) = i := by
    apply Fin.ext
    simp [lane,Nat.mod_eq_of_lt i.isLt]
  rw [At,g.space.head,Space.addr,hd,hl] at ha
  exact ha

theorem selected (hf : g.Fit) (u : Bank) (img : Mate.Image g.directory s m.label)
    (clock : g.Broadcast s m.time) (live : g.Live u s m.closed)
    (ports : Front.Emit.Ports s (g.space.dist u) g.time (g.work u) (planes r) (g.count u)
      (g.output u)) :
    ∃ t, Exec Front.Emit.listCode s (g.cost u m) t ∧ g.Posts u t m ∧
      (t.reg 107 ≠ word b 0 ↔ g.listed u m ≠ []) ∧
      (t.reg 2).val = g.output u+(g.listed u m).length ∧
      (∀ j : Reg, 17 < j.val → j.val < 100 ∨ 121 < j.val → t.reg j = s.reg j) ∧
      ∀ x : Word b, ¬g.memory u x → t.mem x = s.mem x := by
  have len : (Wave.front (g.group u) m).length ≤ (g.group u).length := List.length_filter_le _ _
  have hi := g.ends u
  have lo : g.work u ≤ g.output u := by unfold output;omega
  have sp := g.work_fit u hf
  obtain ⟨t,e,info⟩ := Front.Emit.list_exact ports (input u img clock live) (by omega)
  refine ⟨t,e,⟨retire info.front,info.emitted⟩,info.flag,info.cursor,info.regs,?_⟩
  intro x hx
  unfold memory at hx
  have gap := ports.gap
  unfold count at gap
  exact info.frame _ (by omega) (by omega)

end WMI.GX.Net.Physical.Book
