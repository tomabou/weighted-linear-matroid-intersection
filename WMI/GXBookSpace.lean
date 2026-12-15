import WMI.GXBookRows

/-!
# Frame for the four compact activation streams

The disjoint scratch ranges lie beyond all four row arenas and the
threshold packet. A partial word at the end of a segment cannot run
into the next segment. The output stream reserves its full length
independently of the actual number of activated lanes.
-/
namespace WMI.GX.Net.Physical.Book
open WMI.RAM Lane Lane.Stream

variable {E K : Type} {r b : ℕ} (g : Book E K r b)

def time := g.space.base + 4*width g.labels.length r b
/-- The workspace after the packet arena counts real endpoints only;
    there is no dependence on the physical register width here. -/
def room := 3*(g.labels.length+r)+2
def limit := g.time + planes r + 4*g.room
def Fit := g.limit < 2^b

def work (a : Bank) := g.time + planes r + number a*g.room
def count (a : Bank) := packets (g.group a).length b
def output (a : Bank) := g.work a+1+2*g.count a
def doneAt (a : Bank) := g.work a+g.room

theorem group_bound (a : Bank) : (g.group a).length ≤ g.labels.length + r := by
  rw [g.group_size,extent]
  split <;> omega

theorem max_count (a : Bank) :
    g.count a ≤ g.labels.length + r + b ∧ g.count a * b ≤ g.labels.length + r + b := by
  have hf := covers (g.group a).length _ g.space.positive
  have hl := g.group_bound a
  have hs : g.count a ≤ g.count a * b := Nat.le_mul_of_pos_right _ g.space.positive
  unfold count at *
  omega

theorem count_le (a : Bank) : g.count a ≤ (g.group a).length := by
  have hb := g.space.positive
  have aux := Nat.mul_le_mul_left (g.group a).length hb
  rw [Nat.mul_one] at aux
  apply Nat.le_of_lt_succ
  change ((g.group a).length+b-1)/b < (g.group a).length+1
  rw [Nat.div_lt_iff_lt_mul hb,Nat.succ_mul]
  omega

theorem ends (a : Bank) : g.output a+(g.group a).length < g.doneAt a := by
  have hl := g.group_bound a
  have hs := g.count_le a
  unfold doneAt output room
  omega

theorem top (a : Bank) : g.doneAt a ≤ g.limit := by
  have ha : number a+1 ≤ 4 := by rcases a with ⟨i,j⟩;cases i <;> cases j <;> decide
  have hm := Nat.mul_le_mul_right g.room ha
  rw [Nat.succ_mul] at hm
  unfold doneAt work limit
  omega

theorem front_order (a c : Bank) (h : number a < number c) : g.doneAt a ≤ g.work c := by
  have hm := Nat.mul_le_mul_right g.room h
  rw [Nat.succ_mul] at hm
  unfold doneAt work
  omega

theorem apart {a c : Bank} (ne : a ≠ c) : g.doneAt a ≤ g.work c ∨ g.doneAt c ≤ g.work a := by
  have hn : number a ≠ number c := by
    rcases a with ⟨i,j⟩
    rcases c with ⟨k,l⟩
    cases i <;> cases j <;> cases k <;> cases l <;> first | decide | contradiction
  exact (lt_or_gt_of_ne hn).imp (g.front_order _ _) (g.front_order _ _)

theorem work_lower (a : Bank) : g.time+planes r ≤ g.work a := Nat.le_add_right _ _

theorem frame_hi (a : Bank) : g.space.hi a ≤ g.time := by
  have ha : number a+1 ≤ 4 := by rcases a with ⟨i,j⟩;cases i <;> cases j <;> decide
  exact (g.space.size a).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _)

theorem distances (a : Bank) :
    g.space.dist a + g.count a*planes r ≤ g.time := by
  apply le_trans _ (g.frame_hi a)
  unfold count Space.dist Space.hi stop Space.lo endAddr span
  rw [g.group_size,Nat.succ_mul (packets (extent g.labels.length r a) b)]
  omega

theorem count_fit (a : Bank) (hf : g.Fit) : g.count a*b < 2^b := by
  by_cases le : b ≤ g.labels.length+r
  · have hs := (g.max_count a).2
    unfold Fit limit room at hf
    omega
  · have bound := g.group_bound a
    have small : g.count a < 2 := by
      rw [count,packets,Nat.div_lt_iff_lt_mul g.space.positive]
      omega
    have aux := Nat.mul_le_mul_right b (show g.count a ≤ 1 by omega)
    rw [Nat.one_mul] at aux
    exact aux.trans_lt Nat.lt_two_pow_self

theorem work_fit (a : Bank) (hf : g.Fit) : g.doneAt a < 2^b := (g.top a).trans_lt hf

variable {g} [DecidableEq E] {d : V E r → ℕ} {s t : State b}

theorem distance_frame (img : Mate.Image g.directory s d)
    (same : ∀ x : Word b, x.val < g.time → t.mem x = s.mem x) :
    Mate.Image g.directory t d := by
  intro v
  have hv := img v
  have fit := g.directory.fits v
  have hi : g.directory.addr v + planes r ≤ g.time :=
    (g.space.inside _ (g.valid v)).2.trans (g.frame_hi _)
  refine ⟨hv.1,?_⟩
  intro j hj
  rw [same _ (by rw [word_exact (by omega)];omega)]
  exact hv.2 j hj

end WMI.GX.Net.Physical.Book

