import WMI.GXPhysicalRow
import WMI.GXMateSweep

/-!
# Uniform four-segment distance allocation

Segment keys are (side,free). Only left-free and right-basic need
the whole row arena, but allocating one arena for every segment
keeps the address formula uniform. The extent is the larger of the
two possible lengths; no conditional address map is required.
-/
namespace WMI.GX.Net.Physical
open WMI.RAM Lane Lane.Stream

abbrev Bank := Bool × Bool
def extent (n r : ℕ) (a : Bank) := if a.2 then n else r
def number (a : Bank) := 2*a.1.toNat + a.2.toNat
def width (n r b : ℕ) := max (endAddr 0 (packets n b) (planes r))
  (endAddr 0 (packets r b) (planes r))
def start (base n r b : ℕ) (a : Bank) := base + number a * width n r b
def stop (base n r b : ℕ) (a : Bank) :=
  endAddr (start base n r b a) (packets (extent n r a) b) (planes r)

structure Space (n r b : ℕ) where
  base : ℕ
  positive : 0 < b
  capacity : base + 4*width n r b < 2^b

namespace Space
variable {n r b j k : ℕ} (g : Space n r b)

def lo (a : Bank) := start g.base n r b a
def hi (a : Bank) := stop g.base n r b a
def dist (a : Bank) := g.lo a + 3*span (packets (extent n r a) b) (planes r)
def addr (a : Bank) (j : ℕ) := g.dist a + (j/b)*planes r

theorem size (a : Bank) : g.hi a ≤ g.base+(number a+1)*width n r b := by
  have h : endAddr 0 (packets (extent n r a) b) (planes r) ≤ width n r b := by
    unfold extent width
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  rw [hi,stop,start,Nat.succ_mul]
  unfold endAddr at *
  omega

theorem fit (a : Bank) :
    endAddr (g.lo a) (packets (extent n r a) b) (planes r) < 2^b := by
  have ha : number a+1 ≤ 4 := by rcases a with ⟨i,j⟩;cases i <;> cases j <;> decide
  exact (g.size a).trans_lt ((Nat.add_le_add_left
    (Nat.mul_le_mul_right _ ha) _).trans_lt g.capacity)

theorem order (a c : Bank) (h : number a < number c) : g.hi a ≤ g.lo c :=
  (g.size a).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

theorem sep {a c : Bank} (ne : a ≠ c) : g.hi a ≤ g.lo c ∨ g.hi c ≤ g.lo a := by
  have hn : number a ≠ number c := by
    rcases a with ⟨i,j⟩
    rcases c with ⟨k,l⟩
    cases i <;> cases j <;> cases k <;> cases l <;> first | decide | contradiction
  exact (lt_or_gt_of_ne hn).imp (g.order _ _) (g.order _ _)

def plan (a : Bank) := layout a.1 (g.fit a)

theorem head (a : Bank) (j : ℕ) : (g.plan a).atP (j/b) 103 = g.addr a j := by
  change ptr a.1 (g.lo a) _ _ _ 103 = _
  rw [ptr,addr,dist,show (103:Reg).val-100 = 3 from rfl,show stride a.1 103 (planes r) =
    planes r by simp [stride]]

theorem inside (a : Bank) (h : j < extent n r a) :
    g.lo a ≤ g.addr a j ∧ g.addr a j + planes r ≤ g.hi a := by
  refine ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _),?_⟩
  have hr := room (packet g.positive h).le a.1 (planes r) 103
  rw [show stride a.1 103 (planes r) = planes r by simp [stride]] at hr
  change g.lo a + 3*span (packets (extent n r a) b) (planes r) + j/b*planes r + planes r ≤
    endAddr (g.lo a) (packets (extent n r a) b) (planes r)
  unfold endAddr
  omega

theorem fits (a : Bank) (h : j < extent n r a) : g.addr a j + planes r < 2^b :=
  (g.inside a h).2.trans_lt (g.fit a)

theorem lane_sep {a c : Bank} (hj : j < extent n r a) (hk : k < extent n r c)
    (h : (a,j) ≠ (c,k)) :
    (g.addr a j = g.addr c k ∧ lane g.positive j ≠ lane g.positive k) ∨
      g.addr a j + planes r ≤ g.addr c k ∨ g.addr c k + planes r ≤ g.addr a j := by
  by_cases e : a=c
  · subst c
    rcases lt_trichotomy (j/b) (k/b) with h₁|h₁|h₁
    · have hm := Nat.mul_le_mul_right (planes r) h₁
      rw [Nat.succ_mul] at hm
      unfold addr
      omega
    · left
      refine ⟨by rw [addr,addr,h₁],?_⟩
      intro he
      have hm : j%b=k%b := congrArg Fin.val he
      have he' := Nat.div_add_mod j b
      rw [h₁,hm,Nat.div_add_mod] at he'
      exact h (by rw [he'])
    · have hm := Nat.mul_le_mul_right (planes r) h₁
      rw [Nat.succ_mul] at hm
      unfold addr
      omega
  · obtain ⟨hl,hu⟩ := g.inside a hj
    obtain ⟨hl',hu'⟩ := g.inside c hk
    exact .inr ((g.sep e).imp (fun hh => hu.trans (hh.trans hl')) (fun hh => hu'.trans (hh.trans hl)))

end Space
end WMI.GX.Net.Physical
