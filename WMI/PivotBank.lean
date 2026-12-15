import WMI.PivotMirror
import WMI.CostAspectGate

/-!
# Saving and restoring one packed dictionary's live CPU context

The saved words cover exactly the persistent registers, including the
active history count. Slots occur in a fixed order. Neither the backup
nor the restore consults the resident matrix data.
-/
namespace WMI.PivotCache.Bank
set_option maxRecDepth 4096
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost
variable {b p : ℕ} {s t z : State b}

def regs : List Reg := [85,212,213,214,215,216,217,218,219,222,251,252,255]
def Safe (xs : List Reg) : Prop := ∀ x ∈ xs, x ≠ 89 ∧ x ≠ 90

def dump : List Reg → List Op
  | [] => []
  | x::xs => .store 90 x :: .alu .add 90 90 89 :: dump xs

def fill : List Reg → List Op
  | [] => []
  | x::xs => .load x 90 :: .alu .add 90 90 89 :: fill xs

def Archive (z s : State b) : ℕ → List Reg → Prop
  | _,[] => True
  | p,x::xs => s.mem (word b p) = z.reg x ∧ Archive z s (p+1) xs

def At (s : State b) (p : ℕ) : Prop := s.reg 89 = word b 1 ∧ s.reg 90 = word b p

theorem Archive.frame {xs : List Reg} (h : Archive z s p xs)
    (fit : p+xs.length ≤ 2^b)
    (mem : ∀ a : Word b, p ≤ a.val → a.val < p+xs.length → t.mem a = s.mem a) :
    Archive z t p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at fit
    simp only [List.length_cons] at mem
    have hw := word_exact (b:=b) (show p < 2^b by omega)
    exact ⟨(mem _ (by rw [hw]) (by rw [hw];omega)).trans h.1,
      ih h.2 (by omega) (fun a ha hb => mem a (by omega) (by omega))⟩

theorem dump_exec (xs : List Reg) (g : Safe xs) (h : At s p)
    (fit : p+xs.length ≤ 2^b) (same : ∀ x ∈ xs, s.reg x = z.reg x) :
    Archive z (execute (dump xs) s) p xs ∧
    Load.Outside s (execute (dump xs) s) p xs.length := by
  induction xs generalizing p s with
  | nil => exact ⟨trivial,fun _ _ => rfl⟩
  | cons x xs ih =>
    let u := s.write (s.reg 90) (s.reg x)
    let v := u.put 90 (Bin.eval .add (s.reg 90) (s.reg 89))
    have hv : At v (p+1) := by
      refine ⟨h.1,?_⟩
      change Bin.eval .add (s.reg 90) (s.reg 89) = _
      rw [h.2,h.1,wAdd]
    rw [List.length_cons] at fit
    have hw := word_exact (b:=b) (show p < 2^b by omega)
    have rest : ∀ y ∈ xs, v.reg y = z.reg y := by
      intro y hy
      have hy' := List.mem_cons_of_mem x hy
      rw [show v.reg y = u.reg y from State.put_ne _ _ (g y hy').2]
      exact same y hy'
    obtain ⟨ha,hf⟩ := ih (fun y hy => g y (List.mem_cons_of_mem x hy)) hv (by omega) rest
    change Archive z (execute (dump xs) v) p (x::xs) ∧
      Load.Outside s (execute (dump xs) v) p (xs.length+1)
    refine ⟨⟨?_,ha⟩,?_⟩
    · rw [hf _ (Or.inl (by rw [hw];omega))]
      change (s.write (s.reg 90) (s.reg x)).mem _ = _
      rw [h.2,State.write_eq,same _ List.mem_cons_self]
    · intro a hout
      rw [hf a (by omega)]
      change (s.write (s.reg 90) (s.reg x)).mem a = _
      rw [h.2]
      exact State.write_ne _ _ (by intro hh;rw [hh,hw] at hout;omega)

theorem Archive.equal {xs : List Reg} (h : Archive z s p xs) (hm : t.mem = s.mem) :
    Archive z t p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih => exact ⟨by rw [hm]; exact h.1,ih h.2⟩

theorem fill_exec (xs : List Reg) (g : Safe xs) (nd : xs.Nodup) (h : At s p)
    (a : Archive z s p xs) :
    (execute (fill xs) s).mem = s.mem ∧
      ∀ y : Reg, y ≠ 90 → (execute (fill xs) s).reg y =
        if y ∈ xs then z.reg y else s.reg y := by
  induction xs generalizing p s with
  | nil => exact ⟨rfl,by simp [fill]⟩
  | cons x xs ih =>
    let u := s.put x (s.mem (s.reg 90))
    let v := u.put 90 (Bin.eval .add (u.reg 90) (u.reg 89))
    have hx := g x List.mem_cons_self
    have hv : At v (p+1) := by
      have h0 : u.reg 89 = word b 1 := (State.put_ne _ _ (Ne.symm hx.1)).trans h.1
      have hp : u.reg 90 = word b p := (State.put_ne _ _ (Ne.symm hx.2)).trans h.2
      refine ⟨h0,?_⟩
      change Bin.eval .add (u.reg 90) (u.reg 89) = _
      rw [h0,hp,wAdd]
    have hv' : Archive z v (p+1) xs := a.2.equal (by rfl)
    obtain ⟨hm,hr⟩ := ih (fun y hy => g y (List.mem_cons_of_mem x hy))
      (List.nodup_cons.mp nd).2 hv hv'
    refine ⟨hm,?_⟩
    intro y hy
    change (execute (fill xs) v).reg y = _
    rw [hr y hy,show v.reg y = u.reg y from State.put_ne _ _ hy]
    by_cases hxy : y=x
    · subst y
      rw [ite_eq_right (List.nodup_cons.mp nd).1,ite_eq_left List.mem_cons_self]
      unfold u
      rw [State.put_eq,h.2,a.1]
    · rw [show u.reg y = s.reg y from State.put_ne _ _ hxy]
      simp [hxy]

theorem good : Safe regs := by unfold Safe regs; decide

def ptr (g N : ℕ) := (N+2)^g
def raw (g N : ℕ) := ptr g N + 13

def move : List Op :=
  [.lit 89 1, .lit 90 2, .load 203 89, .alu .add 203 203 90]
def position (g : ℕ) := move ++ AspectGate.power g ++ [.mov 90 185]
def save (g : ℕ) := position g ++ dump regs
def restore (g : ℕ) := position g ++ fill regs

theorem lengths (g : ℕ) : (save g).length = g+32 ∧ (restore g).length = g+32 := by
  have hx : (dump regs).length = 26 := rfl
  have hy : (fill regs).length = 26 := rfl
  simp only [save,restore,position,List.length_append,hx,hy,
    AspectGate.power_length,List.length_cons,List.length_nil, show move.length=4 from rfl]
  omega

variable {N g : ℕ}

def Header (s : State b) (N : ℕ) := s.mem (word b 1) = word b N

theorem position_exec (g : ℕ) (h : Header s N) :
    let t := execute (position g) s
    At t (ptr g N) ∧ t.mem = s.mem ∧
      ∀ y : Reg, y ≠ 89 → y ≠ 90 → y ≠ 185 → y ≠ 203 → t.reg y = s.reg y := by
  simp only [position,execute_append]
  let v := execute move s
  have hn : v.reg 203 = word b (N+2) := by
    change Bin.eval .add (s.mem (word b 1)) (word b 2) = _
    rw [show s.mem (word b 1) = _ from h,wAdd]
  refine ⟨⟨?_,AspectGate.power_exact g hn⟩,?_,?_⟩
  · change (execute (AspectGate.power g) v).reg 89 = _
    rw [AspectGate.power_frame (j:=89) _ (by decide)];rfl
  · exact AspectGate.power_mem g (s:=v)
  · intro y h₁ h₂ h₃ h₄
    rw [show (execute [.mov 90 185] (execute (AspectGate.power g) (execute move s))).reg y =
      (execute (AspectGate.power g) (execute move s)).reg y from State.put_ne _ _ h₂,
      AspectGate.power_frame _ h₃]
    simp [move,Op.exec,h₁,h₂,h₄]

theorem save_exec (h : Header s N) (fit : raw g N ≤ 2^b) :
    Archive s (execute (save g) s) (ptr g N) regs ∧
      Load.Outside s (execute (save g) s) (ptr g N) 13 := by
  obtain ⟨hp,hm,hr⟩ := position_exec g h
  have hs : ∀ y ∈ regs, (execute (position g) s).reg y = s.reg y := by
    intro y hy
    have hd : ∀ z ∈ regs, z ≠ 185 ∧ z ≠ 203 := by unfold regs; decide
    exact hr y (good y hy).1 (good y hy).2 (hd y hy).1 (hd y hy).2
  obtain ⟨ha,hf⟩ := dump_exec regs good hp fit hs
  rw [save,execute_append]
  exact ⟨ha,fun x hx => (hf x hx).trans (congrFun hm x)⟩

theorem restore_exec (h : Header s N) (H : Archive z s (ptr g N) regs) :
    let t := execute (restore g) s
    t.mem = s.mem ∧ (∀ y ∈ regs, t.reg y = z.reg y) ∧
      ∀ y : Reg, y ∉ regs → y ≠ 89 → y ≠ 90 → y ≠ 185 → y ≠ 203 → t.reg y = s.reg y := by
  obtain ⟨hp,hm,hr⟩ := position_exec g h
  obtain ⟨hf,hg⟩ := fill_exec regs good (by unfold regs;decide) hp (H.equal hm)
  rw [restore,execute_append]
  refine ⟨hf.trans hm,?_,?_⟩
  · intro y hy
    rw [hg y (good y hy).2,ite_eq_left hy]
  · intro y hy h₁ h₂ h₃ h₄
    rw [hg y h₂,ite_eq_right hy,hr y h₁ h₂ h₃ h₄]

end WMI.PivotCache.Bank
