import WMI.SearchRouteCall

/-! # Concrete high and low leaves routed through a physical projection -/
namespace WMI.Search.RouteRAM
open WMI.RAM WMI.Search.Splice WMI.Search.Cross
variable {b i j k p q d n a r c : ℕ} {s t u : State b} {x : Token} {v : Node}
variable {xs : List Token} {y : Packet} {ys zs : List Packet} {rows : Bool} {caps : Budget}

open WMI.Search.Cut
variable {rank : Node → ℕ} {cut h : ℕ} {desc : Node → Atom.Mode} {J : Atom.Job}
variable {f : Frozen} {top : ℕ} {m : Seen}

def clean : Skeleton → Prop
 | .nil => True
 | .emit p => plain p
 | .seq p q => clean p ∧ clean q
 | .guard _ p => clean p

theorem clear (p : Skeleton) (valid : clean p) (m : Seen) (y : Packet)
    (hy : y ∈ (scan p m).1) : plain y := by
  induction p generalizing m with
  | nil => contradiction
  | emit => cases List.mem_singleton.mp hy;exact valid
  | guard v p ih =>
    rw [scan] at hy
    split at hy
    · contradiction
    · exact ih valid _ hy
  | seq p q ih ij =>
    rw [scan,List.mem_append] at hy
    exact hy.elim (ih valid.1 _) (ij valid.2 _)

theorem templates (rows : Bool) (g : ℕ) (key : Atom.Mode) :
    clean (Atom.template rows g key) := by
  cases rows <;> rcases key with ⟨_|_,_|_⟩ | ⟨_|_⟩ | ⟨_|_⟩ | ⟨_|_⟩ | ⟨_|_⟩ <;>
    simp [Atom.template,Atom.source,Atom.target,clean,plain]

theorem atomic (rows : Bool) (desc : Node → Atom.Mode) (rank : Node → ℕ) (cut : ℕ) :
    Family (active rank cut) (Atom.term rows desc) := by
  refine ⟨fun _ => rfl,?_⟩
  intro x selected
  cases x with
  | keep => contradiction
  | plain v | cross v => exact clear _ (templates _ _ _)

theorem high_view (f : Frozen) (x : Token) (m : Seen) :
    scan (mixed false (active f.rank f.cut) (Atom.term true (Atom.highMode f)) x) m =
      scan (Atom.term true (Atom.highMode f) x) m := by
  cases x with
  | keep e =>
    rcases e with _|_|_|_|_|(_|_) <;> rfl
  | plain v | cross v =>
    by_cases ok : f.cut ≤ f.rank v
    · rw [mixed,ite_eq_left (by simp [active,ok])]
    · cases v <;> simp [mixed,active,ok,Atom.term,Atom.highMode,passive,Atom.template,
        Parser.label,scan_forest,scan]

theorem scan_eq {P Q : Token → Skeleton}
    (same : ∀ x : Token, ∀ m : Seen, scan (P x) m = scan (Q x) m) :
    scan (forest P xs) m = scan (forest Q xs) m := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => rw [forest,forest,scan.eq_4,scan.eq_4,same,ih]

theorem high (z : Start J s p a f.cut h q d f.rank (Atom.highMode f) caps xs)
    (no : Atom.Silent f top) (safe : ∀ x ∈ xs, Atom.Limited f top x) :
    let script := (scan (forest (Atom.forestHigh f) xs) []).1
    let ys := clip Packet.cost caps script
    ∃ t k, Exec (invoke (Atom.code true) false) s k t ∧
      k ≤ charge xs.length (2*xs.countP (active f.rank f.cut)+1) ∧
      Atom.Prepared t d ys ∧
      (t.reg 27).val=(Trim.accepted caps script).toNat ∧
      ys.length ≤ 2*xs.length+5*(2*xs.countP (active f.rank f.cut)+1) ∧
      (∀ addr : Word b, addr.val<h ∨ d+2*(2*xs.length+5*ceiling xs) ≤ addr.val →
        t.mem addr=s.mem addr) := by
  obtain ⟨t,k,ex,le,ready,flag,size,fr⟩ := invoked z (atomic true _ _ _) false
  let us := pull (active f.rank f.cut) 0 xs
  have eq := Atom.high_forest (m:=[]) no safe
  unfold Atom.discover at eq
  rw [scan_eq (high_view f),eq] at ready flag size
  rw [pull_len] at le
  have bound := Atom.bound true (Atom.highMode f) us []
  refine ⟨t,k,ex,le,ready,flag,?_,fr⟩
  rw [←pull_len _ 0 xs]
  exact size.trans (Nat.add_le_add_left bound _)

theorem low_view (f : Frozen) (x : Token) (m : Seen) :
    scan (mixed false (active f.rank 0) (Atom.term false (Atom.lowMode f)) x) m =
      scan (Atom.term false (Atom.lowMode f) x) m := by
  cases x with
  | keep e => rcases e with _|_|_|_|_|(_|_) <;> rfl
  | plain v | cross v => rw [mixed,ite_eq_left (by simp [active])]

theorem low (z : Start J s p a 0 h q d f.rank (Atom.lowMode f) caps xs)
    (no : Atom.SilentBelow f) (safe : ∀ x ∈ xs, Atom.Limited f f.cut x) :
    ∃ t k, Exec (invoke (Atom.code false) false) s k t ∧
      k ≤ charge xs.length (2*xs.countP (active f.rank 0)+1) ∧
      Atom.Concludes t d (Atom.output caps f xs) ∧
      (∀ addr : Word b, addr.val<h ∨ d+2*(2*xs.length+5*ceiling xs) ≤ addr.val →
        t.mem addr=s.mem addr) := by
  obtain ⟨t,k,ex,le,ready,flag,_,fr⟩ := invoked z (atomic false _ _ _) false
  have eq := Atom.low_result (m:=[]) no safe
  unfold Atom.discover at eq
  rw [scan_eq (low_view f),←eq] at ready flag
  rw [pull_len] at le
  rw [Atom.output_eq]
  refine ⟨t,k,ex,le,?_,fr⟩
  exact Atom.concluded (s:=t) ⟨ready.2.1,ready.2.2,flag,ready.1,rfl⟩

end WMI.Search.RouteRAM
