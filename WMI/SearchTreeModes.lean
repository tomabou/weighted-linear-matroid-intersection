import WMI.SearchTreeBreaks
import WMI.SearchTreeGate
import WMI.SearchLeafSweep

/-! # Connecting both token colors to actual reads from a single native scatter -/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {f : Frozen} {V : Seen} {xs : List Token} {ys : List Packet}
variable {v : Node} {ss : List Seed} {caps : Budget}

variable {U top e : ℕ}
open WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.LeafCursor
variable {ds : List ℕ} {pts : List Native.Point} {X : Token}

structure ModeImage (G : Grid b) (s : State b) (d : ℕ) (A : Priority.Stage c F₀ F₁)
    (ds : List ℕ) (pts : List Native.Point) : Prop where
  written : Native.Correct s G.atoms G.ranks ds pts
  coverage : ∀ i z, point A i z ∈ pts
  tags : ∀ z, A.p.tag z<G.n
  small : 2*A.q.top+1<2^b
  ranks : G.ranks+32*G.n≤d
  modes : G.atoms+32*G.n≤d

theorem ModeImage.read (m : ModeImage G s d A ds pts) (i : Bool) (z : E ⊕ Fin r) :
    ∃ a, located ds (A.q.graph.rank (.target i (A.p.tag z))) a ∧
      ModeRAM.Out s i (G.atoms+32*A.p.tag z) (G.ranks+32*A.p.tag z)
        (A.q.graph.rank (.target i (A.p.tag z)))
        (ModeRAM.target i (A.q.graph.mate i (A.p.tag z)) a
          (A.q.graph.rank (.source (!i) (A.p.tag z)))) := by
  obtain ⟨a,mem,le,eq,w⟩ := m.written _ (m.coverage i z)
  rw [gate_exact]
  exact ⟨a,⟨mem,le,eq⟩,w⟩

theorem ModeImage.price (m : ModeImage G s d A ds pts) (x : Token) (hx : AllIn (supply A) x) :
    Pull.Item s G.ranks d A.q.graph.rank x := by
  have key (v : Node) (hv : v∈supply A) :
      Pull.Key s G.ranks d A.q.graph.rank (.plain v) v ∧
      Pull.Key s G.ranks d A.q.graph.rank (.cross v) v := by
    have fit := (rank_high hv).trans_lt m.small
    obtain ⟨z,hz⟩ := addressable hv
    have t := m.tags z
    have h := m.ranks
    cases v with
    | source i a | target i a =>
      change a=A.p.tag z at hz
      subst a
      obtain ⟨_,_,_,_,⟨f₀,f₁⟩,⟨g₀,g₁⟩⟩ := m.read i z
      cases i <;> constructor <;> constructor
      all_goals
        first
        | exact (congrArg Fin.val f₀).trans (word_exact fit)
        | exact (congrArg Fin.val f₁).trans (word_exact fit)
        | exact (congrArg Fin.val g₀).trans (word_exact fit)
        | exact (congrArg Fin.val g₁).trans (word_exact fit)
        | simp only [Splice.tag,Emit.knd,Parser.label,Bool.toNat_false,Bool.toNat_true];omega
  cases x with
  | keep => trivial
  | plain => exact (key _ hx).1
  | cross => exact (key _ hx).2

theorem ModeImage.entry (m : ModeImage G s d A ds pts) (br : Breaks G ds top)
    (loc : PlaceAt G d 0 j p) (on : On A.q.graph f) (cut : f.cut=G.cut j)
    (x : Token) (safe : permitted (supply A) f (G.cut (j+1)) x) :
    Atom.Entry (atom G p) s (Atom.highMode f) x := by
  have key (v : Node) (hv : v∈supply A) (lo : f.cut≤f.rank v) (hi : f.rank v<G.cut (j+1)) :
      Atom.At (atom G p) s (Atom.highMode f) (.plain v) v ∧
      Atom.At (atom G p) s (Atom.highMode f) (.cross v) v := by
    obtain ⟨z,hz⟩ := addressable hv
    have low : Parser.label v<(atom G p).n := by rw [hz];exact m.tags z
    cases v with
    | source i a =>
      change a=A.p.tag z at hz
      subst a
      obtain ⟨_,_,⟨f₀,f₁⟩,_⟩ := m.read i z
      have fix : Atom.highMode f (.source i (A.p.tag z)) = .src i := by
        rw [Atom.highMode,ite_eq_left lo]
      refine ⟨⟨low,?_⟩,low,?_⟩
      all_goals rw [fix];cases i <;> first | exact f₀ | exact f₁
    | target i a =>
      change a=A.p.tag z at hz
      subst a
      obtain ⟨idx,h,_,⟨g₀,g₁⟩,_⟩ := m.read i z
      have pred := br.encloses (j:=j) loc.between.1 h
        (by rw [←cut,←on.rank];exact lo) (by rw [←on.rank];exact hi)
      have mt : f.mate i (A.p.tag z)=A.q.graph.mate i (A.p.tag z) := by
        rw [Frozen.mate,Frozen.mate,on.adjacency]
      have fix : Atom.highMode f (.target i (A.p.tag z)) =
          ModeRAM.target i (A.q.graph.mate i (A.p.tag z)) idx
            (A.q.graph.rank (.source (!i) (A.p.tag z))) := by
        rw [Atom.highMode,ite_eq_left lo,mt,on.rank,cut,ModeRAM.target,pred]
      refine ⟨⟨low,?_⟩,low,?_⟩
      all_goals rw [fix];cases i <;> first | exact g₀ | exact g₁
  cases x with
  | keep => trivial
  | plain => exact (key _ safe.1 safe.2.1 safe.2.2).1
  | cross => exact (key _ safe.1 safe.2.1 safe.2.2).2

theorem ModeImage.tables (m : ModeImage G s d A ds pts) (br : Breaks G ds top)
    (scarce : ∀ i z, Cuts.scarce A.p A.state i z∈ds) :
    Tables G A.q.graph (supply A) s d :=
  ⟨m.price,m.modes,fun _ _ on cut small => br.silent small scarce on cut,
    fun _ _ _ on cut loc => m.entry br loc on cut⟩

end WMI.Search.Build

