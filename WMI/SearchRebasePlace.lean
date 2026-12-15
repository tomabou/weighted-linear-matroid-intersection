import WMI.SearchRebaseSnapshot

/-!
# Launching a complete two-orientation trial at its physical addresses

The trial registers supply the two caps and the workspace index.
The static assumptions talk only about immutable memory, affine
header words, physical matrices and geometry, not about a run.
-/
namespace WMI.Search.Build.Rebase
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
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache
variable {side : Bool} {C : Slots b} {B : Panel b} {M : Gather.Meta}
variable {vs : Seen} {enc : K ≃ Fin q} {rows : Node → ℕ} {out : ℕ}
open WMI.PivotCache.Seed WMI.Search.Gather WMI.Search.Gather.Numeric
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)}
variable {Bk : Twin.Book K r n} {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
variable {γ γ' H ub bb addr before amount : ℕ} {η : ℝ} {P : Twin.Engines enc η γ γ'}
variable {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)} {hb : 2^H≤b}
variable {T : Site} {inner : Cmd}
variable {D : Map b} {base queue : ℕ} {J : Trials.Job} {origin : State b}

def Map.attempts (D : Map b) (A : Priority.Stage c F₀ F₁) (lo p base queue : ℕ)
    (enc : K ≃ Fin q) (left right : Cmd) :=
  D.job (p+3*r) base queue r A.q.labels.length (A.q.liveTop lo)
    A.q.graph (A.q.active lo) (Numeric.command false enc left) (Tall.probe enc right)

structure Decks (P : Twin.Engines enc η γ γ') (A : Priority.Stage c F₀ F₁)
    (π : (E ⊕ Fin r) ≃ Fin (cols r n)) (ρ : Equiv.Perm (Fin r))
    (Bk : Twin.Book K r n) (Z : TwinDual.Layout r n)
    (s : State b) (D : Map b) (left right : Cmd)
    (H ub bb U p base : ℕ) : Prop where
  source : Snapshot D s base p
  physical : ∀ h, 0<h → h≤r → ∀ t : State b,
    (∀ z : Word b, z.val<p → t.mem z=s.mem z) →
    Written t (base+D.stride*h) D.count (D.stride*h) D.docs →
    ResidentPlan P A π ρ Bk Z t (D.grid base h) left right
      (normal r A.q.labels.length h) H ub bb U (D.start base h) (D.pc base h)

theorem Decks.place
    (info : Decks P A π ρ Bk Z s D left right H ub bb U p base)
    (job : J=D.attempts A lo p base queue enc left right)
    (fit : Fits D J U) (w : J.n*J.r+2*J.r<2^b)
    (arch : Archive J origin p (A.q.active lo))
    (old : ∀ z : Word b, z.val<p → origin.mem z=s.mem z) :
    Place command (Numeric.command false enc left) (Tall.probe enc right) J origin
      A.q.graph (A.q.active lo) := by
  intro h pos le a live hl hr
  have hat : J.base=base := by rw [job];rfl
  have rk : J.r=r := by rw [job];rfl
  have labels : J.n=A.q.labels.length := by rw [job];rfl
  have height := fit.order h
  have high := (fit.high le).trans_lt fit.lease
  have low := arch.room
  have fresh := arch.endAt
  have snap : Snapshot D origin J.base p := by
    rw [hat]
    exact info.source.keep (by omega) old
  obtain ⟨t,exec,fr,src,ini,words⟩ := read fit arch snap w le live hl hr
  have prior (z : Word b) (hz : z.val<p) : t.mem z=s.mem z :=
    (fr.mem z (.inl (by omega))).trans
      ((live.1.mem z (.inl (by omega))).trans (old z hz))
  rw [height,hat] at words
  have plan := info.physical h pos (by omega) t prior words
  rw [hat] at src ini fr
  have installed := plan.install src (lo:=lo) (by rw [←show normal J.r J.n h=normal r A.q.labels.length h from by rw [rk,labels]];exact ini)
  rw [←show normal J.r J.n h=normal r A.q.labels.length h from by rw [rk,labels]] at installed
  have output : J.output h=(D.grid base h).out (D.start base h) := by
    rw [out,job];rfl
  refine ⟨t,_,_,_,_,_,exec,?_,?_,fr,installed,output,?_⟩
  · subst J
    exact le_rfl
  · unfold Map.pc;omega
  · intro small
    have cap := fit.apart small pos
    have roots := supply_valid A lo plan.ceiling plan.initial plan.adequate
    have run := track_root A.q.graph (D.grid base h).height roots.roots roots.high roots.size
    have bound := run.output roots.closed (normal J.r J.n h)
    rw [output,out]
    omega

end WMI.Search.Build.Rebase
