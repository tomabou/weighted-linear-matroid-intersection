import WMI.SearchRebasePlace

/-! Dynamic per-trial preflight. The controller saves no static trial
directory below its search boundary: the same preflight code builds
the current record from the actual caps and archived seed state. -/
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


def Map.mobile (D : Map b) (base h : ℕ) : Grid b :=
  { D.grid base h with atoms := D.atoms + D.stride*h, ranks := D.ranks + D.stride*h }

theorem mobile_out (D : Map b) (base h : ℕ) :
    (D.mobile base h).out (D.start base h)=base+D.stride*h+D.extent :=
  out D base h

def Map.dynamic (D : Map b) (A : Priority.Stage c F₀ F₁) (lo p base queue : ℕ)
    (enc : K ≃ Fin q) (left right : Cmd) (pre : ℕ→ℕ) : Trials.Job :=
  let J := D.attempts A lo p base queue enc left right
  { J with clocks := (fun h =>
      let X := D.mobile base h
      pre h+X.fee+charge (Dual.bus b (Numeric.command false enc left) (Tall.probe enc right) Trials.shield)
        (X.tree (D.start base h)) A.q.graph (A.q.active lo) (normal r A.q.labels.length h)) }

def Dynamic (P : Twin.Engines enc η γ γ') (A : Priority.Stage c F₀ F₁)
    (π : (E ⊕ Fin r) ≃ Fin (cols r n)) (ρ : Equiv.Perm (Fin r))
    (Bk : Twin.Book K r n) (Z : TwinDual.Layout r n)
    (s : State b) (D : Map b) (left right preflight : Cmd) (pre : ℕ→ℕ)
    (H ub bb U p base queue lo : ℕ) : Prop :=
  let J := D.dynamic A lo p base queue enc left right pre
  ∀ origin : State b, Archive J origin p (A.q.active lo) →
    (∀ z : Word b, z.val<p ∨ J.base ≤ z.val → origin.mem z=s.mem z) →
    (∀ j : Reg, 92≤j.val → (j.val<150 ∨ 161<j.val) → origin.reg j=s.reg j) →
    ∀ h : ℕ, 0<h → h≤r → ∀ t : State b, Live J origin t h →
      t.reg 90=word b (normal r A.q.labels.length h false) →
      t.reg 91=word b (normal r A.q.labels.length h true) →
      ∃ v k, Exec preflight t k v ∧ k≤pre h ∧
        Zone Trials.shield (J.beginAt h) (D.pc base h) t v ∧
        Source (D.mobile base h) v (D.start base h) (D.pc base h) ∧
        Initial v p (D.pc base h) (A.q.active lo) (normal r A.q.labels.length h) ∧
        ResidentPlan P A π ρ Bk Z v (D.mobile base h) left right
          (normal r A.q.labels.length h) H ub bb U (D.start base h) (D.pc base h)

variable {preflight : Cmd} {pre : ℕ→ℕ}

theorem Dynamic.place
    (info : Dynamic P A π ρ Bk Z s D left right preflight pre H ub bb U p base queue lo)
    (job : J=D.dynamic A lo p base queue enc left right pre)
    (fit : Fits D J U)
    (arch : Archive J origin p (A.q.active lo))
    (old : ∀ z : Word b, z.val<p ∨ J.base ≤ z.val → origin.mem z=s.mem z)
    (regs : ∀ j : Reg, 92≤j.val → (j.val<150 ∨ 161<j.val) → origin.reg j=s.reg j) :
    Place preflight (Numeric.command false enc left) (Tall.probe enc right) J origin
      A.q.graph (A.q.active lo) := by
  subst J
  intro h pos le a live hl hr
  obtain ⟨t,k,E,hk,fr,src,ini,plan⟩ := info origin arch old regs h pos le a live hl hr
  have installed := plan.install src (lo:=lo) ini
  have output : (D.dynamic A lo p base queue enc left right pre).output h =
      (D.mobile base h).out (D.start base h) := by
    rw [mobile_out]
    rfl
  have pc : (D.dynamic A lo p base queue enc left right pre).beginAt h≤D.pc base h := by
    change base+D.stride*h≤base+D.stride*h+D.count
    omega
  refine ⟨t,k,D.pc base h,p,D.start base h,D.mobile base h,E,?_,pc,fr,installed,output,?_⟩
  · exact Nat.add_le_add_right (Nat.add_le_add_right hk _) _
  · intro small
    have cap := fit.apart small pos
    have roots := supply_valid A lo plan.ceiling plan.initial plan.adequate
    have run := track_root A.q.graph (D.mobile base h).height roots.roots roots.high roots.size
    have bound := run.output roots.closed (normal r A.q.labels.length h)
    rw [output,mobile_out]
    change base+D.stride*h+D.extent+2*(Nested.result (Nested.full A.q.graph)
      (Nested.roots (A.q.active lo)) (normal r A.q.labels.length h)).length ≤ _
    change base+D.stride*h+D.extent+2*U≤_ at cap
    omega

end WMI.Search.Build.Rebase

