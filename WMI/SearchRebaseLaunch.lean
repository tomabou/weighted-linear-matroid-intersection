import WMI.SearchRebasePlace
import WMI.CostPriorityWidth

/-! # A single physical program for every clipped epoch, from the seed ABI -/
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
variable {keys seedLabels : ℕ}

theorem event_bound (hr : 0<r) (cur : A.q.Cursor lo) :
    (answer (A.liveEntry lo).tape).length≤Priority.Stage.eventMax r A.q.labels.length := by
  obtain ⟨cap,es,eq,_⟩ := A.total hr
  have h := A.receipt_size eq hr
  rw [(A.live_total hr cur eq).2.2,List.length_append] at h
  omega

theorem Decks.launch
    (info : Decks P A π ρ Bk Z s D left right H ub bb U p base)
    (job : J=D.attempts A lo p base queue enc left right)
    (fit : Fits D J U)
    (w : A.q.labels.length*r+2*r<2^b)
    (hr : 0<r) (cur : A.q.Cursor lo)
    (low : p+3*r+5≤base)
    (pad : Priority.Stage.eventMax r A.q.labels.length≤U)
    (hi : queue+Priority.Stage.eventMax r A.q.labels.length<2^b)
    (seed : SeedRAM.Fit b (A.seedJob seedLabels keys p lo)) (tags : A.NormalTags)
    (clock : 2*A.q.top+1<2^b) (args : SeedRAM.Args s (A.seedJob seedLabels keys p lo))
    (resident : Priority.Stage.Resident s A seedLabels keys lo) (width : 30<2^b)
    (head : s.reg 165=word b (p+3*r)) (qptr : s.reg 163=word b queue) :
    Priority.Stage.Launch A lo s seedLabels keys p J (prepare command)
      (Numeric.command false enc left) (Tall.probe enc right) := by
  have events := event_bound hr cur
  have rk : J.r=r := by rw [job];rfl
  have sz : J.n=A.q.labels.length := by rw [job];rfl
  have ref : J.base=base := by rw [job];rfl
  have dst : J.queue=queue := by rw [job];rfl
  have src : J.header=p+3*r := by rw [job];rfl
  have small : J.n*J.r+2*J.r<2^b := by rw [rk,sz];exact w
  refine ⟨seed,tags,clock,args,resident,rk,sz,by rw [job];rfl,small,width,by rw [src,head],
    by rw [dst,qptr],src.ge,by omega,?_,?_,?_,by omega,?_⟩
  · rw [fit.order];omega
  · intro i j le
    rw [fit.order,fit.order]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _
  · intro h _ le
    have ep : J.output h=J.beginAt h+D.extent := by rw [job];rfl
    have hq := fit.high le
    omega
  · intro v saved mem _
    exact setup (info.place job fit small saved (fun _ hz => mem _ (.inl hz)))

end WMI.Search.Build.Rebase
