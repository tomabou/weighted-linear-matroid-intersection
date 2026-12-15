import WMI.SearchDynamicLaunch

/-! Enlarging a trial clock changes no register, memory layout, command,
or logical result. It permits the measured producer to use a smaller
clock than the uniform certificate of its archived launch. -/
namespace WMI.GX.Net.Priority.Stage
open WMI.RAM WMI.Search WMI.Search.Cut WMI.Search.Build
open WMI.Search.Nested.Dispatch WMI.Search.Build.Rebase
variable {E K F₀ F₁ : Type} [Field K] [DecidableEq E] [DecidableEq K]
variable {b r q lo base keys p start queue : ℕ} {s : State b}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁} {A : Stage c F₀ F₁}
variable {J : Trials.Job} {setup left right : Cmd} {cost : ℕ→ℕ}

theorem Launch.reclock (W : Launch A lo s base keys p J setup left right)
    (grow : ∀ h, 0<h → h≤r → J.clocks h≤cost h) :
    Launch A lo s base keys p {J with clocks := cost} setup left right := by
  refine ⟨W.fit,W.tags,W.clock,W.args,W.resident,W.rank,W.size,W.timestamp,W.bound,
    W.width,W.registered,W.queue,W.room,W.low,W.head,W.order,W.space,W.high,?_⟩
  intro v data mem pins
  have original : Trials.Archive J v p (A.q.active lo) :=
    ⟨data.header,data.pos,data.count,data.packed,data.room,data.endAt⟩
  intro h pos cap t progress c₀ c₁
  obtain ⟨x,k,pc,a,z,d,T,E,B,L,F,S,safe⟩ := W.stage v original mem pins h pos cap t progress c₀ c₁
  refine ⟨x,k,pc,a,z,d,T,E,?_,L,F,S,safe⟩
  exact B.trans (grow h pos (cap.trans_eq W.rank))

theorem Launch.reclock_dynamic (D : Map b) (enc : K ≃ Fin q) (L R : Cmd)
    (pre post : ℕ→ℕ)
    (W : Launch A lo s base keys p (D.dynamic A lo p start queue enc L R pre) setup left right)
    (grow : ∀ h, 0<h → h≤r → pre h≤post h) :
    Launch A lo s base keys p (D.dynamic A lo p start queue enc L R post) setup left right := by
  have B (h : ℕ) (pos : 0<h) (cap : h≤r) :
      (D.dynamic A lo p start queue enc L R pre).clocks h≤
        (D.dynamic A lo p start queue enc L R post).clocks h := by
    unfold Map.dynamic
    dsimp only
    have := grow h pos cap
    omega
  exact W.reclock B

end WMI.GX.Net.Priority.Stage
