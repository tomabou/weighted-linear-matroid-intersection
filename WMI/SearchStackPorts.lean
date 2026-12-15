import WMI.SearchEmitBridge

/-! # Live queue and inverse pointers on return from the parser -/
namespace WMI.Search.Parser
open WMI.RAM

variable {b k : ℕ} {s t : State b}

theorem command_pins (run : Exec command s k t) (i : Reg)
    (which : i = 163 ∨ i = 178 ∨ i = 179 ∨ i = 102) : t.reg i=s.reg i := by
  cases run with
  | seq prefixCmd branch =>
    have past := preserved prefixCmd i (by rcases which with rfl|rfl|rfl|rfl <;> decide)
    cases branch with
    | yes _ set =>
      cases set
      rw [Op.exec,State.put_ne _ _ (by rcases which with rfl|rfl|rfl|rfl <;> decide)]
      exact past
    | no _ launchCmd =>
      exact (launch_preserves launchCmd i
        (by rcases which with rfl|rfl|rfl|rfl <;> decide)).trans past

end WMI.Search.Parser

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Search.Emit WMI.RAM
variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]
variable {A A' : Stage c F₀ F₁} {lo b k base keys p n N cap l h : ℕ} {s : State b}
variable {σ₀ : F₀ ≃ Fin n} {σ₁ : F₁ ≃ Fin n} {es : List Event}

theorem Feed.driver_ports {eg : Engine b A.q.graph} {t : State b} {cpu : ℕ}
    (g : Feed A lo eg s base keys p k)
    (text : (producer eg.code).span < 2^b)
    (run : Exec (driver eg.code) s cpu t) :
    t.reg 163 = word b (Emit.queue p r A.q.labels.length) ∧
    t.reg 178 = s.reg 178 ∧ t.reg 179 = s.reg 179 ∧ t.reg 102 = word b r := by
  obtain ⟨v,_,he,_,inp,_,rows,lhs,rhs,_⟩ := g.events
  cases run with
  | seq body cmd =>
    obtain ⟨_,rfl⟩ := RAM.run_unique (he.run_compile text) (body.run_compile text)
    exact ⟨(Parser.command_pins cmd _ (.inl rfl)).trans inp.base,
      (Parser.command_pins cmd _ (.inr (.inl rfl))).trans lhs,
      (Parser.command_pins cmd _ (.inr (.inr (.inl rfl)))).trans rhs,
      (Parser.command_pins cmd _ (.inr (.inr (.inr rfl)))).trans rows⟩

end WMI.GX.Net.Priority.Stage
