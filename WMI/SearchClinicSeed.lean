import WMI.SearchClinicForm
import WMI.SearchClinicSingle

/-! # Seeding one side without writing any other part of its frame -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Packed.Walk WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.PivotCache WMI.GX.Net.Lane
open WMI.Search.Gather
variable {b a p n l k q i j r d w g h o N H out start line target addr amount : ℕ}
variable {s t u v : State b} {side : Bool} {M : Meta} {B : Panel b}
variable {K : Type} [Field K] {enc : K ≃ Fin q} {C : Slots b} {T : Numeric.Warp}
variable {xs : ℕ → Stripe.Item} {charge : ℕ → ℕ → ℕ}

open WMI.PivotCache.Seed
variable {tags selectors prices active bankSrc width : ℕ}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1400000 in
theorem stamp_exec (enc : K ≃ Fin q)
    (read : Ports s side tags selectors prices active bankSrc)
    (mark : Mark s addr r width H N g line start amount) (lane : C.L=2^H)
    (fit : addr+beginAt side+32<2^b) :
    let M := hmeta addr width b r N g line bankSrc side
    let B := panel enc C addr width r N g line side charge
    ∃ t, Exec (stamp q (enc 0).val side) s 79 t ∧
      Lanes.Written t (addr+beginAt side+13)
        (Stripe.seed M B (tags+start) (selectors+start) prices active amount) ∧
      Parser.Frame s t (addr+beginAt side+13) 19 ∧
      ∀ i : Reg, survives i → t.reg i=s.reg i := by
  intro M B
  let v := execute (form q (enc 0).val side) s
  obtain ⟨val,ptr,one,mem⟩ := formed (charge:=charge) enc read mark lane
  obtain ⟨ws,fr,_,pres⟩ := Trials.store_exec val ptr one (by decide) (by decide)
    (by change addr+beginAt side+13+19<2^b;omega)
  let t := execute (Trials.store 58 59 headFields) v
  have run : Exec (stamp q (enc 0).val side) s
      ((form q (enc 0).val side).length+(Trials.store 58 59 headFields).length) t :=
    .seq (block_exec _ _) (block_exec _ _)
  refine ⟨t,run,ws,fun z hz => (fr z hz).trans (congrFun mem _),?_⟩
  intro i h
  exact (pres i (by rintro rfl;exact (by unfold survives;decide : ¬survives 58) h)).trans
    (form_keep _ h)

theorem Mark.keep (m : Mark s addr r width H N g line start amount)
    (fr : ∀ i, survives i → t.reg i=s.reg i) :
    Mark t addr r width H N g line start amount := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₀,b₁⟩ := m
  constructor <;> rw [fr _ (by unfold survives;decide)] <;> assumption

theorem Ports.keep (m : Ports s side tags selectors prices active bankSrc)
    (fr : ∀ i, survives i → t.reg i=s.reg i) :
    Ports t side tags selectors prices active bankSrc := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := m
  refine ⟨(fr _ (by cases side <;> unfold survives <;> decide)).trans a₁,
    (fr _ (by cases side <;> unfold survives <;> decide)).trans a₂,
    (fr _ (by cases side <;> unfold survives <;> decide)).trans a₃,?_,
    (fr _ (by cases side <;> unfold survives <;> decide)).trans a₅⟩
  rw [fr 214 (by unfold survives;decide),fr 212 (by unfold survives;decide),
    fr 216 (by unfold survives;decide)]
  exact a₄

end WMI.Search.Build.Band.Clinic
