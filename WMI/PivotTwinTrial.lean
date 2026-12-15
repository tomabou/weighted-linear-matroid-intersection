import WMI.PivotTwinPeriod
import WMI.SearchTrialSheet

/-!
A successful final retry hands the exact located event archive to the
journal. No callback is given a guessed event cap, accepted trial index,
or precomputed stack. The setup and both numerical callbacks still have
to satisfy the search engine contract.
-/
namespace WMI.PivotCache.Twin.Journal
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut
variable {F : Type} [Field F] {b q r n g h lo k u p d cap base keys top endAt : ℕ} {s t : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ}
  {B T : Book F r n} {P : Engines e η g h}
  {L R E : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
  {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {A A' : Stage c L R}
  {es : List Event}


open WMI.Search.Trials
variable [DecidableEq E] [DecidableEq F] {J : Trials.Job} {setup left right : Cmd}

theorem actual (H : Stage.Launch A lo s base keys p J setup left right)
    (hr : 0 < r) (cur : A.q.Cursor lo) (sep : P.cell n+4 ≤ p) :
    let trial := (A.liveEntry lo).accepted r A.q.labels.length
    ∃ (i : ℕ) (D : Delivery (n:=n) P (Stage.probe setup left right) s A),
      i ≤ r.log2+1 ∧ trial=capAt r i ∧ (∀ j < i, 2^j < r) ∧
      D.lo = lo ∧ D.first = p ∧ D.queue = J.queue ∧ D.tape = J.output trial ∧
      D.read = 22*(r-lo)+29+Trials.spent J (i+1) + P.reserve + 63 +
        24*(answer (A.liveEntry lo).tape).length := by
  intro trial
  obtain ⟨t,k,i,run,charge,small,win,tooSmall,inp,ordered,clk,fr⟩ := H.produce hr cur
  let D : Delivery (n:=n) P (Stage.probe setup left right) s A :=
    ⟨lo,p,J.output trial,J.queue,22*(r-lo)+29+Trials.spent J (i+1),cur,sep,ordered,
      t,k,run,charge,inp,clk,fr⟩
  exact ⟨i,D,small,win,tooSmall,rfl,rfl,rfl,rfl,rfl⟩

end WMI.PivotCache.Twin.Journal
