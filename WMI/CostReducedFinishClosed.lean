import WMI.CostReducedComposer

/-! Charge and close one actual compact round. A positive remaining
count re-enters the warm ABI; zero enters the pure LiftOutput ABI. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net.Priority
noncomputable section

variable {F : Type} [Field F] {q b r n d g h cw cv i P : ℕ} {a : Problem F r n}
variable {s t : State b} {e : F ≃ Fin q} {η : ℝ}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {B : Twin.Engines e η g h} {m : Current a keep d (i+1)}
variable {hb : 1<b} {ha : a.admissible d}
variable {out : WMI.Cost.Wide.Semantic.Phase m} {full : out.state.deficit=0}

theorem finish_closed (R : RoomOf B a b cw cv keep (ProfileMirror.addr B keep.card))
    (S : Rebase.Range r n d b) (budget : Budget (close m out full))
    (X : CycleEnd B m out full lab (ProfileMirror.addr B keep.card) s t hb) (count : (s.reg 190).val=i) :
    ∃ v j, Exec finishScale t j v ∧
      j≤Rebase.Export.ticks r keep.card+marshalTicks keep.card+2 ∧
      (v.reg 190).val=i ∧ Ready B ha cw cv hb keep lab (close m out full) v := by
  have counts : (t.reg 190).val=i := (congrArg Fin.val X.digit).trans count
  have M := matched_maps full X.aligned
  cases i with
  | zero =>
    have zero : t.reg 190=word b 0 := Fin.ext (by simpa using counts)
    obtain ⟨v,E,Z,I,Rm⟩ :=
      finish_terminal X.banks M X.profile X.input X.scalar R.layout R.output R.slots zero
    exact ⟨v,_,E,by omega,by rw [Z,word_val,Nat.zero_mod],.done I Rm⟩
  | succ i =>
    have positive : t.reg 190≠word b 0 := by intro e;rw [e,word_val,Nat.zero_mod] at counts;omega
    obtain ⟨v,E,K,W,V,T,Q,F⟩ := finish_live X.banks M X.profile X.input X.scalar R.layout R.slots positive
    have count' : (v.reg 190).val=i+1 := (congrArg Fin.val F).trans counts
    have ready : Resident (execute Counter.tick v) e lab (close m out full) :=
      ready_after_tick T Q W (budget.digit ha S) R.compact count'
    exact ⟨v,_,E,by omega,count',.warm R ⟨⟨X.book,X.perm,K,
      fun x=>compact_seeded full X.aligned X.empty (fun x=>(X.banks.one x).eval) x,V,ready,budget⟩⟩⟩

def overheadRate (B : Twin.Engines e η g h) := armRate B+warmRate B+B.reserve+1250

theorem cost_floor {m : Current a keep d (i+1)} (R : Wide.Round m) (hη : 0≤η) :
    ((r*keep.card:ℕ):ℝ)≤WMI.Cost.ledger R.buffers ((r:ℝ)^η) := by
  have hr : (1:ℝ)≤r := by exact_mod_cast R.steps.rankPos
  have f : 1≤(r:ℝ)^η := Real.one_le_rpow hr hη
  have v : (r:ℝ)*keep.card≤(↑(keep.card+r):ℝ)+(↑(keep.card+r):ℝ)*(r:ℝ)*(r:ℝ)^η := by
    have H := mul_le_mul_of_nonneg_left f (by positivity : 0≤(↑(keep.card+r):ℝ)*(r:ℝ))
    push_cast at H ⊢
    linarith only [H,show 0≤(r:ℝ)*r by positivity,show 0≤(keep.card:ℝ) by positivity,
      show 0≤(r:ℝ) by positivity]
  have sz : 1≤(R.buffers.fullEvents:ℝ) := by
    unfold WMI.Cost.Buffers.fullEvents
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) R.steps.scale.steps,
      Nat.cast_nonneg (α:=ℝ) R.buffers.flushes]
  have mass : 0≤R.steps.scale.mass := by
    unfold WMI.Cost.Scale.mass WMI.Cost.Epochs.mass
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
  have nonneg : 0≤WMI.Cost.workEvents R.steps.scale R.paths.paths := by
    unfold WMI.Cost.workEvents
    positivity
  push_cast
  unfold WMI.Cost.ledger
  exact v.trans ((le_mul_of_one_le_left (by positivity) sz).trans (le_add_of_nonneg_right (mul_nonneg nonneg (by positivity))))

theorem outer_cold_charge (hr : 0<r) (rk : r≤keep.card) :
    (5+initialTicks r keep.card+armFirstTicks B r keep.card+ProfileMirror.ticks B.reserve keep.card)+
      (Rebase.Export.ticks r keep.card+marshalTicks keep.card+2)≤overheadRate B*(r*keep.card) := by
  have K : 0<keep.card := hr.trans_le rk
  have M : 0<r*keep.card := Nat.mul_pos hr K
  have M₁ : B.reserve≤B.reserve*(r*keep.card) := by simpa using Nat.mul_le_mul_left B.reserve M
  have C := (arm_charge B hr rk).1
  have S := seam_ticks (keep:=keep) hr
  have rk' : r≤r*keep.card := by simpa using Nat.mul_le_mul_left r K
  have k' : keep.card≤r*keep.card := by simpa using Nat.mul_le_mul_right keep.card hr
  have F := Nat.mul_le_mul_left 420 (show r*(keep.card+r)≤2*(r*keep.card) by
    rw [Nat.mul_add,show 2*(r*keep.card)=r*keep.card+r*keep.card by ring]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left r rk) _)
  rw [←Nat.mul_assoc] at F
  unfold Rebase.Export.ticks overheadRate ProfileMirror.ticks
  simp only [Nat.add_mul]
  omega

theorem outer_warm_charge (hr : 0<r) (rk : r≤keep.card) :
    (6+(Reset.clocks r keep.card-1)+armWarmTicks B r keep.card+ProfileMirror.ticks B.reserve keep.card)+
      (Rebase.Export.ticks r keep.card+marshalTicks keep.card+2)≤overheadRate B*(r*keep.card) := by
  have K : 0<keep.card := hr.trans_le rk
  have M : 0<r*keep.card := Nat.mul_pos hr K
  have M₁ : B.reserve≤B.reserve*(r*keep.card) := by
    simpa using Nat.mul_le_mul_left B.reserve (Nat.mul_pos hr K)
  have C := (arm_charge B hr rk).2
  have rk' : r≤r*keep.card := by simpa using Nat.mul_le_mul_left r K
  have k' : keep.card≤r*keep.card := by simpa using Nat.mul_le_mul_right keep.card hr
  unfold Rebase.Export.ticks Reset.clocks marshalTicks overheadRate ProfileMirror.ticks
  simp only [Nat.add_mul]
  omega

end
end WMI.Cost.WideOuter.Reduced.Lifecycle
