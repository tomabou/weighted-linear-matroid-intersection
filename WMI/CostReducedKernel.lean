import WMI.CostReducedFinishClosed

/-! The compact Enough.Kernel is the actual startup/Stage-loop/terminal
sequence. The single explicit implementation boundary is Inner: its
same real clocked trace must deliver a completed packed GX journey. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net.Priority WMI.PivotCache.TwinDual
noncomputable section

variable {F : Type} [Field F]
local instance decEqKernel : DecidableEq F := Classical.decEq F
variable {q b r n d g h cw cv i P cut : ℕ} {a : Problem F r n}
variable {s t : State b} {e : F ≃ Fin q} {η ρ rate : ℝ}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {B : Twin.Engines e η g h} {m : Current a keep d (i+1)}
variable {hb : 1<b} {ha : a.admissible d} {code : Cmd}

theorem step_armed (S : Inner B a d b cut code hb ρ rate)
    (R : RoomOf B a b cw cv keep (ProfileMirror.addr B keep.card))
    (R₁ : Rebase.Range r n d b) (H : Budget m)
    (toll : ℕ) (E : Exec (startCode B) s toll t)
    (T : Armed (a:=a) (d:=d) B t (by omega) (Wide.next m) (ProfileMirror.addr B keep.card) lab cut)
    (counter : (t.reg 190).val=i)
    (fees : toll+(Rebase.Export.ticks r keep.card+marshalTicks keep.card+2)≤overheadRate B*(r*keep.card))
    (hρ : 0≤ρ) :
    ∃ v j, ∃ R' : Wide.Round m, Exec (scaleCode B code) s j v ∧
      (v.reg 190).val=i ∧ Ready B ha cw cv hb keep lab R'.finish v ∧
      (j:ℝ)≤(rate+overheadRate B)*WMI.Cost.ledger R'.buffers ((r:ℝ)^ρ) := by
  obtain ⟨u,j,A,out,full,tape,E',paid,trace,⟨X⟩⟩ := S.run R.small H T counter
  obtain ⟨v,k,E'',bound,digit,ready⟩ := finish_closed (ha:=ha) R R₁ (H.advance R.rank trace.1 full) X counter
  have model := close_is_round A trace
  have θ : (toll:ℝ)+(k:ℝ)≤(overheadRate B:ℝ)*((r*keep.card:ℕ):ℝ) := by
    exact_mod_cast (show toll+k≤overheadRate B*(r*keep.card) from
      (Nat.add_le_add_left bound toll).trans fees)
  have φ := mul_le_mul_of_nonneg_left (cost_floor A hρ)
    (show 0≤(overheadRate B:ℝ) from Nat.cast_nonneg _)
  refine ⟨v,toll+(j+k),A,.seq E (.seq E' E''),digit,model.symm ▸ ready,?_⟩
  push_cast
  rw [add_mul]
  linarith only [paid,θ,φ]

theorem bank_tick {U : Twin.Book F r keep.card} {perm}
    (H : Present B (Cold.Enter.layout B r keep.card 0 perm) U s 0 (by omega : 1≤b)) :
    Present B (Cold.Enter.layout B r keep.card 0 perm) U (execute Counter.tick s) 0 (by omega : 1≤b) :=
  ⟨H.room,H.rows,H.cols,H.keys,fun x=>H.room.one_mem (H.one x) (fun _ _=>rfl)⟩

theorem compact_kernel (e : F ≃ Fin q) (g h : ℕ) :
    ∃ cw cv, ∀ {b r n d cut} {a : Problem F r n} (B : Twin.Engines e η g h)
      (ha : a.admissible d) (hb : 1<b) (_qfit : q≤b) (_range : Rebase.Range r n d b)
      (ρ rate : ℝ) (_hρ : 0≤ρ) (code : Cmd) (_S : Inner B a d b cut code hb ρ rate),
      (∀ {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep} {P G : ℕ} {s : State b},
        r≤keep.card → Located.Image s e a d P G lab →
          RoomOf B a b cw cv keep P ∧ B.cell keep.card≤P) →
      Nonempty (Enough.Kernel e ha b (scaleCode B code) ρ (rate+overheadRate B)) := by
  obtain ⟨cw,C⟩ := cold_start (η:=η) e g h
  obtain ⟨cv,W⟩ := warm_start (η:=η) e g h
  refine ⟨cw,cv,?_⟩
  intro b r n d cut a B ha hb qfit range ρ rate hρ code S config
  have top := range.top
  have words : q≤2^b := qfit.trans Nat.lt_two_pow_self.le
  refine ⟨⟨Ready B ha cw cv hb,?_,?_,?_⟩⟩
  · intro keep lab P G s hk I cnt
    obtain ⟨R,pos⟩ := config hk I
    exact .cold R pos I
  · intro keep lab i m s U count
    cases U with
    | cold R pos I =>
      have count' : (s.reg 190).val=(First.top r n d).log2+1 := count
      have K := Counter.step (s:=s) (i:=(First.top r n d).log2) count'
      obtain ⟨t,k,E,fee,T,cnt⟩ := C (cut:=cut) B ha (execute Counter.tick s) hb R.cw R.dual R.enough R.smaller words
        R.text R.slots R.count R.input R.layout R.pinned top K.2.1 I.tick
      obtain ⟨u,j,E',fee',A,counts⟩ := mirror_armed (hb:=hb) T R.cell (.inr pos)
      have clk : (u.reg 190).val=(First.top r n d).log2 :=
        (congrArg Fin.val (counts.trans cnt)).trans K.1
      exact step_armed (ha:=ha) S R.mirror range (Budget.seed ha) (k+j) (.seq E E') A clk
        ((Nat.add_le_add_right (Nat.add_le_add fee fee') _).trans (outer_cold_charge R.rank R.enough)) hρ
    | warm R J =>
      obtain ⟨I⟩ := J
      let v := execute Counter.tick s
      have profile : Profile v _ lab := ⟨I.profile.load,I.profile.count,I.profile.labels,I.profile.fit⟩
      obtain ⟨t,k,E,fee,T,cnt⟩ := W (cut:=cut) B m v hb I.book I.perm R.cv R.dual (bank_tick (hb:=hb) I.banks) I.seeded
        qfit R.text R.slots R.count R.pinned R.layout profile I.resident
      obtain ⟨u,j,E',fee',A,counts⟩ := mirror_armed (hb:=hb) T R.cell (.inl rfl)
      have clk : (u.reg 190).val=i :=
        (congrArg Fin.val (counts.trans cnt)).trans (Counter.step (s:=s) count).1
      exact step_armed (ha:=ha) S R range I.budget (k+j) (.seq E E') A clk
        ((Nat.add_le_add_right (Nat.add_le_add fee fee') _).trans (outer_warm_charge R.rank R.enough)) hρ
  · intro keep lab m s U
    cases U with
    | done I room => exact ⟨_,_,I,room⟩

end
end WMI.Cost.WideOuter.Reduced.Lifecycle
