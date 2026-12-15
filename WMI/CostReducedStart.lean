import WMI.CostReducedArmed
import WMI.CostReducedLifecycle

/-! Both actual compact startup alternatives enter the same signed GX
stage interface. The active digest and fixed counts remain tied to the
selected, original wide profile. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
noncomputable section

variable {F : Type} [Field F] {q : ℕ} {e : F ≃ Fin q} {η : ℝ}

theorem cold_start (e : F ≃ Fin q) (g h : ℕ) :
    ∃ cw, ∀ {b r n d cut P G} {a : Problem F r n} {keep : Finset (Fin n)}
      {lab : Fin keep.card ≃ Kept keep} (B : Twin.Engines e η g h)
      (ha : a.admissible d) (s : State b) (hb : 1<b), wordBits cw keep.card≤b →
      Room B (Cold.Enter.layout B r keep.card 0 (identityOrder r keep.card)) 0 b →
      r≤keep.card → keep.card<n → q≤2^b → (Cold.Enter.code B).span<2^b →
      SlotsInit.stop r keep.card<2^b → keep.card+2<2^b →
      scratch r keep.card+keep.card+r≤scratch r n → Slots.base r keep.card+10*r≤P →
      stop (Cold.Enter.layout B r keep.card 0 (identityOrder r keep.card)) q 0≤P →
      2*First.top r n d+1<2^b → (s.reg 210).val=(First.top r n d).log2 →
      Located.Image s e a d P G lab →
      ∃ t cnt, Exec (startup B) s cnt t ∧ cnt≤5+initialTicks r keep.card+armFirstTicks B r keep.card ∧
        Armed (a:=a) (d:=d) B t (by omega) (firstScale a d keep ha) P lab cut ∧ t.reg 190=s.reg 190 := by
  obtain ⟨cw,go⟩ := armFirst_exec (η:=η) e g h
  refine ⟨cw,?_⟩
  intro b r n d cut P G a keep lab B ha s hb width R rk small field text maps kFit low sep last top digit I
  obtain ⟨test,I',reg,old⟩ := selector_cold I small
  have hfit : Slots.base r keep.card+10*r<2^b := by unfold SlotsInit.stop Seed.limit Seed.second Seed.first at maps;omega
  obtain ⟨u,boot,F,profile,pass⟩ := first_from_located I' ha low sep hfit hb field top (by rw [reg];exact digit)
  obtain ⟨t,j,E,J,N,frame,regs⟩ := go B ha u (by omega) R rk width maps kFit field text F
  have proto : Profile t P lab :=
    profile.preserve last regs.2.1 (fun v h=>frame _ (.inr h))
  have keys := first_keys (cut:=cut) ha F
  have wt (x : Kept keep ⊕ Fin r) : u.mem (word b ((First.layout r keep.card).wt+number lab x))=
      Signed.enc b ((firstScale a d keep ha).w x) := by
    have W := first_weights ha F (cut:=cut) x
    rw [compact_tag] at W
    exact W
  refine ⟨t,4+(1+(initialTicks r keep.card+j)),?_,by omega,?_,regs.1.trans (pass.trans old)⟩
  · exact .seq (block_exec _ _) (.no test (.seq boot E))
  · exact armed_low proto F.raw.input N keys wt (fun v h=>frame _ (.inl h))

theorem warm_start (e : F ≃ Fin q) (g h : ℕ) :
    ∃ cw, ∀ {b r n d i cut P} {a : Problem F r n} {keep : Finset (Fin n)}
      {lab : Fin keep.card ≃ Kept keep} (B : Twin.Engines e η g h)
      (m : Current a keep d (i+1)) (s : State b) (hb : 1<b),
      (Z : Twin.Book F r keep.card) → (perm : Bool→Fin (Seed.cols r keep.card) ≃ Fin (Seed.cols r keep.card)) →
      wordBits cw keep.card≤b → Room B (Cold.Enter.layout B r keep.card 0 (identityOrder r keep.card)) 0 b →
      Present B (Cold.Enter.layout B r keep.card 0 perm) Z s 0 (by omega) →
      (∀ x, Rebase.Seeded (Z.cache x) (compactDictionary (Wide.next m) lab x)) →
      q≤b → (Cold.Enter.code B).span<2^b → SlotsInit.stop r keep.card<2^b → keep.card+2<2^b →
      stop (Cold.Enter.layout B r keep.card 0 (identityOrder r keep.card)) q 0≤P →
      Slots.base r keep.card+10*r≤P → Profile s P lab → Resident s e lab m →
      ∃ t cnt, Exec (startup B) s cnt t ∧ cnt≤6+(Reset.clocks r keep.card-1)+armWarmTicks B r keep.card ∧
        Armed (a:=a) (d:=d) B t (by omega) (Wide.next m) P lab cut ∧ t.reg 190=s.reg 190 := by
  obtain ⟨cw,go⟩ := armWarm_pinned (η:=η) e g h
  refine ⟨cw,?_⟩
  intro b r n d i cut P a keep lab B m s hb Z perm width R H se field text slots kFit last sep profile input
  have test := selector_warm hb profile input.input.h₁
  let z := execute selector s
  have Holder : Present B (Cold.Enter.layout B r keep.card 0 perm) Z z 0 (by omega) :=
    ⟨H.room,H.rows,H.cols,H.keys,fun x=>H.room.one_mem (H.one x) (fun _ _=>rfl)⟩
  let D : Prepared z e a d lab := ⟨input.input.h₀,input.input.h₁,input.input.objective,input.input.dummy,
    input.input.left,input.input.right⟩
  have I : Resident z e lab m := ⟨D,input.digit,input.bits,input.bit,input.space,input.weight,input.matched,input.lp,
    input.rp,input.lhs,input.rhs,input.fitW,input.fitL,input.fitR⟩
  have G : Profile z P lab := ⟨profile.load,profile.count,profile.labels,profile.fit⟩
  obtain ⟨v,S,F,prof,vreg⟩ := next_from_resident I G sep
  obtain ⟨t,j,E,J,N,frame,regs⟩ := go lab B m v (by omega) Z perm (afterReset Holder F) R se
    width slots kFit field hb text
  have proto : Profile t P lab :=
    prof.preserve last regs.2.1 (fun v h=>frame _ (.inr h))
  have wt (x : Kept keep ⊕ Fin r) : v.mem (word b ((First.layout r keep.card).wt+number lab x))=
      Signed.enc b ((Wide.next m).w x) := by
    have W := next_weights F (cut:=cut) x
    rw [compact_tag] at W
    exact W
  refine ⟨t,4+((1+((Reset.clocks r keep.card-1)+j))+1),?_,by omega,?_,regs.1.trans vreg⟩
  · exact .seq (block_exec _ _) (.yes test (.seq S E))
  · exact armed_low proto F.input N (next_keys F) wt (fun v h=>frame _ (.inl h))

end
end WMI.Cost.WideOuter.Reduced.Lifecycle
