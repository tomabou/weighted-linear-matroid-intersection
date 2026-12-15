import WMI.CostReducedWarmPins

/-! Full compact numerical successor bank, preserving the actual digit
counter and the caller's original high profile pointers. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.PivotCache WMI.Packed
open WMI.PivotCache.TwinDual
noncomputable section
variable {F : Type} [Field F] {q : ℕ} {η : ℝ}

theorem armWarm_pinned (e : F ≃ Fin q) (g h : ℕ) :
    ∃ cw, ∀ {b r n d j} {a : Problem F r n} {keep : Finset (Fin n)}
      (lab : Fin keep.card ≃ Kept keep) (P : Twin.Engines e η g h)
      (m : Current a keep d (j+1)) (s : State b) (hb : 1≤b) (B : Twin.Book F r keep.card)
      (perm : Bool→Fin (Seed.cols r keep.card) ≃ Fin (Seed.cols r keep.card)),
      Present P (Cold.Enter.layout P r keep.card 0 perm) B s 0 hb →
      Room P (Cold.Enter.layout P r keep.card 0 (identityOrder r keep.card)) 0 b →
      (∀ x, Rebase.Seeded (B.cache x) (compactDictionary (Wide.next m) lab x)) →
      wordBits cw keep.card≤b → SlotsInit.stop r keep.card<2^b →
      keep.card+2<2^b → q≤b → 1<b → (Cold.Enter.code P).span<2^b →
      ∃ t cnt, Exec (armWarm P) s cnt t ∧ cnt≤armWarmTicks P r keep.card ∧
        Present P (Cold.Enter.layout P r keep.card 0 (identityOrder r keep.card))
          (compactBook (Wide.next m) lab) t 0 hb ∧
        (∀ w : Word b, w.val<Seed.first r keep.card ∨
          stop (Cold.Enter.layout P r keep.card 0 (identityOrder r keep.card)) q 0≤w.val → t.mem w=s.mem w) ∧
        (t.reg 190=s.reg 190 ∧ t.reg 191=s.reg 191 ∧ t.reg 192=s.reg 192) := by
  obtain ⟨cw,run⟩ := compactPlanes (η:=η) e g h
  refine ⟨cw,?_⟩
  intro b r n d j a keep lab P m s hb B perm H Room c width fit h₂ hq hb' text
  obtain ⟨v,A,V⟩ := ExportGrid.pair_exec H
  have le : Seed.first r keep.card≤Seed.limit r keep.card := by unfold Seed.limit Seed.second;omega
  have low : Seed.limit r keep.card≤SlotsInit.stop r keep.card := Nat.le_add_right _ _
  have one : 1<Seed.first r keep.card := by unfold Seed.first Slots.base Cold.scratch Cold.right Cold.left;omega
  have h₀ : v.mem (word b 0)=word b r := (V.frame _ (.inl ((Nat.mod_le _ _).trans_lt (by omega)))).trans H.rows
  have h₁ : Bank.Header v keep.card := (V.frame _ (.inl ((Nat.mod_le _ _).trans_lt one))).trans H.cols
  have maps (x : Bool) : Labels.Image v (SlotsInit.index x r keep.card)
      (SlotsInit.inv x r keep.card) (B.layout x).labels := by
    exact Twin.tag_frame (H.one x).labels (fun z l _ =>
      V.frame _ (.inr ((Nat.le_add_right _ _).trans l)))
  obtain ⟨w,E,Z,M,p1⟩ := run P v B hb width Room h₀ h₁ h₂
    (fun x=>by rw [(c x).1];rfl) (fun x=>(H.one x).eval) maps V.read
  obtain ⟨y,l,D,L,I,N⟩ := planeRebase_exec Z Room c hq hb' fit
  obtain ⟨f,k,J,K,G,O,Q,F,p2⟩ := dual_bare I Room
  obtain ⟨t,p,S,C,Y,YF,p3⟩ := guardedEntry_exec G (fun _=>rfl) O Q text
  have expPin (x : Reg) (k : x=190 ∨ x=191 ∨ x=192) : v.reg x=s.reg x :=
    Rows.saved A x (by rw [ExportGrid.pair,Rows.saves,export_saved _ _ _ _ k,export_saved _ _ _ _ k];rfl)
  have rebase (x : Reg) (k : x=190 ∨ x=191 ∨ x=192) : y.reg x=w.reg x :=
    Rows.saved D x (by
      rw [planeRebase,Rows.saves,Rows.saves,rebase_saved _ _ k,rebase_saved _ _ k]
      rcases k with rfl|rfl|rfl <;> rfl)
  refine ⟨t,_,.seq A (.seq E (.seq D (.seq J S))),by unfold armWarmTicks;omega,Y,?_,?_,?_,?_⟩
  · intro z hz
    have bareLo := Room.old.low false
    change SlotsInit.stop r keep.card≤Bank.ptr g keep.card at bareLo
    have bareHi := (Room.bankOrder false).trans (Room.bankStop false)
    have high : PackedBank.ceiling (Bank.ptr h keep.card) q r keep.card 1≤
        stop (Cold.Enter.layout P r keep.card 0 (identityOrder r keep.card)) q 0 :=
      (Nat.le_add_right _ _).trans (Room.bankStop true)
    have last : Seed.limit r keep.card≤stop (Cold.Enter.layout P r keep.card 0 (identityOrder r keep.card)) q 0 :=
      low.trans (bareLo.trans bareHi)
    exact (YF _ (hz.imp (fun a=>a.trans_le (le.trans low)) id)).trans
      ((F _ (hz.imp (fun a=>a.trans_le (le.trans low)) (fun a=>bareHi.trans a))).trans
      ((N _ (hz.imp (fun a=>a.trans_le le) (fun a=>high.trans a))).trans
      ((M _ (hz.imp (fun a=>a.trans_le (le.trans (low.trans bareLo))) (fun a=>high.trans a))).trans
        (V.frame _ (hz.imp id (fun a=>last.trans a))))))

  · exact p3.1.trans (p2.1.trans ((rebase _ (by simp)).trans (p1.1.trans (expPin _ (by simp)))))
  · exact p3.2.1.trans (p2.2.1.trans ((rebase _ (by simp)).trans (p1.2.1.trans (expPin _ (by simp)))))
  · exact p3.2.2.trans (p2.2.2.trans ((rebase _ (by simp)).trans (p1.2.2.trans (expPin _ (by simp)))))

end
end WMI.Cost.WideOuter.Reduced
