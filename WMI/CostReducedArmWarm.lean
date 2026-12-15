import WMI.CostReducedExportPair
import WMI.CostReducedPlaneRebase
import WMI.CostReducedGuardedEntry

/-! The actual numerical half of a compact inter-digit transition:
undo the two frozen storage permutations, repack the carried closing
matrices, reset only the fresh singleton planes, and enter the next
scalar-width paired dual cache. Signed scalar Reset is separate. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.PivotCache WMI.Packed
open WMI.PivotCache.TwinDual
noncomputable section

variable {F : Type} [Field F] {q b r n g h d i : ℕ} {a : Problem F r n}
variable {s : State b} {e : F ≃ Fin q} {η : ℝ}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}

def armWarm (P : Twin.Engines e η g h) : Cmd :=
  .seq (ExportGrid.pair q g h) (.seq (planeSetup e g h) (.seq (planeRebase e g h)
    (.seq dualSetup (guardedEntry P))))
def armWarmTicks (P : Twin.Engines e η g h) (r k : ℕ) :=
  ExportGrid.fee q g r k false+ExportGrid.fee q h r k true+planeTicks q r k g h+
    (Rebase.cost q g h+4)*(r*k)+(96+12*Seed.cols r k)+
    Cold.Meta.ticks g h (PlaceFixed.edge P)+Cold.fee q r k 0 g h 8+1

theorem armWarm_exec (e : F ≃ Fin q) (g h : ℕ) :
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
          stop (Cold.Enter.layout P r keep.card 0 (identityOrder r keep.card)) q 0≤w.val → t.mem w=s.mem w) := by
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
  obtain ⟨w,E,Z,M,_⟩ := run P v B hb width Room h₀ h₁ h₂
    (fun x=>by rw [(c x).1];rfl) (fun x=>(H.one x).eval) maps V.read
  obtain ⟨y,l,D,L,I,N⟩ := planeRebase_exec Z Room c hq hb' fit
  obtain ⟨f,k,J,K,G,O,Q,F,_⟩ := dual_bare I Room
  obtain ⟨t,p,S,C,Y,YF,_⟩ := guardedEntry_exec G (fun _=>rfl) O Q text
  refine ⟨t,_,.seq A (.seq E (.seq D (.seq J S))),by unfold armWarmTicks;omega,Y,?_⟩
  intro z hz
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

end
end WMI.Cost.WideOuter.Reduced
