import WMI.PivotTwinDualLayout
import WMI.PivotTwinQueue

/-! A paid change of one live GX bank with its reverse numeric image. -/
namespace WMI.PivotCache.TwinDual
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose WMI.Cost
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] {b q r n H g h : ℕ}
  {s t : State b} {e : F ≃ Fin q} {B : Book F r n} {η : ℝ}
  {P : Engines e η g h} {hb : 2^H≤b} {Z : Layout r n} {x : Bool}

def Own (P : Engines e η g h) (Z : Layout r n) (H : ℕ) (x : Bool) (a : ℕ) :=
  (SlotsInit.index x r n≤a ∧ a<SlotsInit.inv x r n+cols r n) ∨
  (start g h n x≤a ∧ a<bankEnd P r n H x) ∨
  ((Z.data x).scan≤a ∧ a<endReverse (Z.data x) q H) ∨
  (SlotsInit.stop r n≤a ∧ a<start g h n false)

theorem Room.one_mem (R : Room P Z H b) (I : One e B s Z g h H hb x)
    (same : ∀ a : Word b, Own P Z H x a.val → t.mem a=s.mem a) :
    One e B t Z g h H hb x := by
  have rFit := R.fit
  have nFit := R.bankStop x
  have pc := R.mapHi x
  have r₀ := R.revStop x
  have s₀ := R.u_end x
  have s₁ := R.base_end x
  have uLo := R.pack x
  have bLo := R.ut x
  have mem (a : Word b) (l : SlotsInit.stop r n≤a.val) (h : a.val<start g h n false) :
      t.mem a=s.mem a := same a (Or.inr (Or.inr (Or.inr ⟨l,h⟩)))
  have lim := I.packed
  have count : (B.cache x).history.length≤r+1 := by
    obtain ⟨_,live,_,_⟩ := lim
    simpa [CrossBlock.permute_length] using live.count
  have activeEnd : (Z.data x).u+(CrossBlock.permute (Z.data x).perm (B.cache x)).history.length*
      Rows.stride r q (2^H)≤endReverse (Z.data x) q H := by
    rw [CrossBlock.permute_length]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _).trans s₀
  have newL : Labels.Image t (SlotsInit.index x r n) (SlotsInit.inv x r n) (B.layout x).labels := by
    have hi : SlotsInit.inv x r n+cols r n≤2^b := I.labels.bound.hi
    have low := I.labels.bound.lo
    refine ⟨I.labels.bound,?_,?_⟩
    · intro a
      have atL := Labels.slot_lt a
      have addr := word_exact (b:=b) (show SlotsInit.index x r n+Labels.slot a<2^b by omega)
      rw [same _ (Or.inl ⟨by rw [addr];omega,by rw [addr];omega⟩)]
      exact I.labels.fwd a
    · intro a
      have atL := ((B.layout x).labels a).isLt
      have addr := word_exact (b:=b) (show SlotsInit.inv x r n+((B.layout x).labels a).val<2^b by omega)
      rw [same _ (Or.inl ⟨by rw [addr];omega,by rw [addr];omega⟩)]
      exact I.labels.inv a
  refine ⟨I.packed.frame ?_,ReverseMove.u_keep I.u (activeEnd.trans (r₀.trans rFit)) ?_,
    CrossBlock.BaseTranspose.keep I.base (s₁.trans (r₀.trans rFit)) ?_,newL,I.pos.frame ?_,
    I.append.keep ?_ ?_,I.refresh.keep ?_ ?_,I.eval⟩
  · intro z lo hi
    exact same z (Or.inr (Or.inl ⟨lo,hi.trans_le (Nat.le_add_right _ _)⟩))
  · intro z lo hi
    apply same z (Or.inr (Or.inr (Or.inl ⟨by omega,hi.trans_le activeEnd⟩)))
  · intro z lo hi
    exact same z (Or.inr (Or.inr (Or.inl ⟨by omega,hi.trans_le s₁⟩)))
  · intro z lo hi; exact mem z ((R.mapLow x).trans lo) (hi.trans_le pc)
  · intro z lo hi; exact mem z (by have := R.metaLow x;omega) (hi.trans_le (by have := R.metaHi x;omega))
  · exact (show (Z.data x).headerAddr+22≤start g h n false by have := R.metaHi x;omega).trans
      (((R.start_le x).trans (R.bankOrder x)).trans (nFit.trans rFit))
  · exact (R.metaHi x).trans (((R.start_le x).trans (R.bankOrder x)).trans (nFit.trans rFit))
  · intro z lo hi; exact mem z (by have := R.metaLow x;omega) (hi.trans_le (R.metaHi x))

theorem Room.other_mem (R : Room P Z H b) {y : Bool} (ne : y≠x)
    (fr : Protected P Z H x s t) (a : Word b) (ha : Own P Z H y a.val) : t.mem a=s.mem a := by
  have lab := (SlotsInit.bounds x r n).2
  have other := (SlotsInit.bounds y r n).2
  have hdr := R.old.low x
  change SlotsInit.stop r n≤start g h n x at hdr
  rcases ha with ha|ha|ha|ha
  · have low : a.val<SlotsInit.stop r n := by have := ha.2; unfold SlotsInit.inv at this;omega
    exact fr a (labelsApart ne ha.1 ha.2) (Or.inl (low.trans_le hdr))
      (Or.inl (low.trans_le ((R.old.low false).trans (R.prior x))))
  · have lower : SlotsInit.stop r n≤a.val := (R.old.low y).trans ha.1
    have c : SlotsInit.inv x r n+cols r n≤a.val := by unfold SlotsInit.inv;omega
    exact fr a (Or.inr c) (R.primalApart ne ha.1 ha.2)
      (Or.inl (ha.2.trans_le (R.bank_before_reverse y x)))
  · have lower : SlotsInit.stop r n≤a.val :=
      (R.old.low false).trans ((R.prior y).trans ha.1)
    have c : SlotsInit.inv x r n+cols r n≤a.val := by unfold SlotsInit.inv;omega
    exact fr a (Or.inr c) (Or.inr ((R.bank_before_reverse x y).trans ha.1)) (R.reverseApart ne ha.1 ha.2)
  · exact protected_meta R fr a ha.1 ha.2

theorem Room.reverseRoom (R : Room P Z H b) {k : ℕ} (hk : k≤r) :
    ReverseU.Room b q r (2^H) (Bank.raw (side g h x) n) (Z.data x).scan (Z.data x).u k := by
  have fit := R.rfit
  have low := R.ts x
  have raw := R.u_end x
  have h := Nat.mul_le_mul_right (Rows.stride r q (2^H)) (Nat.succ_le_succ hk)
  simp only [Nat.succ_eq_add_one] at h
  have r₀ := (R.revStop x).trans R.fit
  refine ⟨R.qfit,by omega,(Nat.succ_le_succ hk).trans_lt fit,?_,R.pack x,by omega,hk⟩
  unfold bankTop Bank.top Start.offset Start.scratch Start.address Start.right Mirror.head at low
  omega

theorem Room.shield (R : Room P Z H b) (fr : ReverseEager.Frame s t (side g h x) n q r
      (cols r n) H (SlotsInit.index x r n) (SlotsInit.inv x r n)
      (Z.data x).scan (Z.data x).u (B.cache x).history.length (Z.data x).base (Z.data x).tile (P.lease x))
    (count : (B.cache x).history.length≤r) : Protected P Z H x s t := by
  intro a l p h
  have u := R.u_end x
  have lab := R.bankOrder x
  have pad := R.pack x
  have low := R.temp x
  have above := R.ut x
  have bEnd : Planes.endDst (Z.data x).base q H r (cols r n) ≤ endReverse (Z.data x) q H :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have tEnd : (Z.data x).tile+2^H≤endReverse (Z.data x) q H :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have sEnd : (Z.data x).scan+r≤endReverse (Z.data x) q H := le_max_left _ _
  have uSmall := (Nat.mul_le_mul_right (Rows.stride r q (2^H)) (Nat.succ_le_succ count))
  simp only [Nat.succ_eq_add_one] at uSmall
  exact fr a l p (h.imp id (fun h=>sEnd.trans h))
    (h.imp (fun h=>by omega) (fun h=>by omega))
    (h.imp (fun h=>by omega) (fun h=>bEnd.trans h))
    (h.imp (fun h=>h.trans_le low) (fun h=>tEnd.trans h))

def moveCmd (P : Engines e η g h) (x : Bool) := ReverseEager.code e (P.cmd x) (side g h x)

def changeBill (_P : Engines e η g h) (Z : Layout r n) (H : ℕ) (x : Bool)
    (B : Book F r n) (j : Fin (n+r)) := Bank.reverseBill q (side g h x) r (B.cache x).history.length
      (cols r n) (2^H) ((B.layout x).free j).val (((Z.data x).perm.symm) ((B.layout x).free j)).val+8

theorem change_exec {i : Fin r} {j : Fin (n+r)}
    (I : Present P Z B s H hb) (width : P.Fits n b) (sl : B.slack)
    (A : Labels.Args s (SlotsInit.index x r n) (SlotsInit.inv x r n) i j)
    (mapP : s.reg 99=word b (Z.data x).map) (metaP : s.reg 211=word b (Z.data x).headerAddr)
    (text : (moveCmd P x).span<2^b) :
    ∃ t k, Exec (moveCmd P x) s (changeBill P Z H x B j+k) t ∧
      ReverseEager.Receipt q (side g h x) r (cols r n) H (B.cache x).history.length (P.D x) η k ∧
      Present P Z (B.advance x i j) t H hb ∧ (B.advance x i j).slack ∧
      Protected P Z H x s t ∧ Bank.Controls s t := by
  let S := Z.data x
  have R := I.room
  have hx := I.one x
  have hr := R.old.pos
  have hn := R.old.rank
  have low := (SlotsInit.bounds x r n).2
  have ilo : SlotsInit.inv x r n+cols r n≤S.map := by
    have := R.mapLow x
    unfold SlotsInit.inv
    unfold S
    omega
  have ihi := (R.mapHi x).trans (R.start_le x)
  have ml : SlotsInit.inv x r n+cols r n≤S.headerAddr := by
    have := R.metaLow x
    unfold SlotsInit.inv S
    omega
  have mh := (R.metaHi x).trans (R.start_le x)
  have cap : (B.cache x).history.length≤r := PackedCommit.count_le (sl x)
  have nonzero : 1<SlotsInit.index x r n := R.old.header.trans_le (SlotsInit.bounds x r n).1
  have baseFit := (R.base_end x).trans ((R.revStop x).trans R.fit)
  obtain ⟨t,k,go,_,rec,native,reverseU,reverseBase,labels,map',ev,cap',hd,ctr,md,rf,_,fr⟩ :=
    ReverseEager.exec (P.keep x) (P.pass x) (R.planes x) hx.packed I.cols (sl x) A hx.labels hx.pos mapP ilo ihi
      nonzero hx.eval hx.append hx.refresh metaP ⟨Or.inr ml,mh⟩ (R.reverseRoom cap)
      (R.ts x) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ cap)) _) (R.ut x))
      baseFit (R.tm x) hx.u hx.base (width x) hr (by omega) (Twin.size _ _ hr hn) R.width (R.ts' x) text
  have stable : Protected P Z H x s t := R.shield fr cap
  have proofExec : Exec (moveCmd P x) s (changeBill P Z H x B j+k) t := by
    unfold changeBill
    rwa [Nat.add_assoc]
  have cacheOwn : (B.advance x i j).cache x=
      Bank.afterLimit ((B.cache x).push ((B.cache x).prepare i ((B.layout x).free j))) := by
    rw [Book.advance,Book.limit_count]
    simp [Book.exchange,Book.put]
  have which : One e (B.advance x i j) t Z g h H hb x := by
    constructor
    · rw [cacheOwn]; exact native
    · rw [cacheOwn]; exact reverseU
    · rw [cacheOwn]; exact reverseBase
    · rw [Book.takes]; exact labels
    · exact map'
    · exact md
    · exact rf
    · rw [cacheOwn,Book.takes];exact ev
  have zero : (word b 0).val=0 := by simp [word_val]
  have x₀ : t.mem (word b 0)=word b r := by
    have root := R.old.header
    have lab := (SlotsInit.bounds x r n).1
    have i := R.old.low x
    have other := R.old.low false
    rw [stable _ (Or.inl (by rw [zero];omega)) (Or.inl (by rw [zero];unfold start;omega))
      (Or.inl (by rw [zero];have s := R.prior x;unfold start at s;omega))]
    exact I.rows
  have keys : metaImage Z t := by
    intro y
    have room := R.keyhigh
    have fit := room.trans (((R.bankOrder false).trans (R.bankStop false)).trans R.fit)
    have e₀ : (word b (Z.keys+(if y then 2 else 0))).val=Z.keys+(if y then 2 else 0) := by
      apply word_exact
      cases y <;> simp at * <;> omega
    have e₁ : (word b (Z.keys+(if y then 2 else 0)+1)).val=Z.keys+(if y then 2 else 0)+1 := by
      apply word_exact
      cases y <;> simp at * <;> omega
    refine ⟨?_,?_⟩
    · rw [protected_meta R stable _ (by rw [e₀];have := R.keylow;omega)
        (by rw [e₀]; cases y <;> simp <;> omega)]
      exact (I.keys y).1
    · rw [protected_meta R stable _ (by rw [e₁];have := R.keylow;omega)
        (by rw [e₁]; cases y <;> simp <;> omega)]
      exact (I.keys y).2
  refine ⟨t,k,proofExec,rec,⟨R,x₀,hd,keys,?_⟩,?_,stable,ctr⟩
  · intro y
    by_cases eq : y=x
    · subst y;exact which
    · have oth := R.one_mem (I.one y) (R.other_mem eq stable)
      have ec := Book.untouched B eq i j
      have el := Book.stays B eq i j
      exact ⟨by rw [ec];exact oth.packed,by rw [ec];exact oth.u,by rw [ec];exact oth.base,
        by rw [el];exact oth.labels,oth.pos,oth.append,oth.refresh,by rw [ec,el];exact oth.eval⟩
  · intro y
    by_cases eq : y=x
    · subst y;rw [cacheOwn];exact cap'
    · rw [Book.untouched B eq i j];exact sl y

end WMI.PivotCache.TwinDual
