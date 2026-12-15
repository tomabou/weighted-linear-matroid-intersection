import WMI.StepColumnPair

/-! # Pairing the independent side updates
Frame hypotheses are exact disjointness of concrete SRAM ranges, not
callbacks. New Step permutations are given by the two actual first
forward tapes. Only the transposed view remains to be refreshed. -/
namespace WMI.PivotCache.TwinDual.Recode
set_option maxRecDepth 4096
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book)

variable {F : Type} [Field F] {b q r n H g h addr : ℕ} {s t : State b}
  {B : Book F r n} {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h}
  {Z : Layout r n} {hb : 2^H≤b}

def OffSide (Z : Layout r n) (x : Bool) (L : Slabs) (q H g h z : ℕ) : Prop :=
  Off (Z.data x).map ((Z.data x).map+cols r n) z ∧
  Off L.relative (L.relative+cols r n) z ∧
  Off L.packets (L.packets+Rows.parts r (2^H)) z ∧
  Off (ColumnBank.slab (side g h x) n q r (cols r n))
    (ColumnBank.slab (side g h x) n q r (cols r n)+ColumnCommit.words q H r (cols r n)) z ∧
  Off L.tile (L.tile+2^H) z ∧ Off L.trans (Planes.endDst L.trans q H r (cols r n)) z ∧
  Off L.gather (L.gather+cols r n*(Rows.parts r (2^H)*q)) z ∧
  Off L.dst (Planes.endDst L.dst q H (cols r n) r) z

theorem SideFrame.off {x : Bool} {L : Slabs} (fr : SideFrame Z x L s t q H g h)
    (a : Word b) (h : OffSide Z x L q H g h a.val) : t.mem a=s.mem a := by
  obtain ⟨hm,hu,hp,hs,hw,ha,hc,hd⟩ := h
  exact fr a hm hu hp hs hw ha hc hd

structure PairRoom (Z : Layout r n) (L : Bool→Slabs) (b q H g h addr : ℕ)
    (ord : Bool→Fin (cols r n) ≃ Fin (cols r n)) : Prop where
  sideRoom : ∀ x, SideRoom Z x (L x) b q H g h (ord x)
  keepAbove : ∀ x z, pointer addr true ≤ z → z<pointer addr true+fields.length →
    OffSide Z x (L x) q H g h z
  keepAboveFit : pointer addr true+fields.length≤2^b
  fwdR : ∀ z, (L true).fwd≤z → z<(L true).fwd+cols r n → OffSide Z false (L false) q H g h z
  leftRight : ∀ x z, start g h n (!x)≤z → z<bankTop q r n H g h (!x) →
    OffSide Z x (L x) q H g h z
  oldMap : ∀ x z, (Z.data (!x)).map≤z → z<(Z.data (!x)).map+cols r n →
    OffSide Z x (L x) q H g h z
  low : ∀ x z, z<SlotsInit.stop r n → OffSide Z x (L x) q H g h z
  keyArea : ∀ x z, Z.keys≤z → z<Z.keys+4 → OffSide Z x (L x) q H g h z
  metadata : ∀ x y z, (Z.data y).headerAddr≤z → z<(Z.data y).headerAddr+25 →
    OffSide Z x (L x) q H g h z

private theorem descriptor_keep {x : Bool} {L : Bool→Slabs}
    {ord : Bool→Fin (cols r n) ≃ Fin (cols r n)}
    (R : PairRoom Z L b q H g h addr ord)
    (fr : SideFrame Z x (L x) s t q H g h)
    (des : Descriptor Z (L true) s addr true q H g h) :
    Descriptor Z (L true) t addr true q H g h := by
  obtain ⟨w,arc,a⟩ := des
  exact ⟨w,arc.frame R.keepAboveFit (fun i lo hi => fr.off i (R.keepAbove x _ lo hi)),a⟩

omit [Field F] in
private theorem labels_protect {x y : Bool} {L : Bool→Slabs}
    {ord : Bool→Fin (cols r n) ≃ Fin (cols r n)}
    (R : PairRoom Z L b q H g h addr ord) (fr : SideFrame Z x (L x) s t q H g h)
    (I : Labels.Image s (SlotsInit.index y r n) (SlotsInit.inv y r n) (B.layout y).labels) :
    Labels.Image t (SlotsInit.index y r n) (SlotsInit.inv y r n) (B.layout y).labels := by
  apply PackedPrep.labels_keep (raw:=SlotsInit.stop r n) I
  · have hi := (SlotsInit.bounds y r n).2
    unfold SlotsInit.inv Seed.cols at *
    omega
  · intro a ha
    exact fr.off a (R.low x _ ha)

private theorem append_protect {x y : Bool} {L : Bool→Slabs}
    {ord : Bool→Fin (cols r n) ≃ Fin (cols r n)}
    (R₀ : Room P Z H b) (R : PairRoom Z L b q H g h addr ord)
    (fr : SideFrame Z x (L x) s t q H g h)
    (I : ReverseMove.Header s (Z.data y).headerAddr (Bank.raw (side g h y) n)
      (Z.data y).scan (Z.data y).u r q (2^H)) :
    ReverseMove.Header t (Z.data y).headerAddr (Bank.raw (side g h y) n)
      (Z.data y).scan (Z.data y).u r q (2^H) := by
  have upto := (R₀.metaHi y).trans ((R₀.start_le false).trans ((R₀.bankOrder false).trans
    ((R₀.bankStop false).trans R₀.fit)))
  exact I.keep (fun i lo hi => fr.off i (R.metadata x y _ (by omega) (by omega))) (by omega)

private theorem refresh_protect {x y : Bool} {L : Bool→Slabs}
    {ord : Bool→Fin (cols r n) ≃ Fin (cols r n)}
    (R₀ : Room P Z H b) (R : PairRoom Z L b q H g h addr ord)
    (fr : SideFrame Z x (L x) s t q H g h)
    (I : ReverseEager.Meta s (Z.data y).headerAddr (Z.data y).base (Z.data y).tile H) :
    ReverseEager.Meta t (Z.data y).headerAddr (Z.data y).base (Z.data y).tile H := by
  have upto := (R₀.metaHi y).trans ((R₀.bankOrder false).trans ((R₀.bankStop false).trans R₀.fit))
  exact I.keep upto (fun i lo hi => fr.off i (R.metadata x y _ (by omega) hi))

theorem exec {L : Bool→Slabs} {ord : Bool→Fin (cols r n) ≃ Fin (cols r n)}
    (R : PairRoom Z L b q H g h addr ord)
    (J : s.reg 129=word b addr) (orig : Cold.Primal P Z B s H hb)
    (DS : ∀ x, Descriptor Z (L x) s addr x q H g h)
    (FW : ∀ x, Position.Forward s (L x).fwd (ord x))
    (zero : B.Empty) :
    ∃ t k, Exec (command q) s k t ∧ k≤76+2*ColumnRecode.debit q H r (cols r n) ∧
      Cold.Primal P (withOrder Z ord) B t H hb ∧
      (∀ j : Reg, j=190 ∨ j=191 ∨ j=192 → t.reg j=s.reg j) ∧
      ∀ a : Word b, OffSide Z false (L false) q H g h a.val →
        OffSide Z true (L true) q H g h a.val → t.mem a=s.mem a := by
  let w := execute savePins s
  have J' : w.reg 129=word b addr := J
  have D₀ : Descriptor Z (L false) w addr false q H g h := DS false
  have F₀ : Position.Forward w (L false).fwd (ord false) := FW false
  have O : Cold.Primal P Z B w H hb := orig.keep (fun _ _ => rfl)
  have orig₀ := O.one false
  obtain ⟨v,k,e₀,kb,ip,bk,fr₀⟩ := half_exec J' D₀ (R.sideRoom false) orig₀ F₀ zero
  have Jv := (Rows.saved e₀ 129 (half_saves q false 129 (by decide))).trans J'
  have Dv : Descriptor Z (L true) v addr true q H g h :=
    descriptor_keep R fr₀ (show Descriptor Z (L true) w addr true q H g h from DS true)
  have Fv : Position.Forward v (L true).fwd (ord true) := by
    intro j
    have hh := j.isLt
    have fit := (R.sideRoom true).forward.sourceFit
    have exactAddress := word_exact (b:=b) (show (L true).fwd+j.val<2^b by omega)
    rw [fr₀.off _ (R.fwdR _ (by rw [exactAddress];omega) (by rw [exactAddress];omega))]
    exact FW true j
  have orig₁ : Cold.PrimalSide e Z B v g h H hb true := by
    have A := O.one true
    exact ⟨A.packed.frame (fun a lo hi => fr₀.off a (R.leftRight false _ lo hi)),
      labels_protect R fr₀ A.labels,
      A.pos.frame (fun a lo hi => fr₀.off a (R.oldMap false _ lo hi)),
      append_protect orig.room R fr₀ A.append,refresh_protect orig.room R fr₀ A.refresh,A.eval⟩
  obtain ⟨u,l,e₁,lb,jp,bj,fr₁⟩ := half_exec Jv Dv (R.sideRoom true) orig₁ Fv zero
  let t := execute restorePins u
  have frame (a : Word b) (h₀ : OffSide Z false (L false) q H g h a.val)
      (h₁ : OffSide Z true (L true) q H g h a.val) : t.mem a=s.mem a :=
    (fr₁.off a h₁).trans (fr₀.off a h₀)
  have room := orig.room
  have fit := room.fit
  have lowStop : 1<SlotsInit.stop r n := by
    have hr := room.old.pos
    have hc : 0<Seed.cols r n := by unfold Seed.cols;omega
    unfold SlotsInit.stop Seed.limit Seed.second Seed.first
    omega
  have one : 1<2^b := (show 1≤2^H from Nat.two_pow_pos H).trans_lt (room.hB.trans_lt Nat.lt_two_pow_self)
  have row : t.mem (word b 0)=word b r := by
    have lo : (word b 0).val<SlotsInit.stop r n := by rw [word_exact (by omega)];omega
    exact (frame _ (R.low false _ lo) (R.low true _ lo)).trans orig.rows
  have col : Bank.Header t n := by
    have lo : (word b 1).val<SlotsInit.stop r n := by rw [word_exact one];exact lowStop
    exact (frame _ (R.low false _ lo) (R.low true _ lo)).trans orig.cols
  have K : metaImage (withOrder Z ord) t := by
    have kf := room.keyhigh.trans ((room.bankOrder false).trans ((room.bankStop false).trans fit))
    intro x
    have lo₀ : Z.keys≤(word b (Z.keys+(if x then 2 else 0))).val := by
      rw [word_exact (by cases x <;> simp <;> omega)];omega
    have hi₀ : (word b (Z.keys+(if x then 2 else 0))).val<Z.keys+4 := by
      rw [word_exact (by cases x <;> simp <;> omega)];cases x <;> simp
    have lo₁ : Z.keys≤(word b (Z.keys+(if x then 2 else 0)+1)).val := by
      rw [word_exact (by cases x <;> simp <;> omega)];omega
    have hi₁ : (word b (Z.keys+(if x then 2 else 0)+1)).val<Z.keys+4 := by
      rw [word_exact (by cases x <;> simp <;> omega)];cases x <;> simp
    exact ⟨(frame _ (R.keyArea false _ lo₀ hi₀) (R.keyArea true _ lo₀ hi₀)).trans (orig.keys x).1,
      (frame _ (R.keyArea false _ lo₁ hi₁) (R.keyArea true _ lo₁ hi₁)).trans (orig.keys x).2⟩
  have left : Cold.PrimalSide e (withOrder Z ord) B t g h H hb false := by
    have A := O.one false
    refine ⟨bk.frame (fun a lo hi => fr₁.off a (R.leftRight true _ lo hi)),
      labels_protect R fr₁ (labels_protect R fr₀ A.labels),
      ip.frame (fun a lo hi => fr₁.off a (R.oldMap true _ lo hi)),
      append_protect (Z:=Z) room R fr₁ (append_protect (Z:=Z) room R fr₀ A.append),
      refresh_protect (Z:=Z) room R fr₁ (refresh_protect (Z:=Z) room R fr₀ A.refresh),A.eval⟩
  have right : Cold.PrimalSide e (withOrder Z ord) B t g h H hb true :=
    ⟨bj.frame (fun _ _ _ => rfl),labels_protect R fr₁ orig₁.labels,
      jp.frame (fun _ _ _ => rfl),append_protect (Z:=Z) room R fr₁ orig₁.append,
      refresh_protect (Z:=Z) room R fr₁ orig₁.refresh,orig₁.eval⟩
  have saves (j : Reg) (h : 125≤j.val ∧ j.val≤129) : u.reg j=w.reg j :=
    (Rows.saved e₁ j (half_saves q true j h)).trans (Rows.saved e₀ j (half_saves q false j h))
  refine ⟨t,3+(k+(l+3)),.seq (block_exec _ _) (.seq e₀ (.seq e₁ (block_exec _ _))),
    by omega,⟨room_order room,row,col,K,?_⟩,?_,frame⟩
  · intro x
    cases x
    · exact left
    · exact right
  · intro j h
    rcases h with rfl|rfl|rfl
    · exact saves 126 (by decide)
    · exact saves 127 (by decide)
    · exact saves 128 (by decide)

end WMI.PivotCache.TwinDual.Recode
