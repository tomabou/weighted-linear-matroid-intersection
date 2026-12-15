import WMI.TensorGatherSetup

/-! One native residual precursor: from heap-owned parent, resident packed
matrix and its actual left support tape, materialize the entire small
selected-column block, preserving all live driver geometry. -/
namespace WMI.TensorPrune.ResidualGather
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost.Merge WMI.Cost.ProfileDriver
open WMI.TensorPrune.Order
variable {F : Type} [Field F] {b q H i h src : ℕ} {g : Layout} {s : State b}

def code (q : ℕ) : Cmd :=
  .seq (block GatherSetup.gatherPrep) (GatherBridge.protect (GatherBlock.code q))

theorem exec (e : F ≃ Fin q)
    (a : Addresses s g q H i h src) (hdr : Header g s)
    {M : Matrix (Fin (2*2^h)) (Fin g.columns) F} (P : PackedMat e s g src M)
    {S : Finset (Fin g.columns)} (T : OrderedTape s (g.out (2*i)) S)
    (Rg : GatherBlock.Room b src (GatherSetup.sourceAt (workAt g q H) T.indices.length)
      (workAt g q H) (2*2^h) T.indices.length (rowWords g q))
    (Ridx : IndexPairs.Room b (g.out (2*i)+1) (workAt g q H) T.indices.length)
    (noOverlap : Apart src ((2*2^h)*rowWords g q) (workAt g q H) (2*T.indices.length))
    (lane : 0<g.lanes) (wordLane : g.lanes≤b) (cover : g.columns≤g.packets*g.lanes)
    (colFit : g.columns≤2^b) :
    ∃ t k, Exec (code q) s k t ∧
      k≤((15+7*q)*T.indices.length+11)*(2*2^h)+(17*b+16)*T.indices.length+32 ∧
      Header g t ∧ Addresses t g q H i h src ∧
      (∀ z : Reg, 220≤z.val → z.val≤226 → t.reg z=s.reg z) ∧
      SelectLoop.Read e t (GatherSetup.geo q (workAt g q H) (2^h) T.indices.length)
        (M.submatrix id (GatherBridge.selection T)).row ∧
      Frame s t (workAt g q H) (2*T.indices.length+(2*2^h)*T.indices.length) := by
  let js := List.ofFn (GatherBridge.selection T)
  let xs := List.ofFn M
  have hLen : js.length=T.indices.length := List.length_ofFn
  have hRows : xs.length=2*2^h := List.length_ofFn
  have hT := GatherBridge.selection_indices T
  let u := execute GatherSetup.gatherPrep s
  obtain ⟨r206,r207,r208,r209,r211,r215,r216,r242,um⟩ := GatherSetup.gather_prep a hdr T.counted
  let v := execute GatherBridge.save u
  have vm : v.mem=s.mem := um
  have vC : Counted v (g.out (2*i)) (js.map Fin.val) := by
    rw [show js.map Fin.val=T.indices from hT]
    have go {ys : List ℕ} {p : ℕ} (hh : Tape s p ys) : Tape v p ys := by
      induction ys generalizing p with
      | nil => trivial
      | cons _ _ ih => exact ⟨by rw [vm]; exact hh.1,ih hh.2⟩
    exact ⟨by rw [vm]; exact T.counted.1,go T.counted.2⟩
  have vP : PackedMat e v g src M := by
    intro row j hj bit hb hc z
    unfold hit
    rw [vm]
    exact P row j hj bit hb hc z
  have vhdr : Header g u := ⟨hdr.metadata,hdr.tapes,hdr.slots,hdr.packets,hdr.lanes,hdr.width,hdr.mask,hdr.half⟩
  have Rg' : GatherBlock.Room b src (GatherSetup.sourceAt (workAt g q H) T.indices.length)
      (workAt g q H) xs.length js.length (rowWords g q) := by rwa [hRows,hLen]
  have Ridx' : IndexPairs.Room b (g.out (2*i)+1) (workAt g q H) (js.map Fin.val).length := by
    rwa [show js.map Fin.val=T.indices from hT]
  have noOverlap' : Apart src (xs.length*(g.packets*q)) (workAt g q H) (2*js.length) := by
    rwa [hRows,hLen,←show rowWords g q=g.packets*q from rfl]
  obtain ⟨w,k,hE,hB,hCells,hF⟩ := GatherBlock.from_counted (s:=v) (L:=g.lanes)
    (packets:=g.packets) e xs js
    (show v.reg 215=_ from r215) (show v.reg 216=_ from r216) (show v.reg 242=_ from r242)
    (show v.reg 206=_ from r206) (show v.reg 207=_ from r207) (show v.reg 208=_ from r208)
    (by rw [hRows]; exact r209) (show v.reg 211=_ from r211) vC (GatherBlock.from_matrix e vP lane)
      Rg' Ridx' noOverlap' lane wordLane cover colFit
  obtain ⟨t,ht,htH,tm⟩ := GatherBridge.protect_exec vhdr hE
    (fun z h₁ h₂ => GatherBridge.gather_keeps q (.inl (by omega)))
  have keep (z : Reg) (hz : z.val<180 ∨ (219<z.val ∧ z.val<230)) :
      t.reg z=s.reg z := by
    have hs := GatherBridge.gather_keeps q (z:=z) (by omega)
    have ns (r : Reg) (h : 180≤r.val∧r.val≤187 ∨ 230≤r.val∧r.val≤237 ∨ 206≤r.val∧r.val≤216 ∨ r=242) :
        z≠r := by
      intro E
      rw [E] at hz
      rcases h with h|h|h|h
      · omega
      · omega
      · omega
      · rw [h] at hz; exact (show ¬((242 : Reg).val < 180 ∨ 219 < (242 : Reg).val ∧ (242 : Reg).val < 230) by decide) hz
    have hh : Rows.saves z (GatherBridge.protect (GatherBlock.code q))=true := by
      simp [GatherBridge.protect,GatherBridge.save,GatherBridge.restore,block,Rows.saves,Rows.silent,hs,
        ns 180 (by decide),ns 181 (by decide),ns 182 (by decide),ns 183 (by decide),
        ns 184 (by decide),ns 185 (by decide),ns 186 (by decide),ns 187 (by decide),
        ns 230 (by decide),ns 231 (by decide),ns 232 (by decide),ns 233 (by decide),
        ns 234 (by decide),ns 235 (by decide),ns 236 (by decide),ns 237 (by decide)]
    rw [Rows.saved ht z hh]
    simp [u,GatherSetup.gatherPrep,Op.exec,State.put,ns 206 (by decide),ns 208 (by decide),
      ns 215 (by decide),ns 216 (by decide),ns 242 (by decide),ns 212 (by decide),
      ns 207 (by decide),ns 209 (by decide),ns 211 (by decide)]
  refine ⟨t,_,.seq (block_exec _ _) ht,?_,htH,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,
    ?_,?_,?_⟩
  · have : GatherSetup.gatherPrep.length=10 := rfl
    rw [hRows,hLen] at hB
    omega
  · exact (keep _ (by decide)).trans a.target
  · exact (keep _ (by decide)).trans a.metaRight
  · exact (keep _ (by decide)).trans a.work
  · exact (keep _ (by decide)).trans a.source
  · exact (keep _ (by decide)).trans a.leftTape
  · exact (keep _ (by decide)).trans a.height
  · exact (keep _ (by decide)).trans a.rowPitch
  · exact (keep _ (by decide)).trans a.imagePitch
  · intro z h₁ h₂
    exact keep z (.inr ⟨by omega,by omega⟩)
  · apply GatherBridge.for_selector e M T t _
    have go {xs : List ℕ} {p : ℕ} (H : Tape w p xs) : Tape t p xs := by
      induction xs generalizing p with
      | nil => trivial
      | cons _ _ ih => exact ⟨by rw [tm]; exact H.1,ih H.2⟩
    exact go hCells
  · intro z hz
    rw [tm,hF]
    · exact vm ▸ rfl
    · rw [hRows,hLen,GatherSetup.sourceAt]
      omega
    · rw [hLen]
      omega

end WMI.TensorPrune.ResidualGather
