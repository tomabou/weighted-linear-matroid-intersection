import WMI.CostProfileGroupBudget
import WMI.PackedDispatch

/-! Native grouped Schur update, after a physical packed product. The
product contract is only used on actual resident operands, not on a
product preloaded by the caller. Every inactive terminal lane is zero. -/
namespace WMI.Cost.ProfileDriver.Groups

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.TensorPrune.Order
variable {F : Type} [Field F] {b q H i h off rem cap l : ℕ} {g : Layout}
variable {s t : State b}

theorem local_activity
    (hP : g.packets=Rows.parts g.columns g.lanes)
    (hn : 0 < g.columns) (hL : 0 < g.lanes) (htot : off+rem=g.packets)
    {p lane : ℕ} (hp : p < min rem cap) (hl : lane < g.lanes) :
    (off+p)*g.lanes+lane < g.columns ↔
      p+1 < min rem cap ∨ lane < (if rem≤cap then lastLanes g else g.lanes) := by
  have api := final_activity g hP hn hL (show off+p<g.packets by omega) hl
  rw [api]
  by_cases E : rem≤cap
  · rw [ite_eq_left E,min_eq_left E]
    omega
  · simp only [ite_eq_right E,hl,or_true,iff_true]
    refine Or.inl ?_
    omega

def targetLaw
    (g : Layout) (h off lens l : ℕ)
    (M : Matrix (Fin (height (h+1))) (Fin g.columns) F)
    (Y : Matrix (Fin (height h)) (Fin g.columns) F)
    (U : Fin b → Matrix (Fin (height h)) (Fin l) F)
    (V : Fin b → Matrix (Fin l) (Fin lens) F) :=
  ∀ (row : Fin (height h)) (p : Fin lens) (lane : Fin b)
    (_ : lane.val < g.lanes) (c : (off+p.val)*g.lanes+lane.val<g.columns),
    Y row ⟨_,c⟩ = bottom M row ⟨_,c⟩-(U lane*V lane) row p

theorem post_saved (e : F ≃ Fin q) (a : Reg) (ha : 98≤a.val ∧ a.val<239 ∨ 253<a.val) :
    Rows.saves a (Tile.post e) = true := by
  have E (r : Reg) (hr : r.val≤95) : a≠r := fun eq => by rw [eq] at ha;omega
  have htail := Tile.subTail_saved e a ha
  simp [Tile.post,Tile.stitch,Rows.saves,Rows.silent,block,htail,
    E 80 (by decide),E 81 (by decide),E 82 (by decide),
    E 83 (by decide),E 84 (by decide),E 85 (by decide),
    E 86 (by decide),E 87 (by decide),E 88 (by decide),
    E 89 (by decide),E 94 (by decide),E 95 (by decide)]

def Protected (s t : State b) :=
  ∀ a : Reg, 160≤a.val → a.val<239 → (a.val<198 ∨ 219<a.val) → t.reg a=s.reg a

theorem Protected.trans {u : State b} (A : Protected s t) (B : Protected t u) :
    Protected s u := fun a x y u => (B a x y u).trans (A a x y u)

theorem Protected.setup (A : Protected s t) {last L total : ℕ}
    (S : Setup s off rem cap total last L) : Setup t off rem cap total last L := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · exact (A 180 (by decide) (by decide) (by decide)).trans S.cursor.offset
  · exact (A 183 (by decide) (by decide) (by decide)).trans S.cursor.remains
  · exact (A 184 (by decide) (by decide) (by decide)).trans S.cursor.cap
  · exact (A 185 (by decide) (by decide) (by decide)).trans S.cursor.total
  · exact (A 186 (by decide) (by decide) (by decide)).trans S.cursor.last
  · exact (A 187 (by decide) (by decide) (by decide)).trans S.cursor.lanes
  · exact (A 189 (by decide) (by decide) (by decide)).trans S.cursor.one
  · exact (A 180 (by decide) (by decide) (by decide)).trans S.group.offset
  · exact (A 181 (by decide) (by decide) (by decide)).trans S.group.columns
  · exact (A 182 (by decide) (by decide) (by decide)).trans S.group.tail

theorem Protected.product (A : Call.saved s t) : Protected s t :=
  fun a x y _ => A a (by omega) (fun h => by rw [h] at x;omega)
    (fun h => by rw [h] at x;omega) (fun h => by rw [h] at y;omega)

theorem Protected.header (A : Protected s t) (S : Header g s) : Header g t :=
  ⟨(A 230 (by decide) (by decide) (by decide)).trans S.metadata,
    (A 231 (by decide) (by decide) (by decide)).trans S.tapes,
    (A 232 (by decide) (by decide) (by decide)).trans S.slots,
    (A 233 (by decide) (by decide) (by decide)).trans S.packets,
    (A 234 (by decide) (by decide) (by decide)).trans S.lanes,
    (A 235 (by decide) (by decide) (by decide)).trans S.width,
    (A 236 (by decide) (by decide) (by decide)).trans S.mask,
    (A 237 (by decide) (by decide) (by decide)).trans S.half⟩

theorem Protected.addresses {src : ℕ} (A : Protected s t) (S : Addresses s g q H i h src) :
    Addresses t g q H i h src :=
  ⟨(A 171 (by decide) (by decide) (by decide)).trans S.target,
    (A 172 (by decide) (by decide) (by decide)).trans S.metaRight,
    (A 173 (by decide) (by decide) (by decide)).trans S.work,
    (A 174 (by decide) (by decide) (by decide)).trans S.source,
    (A 175 (by decide) (by decide) (by decide)).trans S.leftTape,
    (A 176 (by decide) (by decide) (by decide)).trans S.height,
    (A 177 (by decide) (by decide) (by decide)).trans S.rowPitch,
    (A 179 (by decide) (by decide) (by decide)).trans S.imagePitch⟩

def Footprint (s t : State b) (g : Layout) (q H i h off len base span : ℕ) :=
  ∀ a : Word b, (∀ j<height h,
    a.val<Tile.dstBase g q H i off+j*rowWords g q ∨
    Tile.dstBase g q H i off+j*rowWords g q+len*q≤a.val) →
    (a.val<base ∨ base+span≤a.val) → t.mem a=s.mem a

theorem Footprint.trans {u : State b} {base span len : ℕ}
    (A : Footprint s t g q H i h off len base span)
    (B : Footprint t u g q H i h off len base span) :
    Footprint s u g q H i h off len base span :=
  fun a x y => (B a x y).trans (A a x y)

theorem Footprint.outer {len base span work : ℕ}
    (A : Footprint s t g q H i h off len base span)
    (L : workAt g q H≤base) (R : base+span≤workAt g q H+work) :
    GroupFrame s t g q H i h off len work := fun a ha hW => A a ha (by omega)

theorem post_exact {bits p0 src p d work k valid ptr stride : ℕ}
    {W : Word b → Prop}
    (e : F ≃ Fin q) (C : AnyAllocation e g b bits p0 H)
    (J : PlacedValid g b q p0 H i (h+1) p d src W) (R : ResidualRoom g b q H work)
    (HH : Header g s) (A : Addresses s g q H i h src)
    (Ga : Tile.Group s off k valid) (P : s.reg 149=word b ptr) (D : s.reg 150=word b stride)
    (hg : off+k≤g.packets) (hc : 0 < k) (hp : workAt g q H≤ptr)
    (hP : ptr+height h*stride≤2^b) (hr : k*q≤stride) (hVL : valid≤g.lanes) :
    ∃ t, Exec (Tile.post e) s (15+Tile.subTailTicks e (height h) k) t ∧
      Tile.RectFrame s t (Tile.dstBase g q H i off) (height h) k (rowWords g q) q ∧
      (∀ m<height h, ∀ p<k, ∀ lane : Fin b, (p+1<k ∨ lane.val<valid) → ∀ x y : F,
        Enc (Image.codec e) s (word b (Tile.leftBase g q h src off+m*rowWords g q+p*q)) lane x →
        Enc (Image.codec e) s (word b (ptr+m*stride+p*q)) lane y →
        Enc (Image.codec e) t (word b (Tile.dstBase g q H i off+m*rowWords g q+p*q)) lane (x-y)) ∧
      ∀ m<height h, ∀ lane : Fin b, valid≤lane.val → lane.val<g.lanes →
        Enc (Image.codec e) t (word b (Tile.lastAt (Tile.dstBase g q H i off) k q+m*rowWords g q)) lane 0 := by
  obtain ⟨U,Ta,um⟩ := Tile.stitched A HH Ga P D
  obtain ⟨G,Q⟩ := Tile.room_group e C J R hg hc hp hP hr
  obtain ⟨t,ht,hF,hV,hZ⟩ := Tile.subTail_exec e U G Ta hc hVL C.base.laneFit C.base.lanePos Q
  refine ⟨t,.seq (block_exec (Tile.stitch q) s) ht,?_,?_,hZ⟩
  · intro z hz
    exact (hF z hz).trans (congrFun um z)
  · intro m hm p hp lane hL x y hx hy
    exact hV m hm p hp lane hL x y
      (by intro z;unfold hit;rw [um];exact hx z)
      (by intro z;unfold hit;rw [um];exact hy z)

theorem post_product
    {bits p0 src p d work X Z ptr stride lease : ℕ} {bank : Word b} {u : State b}
    {W : Word b → Prop}
    (e : F ≃ Fin q) (C : AnyAllocation e g b bits p0 H)
    (J : PlacedValid g b q p0 H i (h+1) p d src W) (R : ResidualRoom g b q H work)
    (HS : Header g u) (A : Addresses u g q H i h src)
    (G : Setup u off rem cap g.packets (lastLanes g) g.lanes)
    (hP : g.packets=Rows.parts g.columns g.lanes) (hn : 0 < g.columns) (hL : 0 < g.lanes)
    (htot : off+rem=g.packets) (hc : 0 < min rem cap)
    (hbank : workAt g q H≤bank.val) (hlease : bank.val+lease≤workAt g q H+work)
    (M : Matrix (Fin (height (h+1))) (Fin g.columns) F)
    (Y : Matrix (Fin (height h)) (Fin g.columns) F)
    (U : Fin b → Matrix (Fin (height h)) (Fin l) F)
    (V : Fin b → Matrix (Fin l) (Fin (min rem cap)) F)
    (Xr : Resident e u g i src M)
    (Al : ∀ lane : Fin b, lane.val<g.lanes → Call.InMatrix e u bank lane X (U lane))
    (Bl : ∀ lane : Fin b, lane.val<g.lanes → Call.InMatrix e u bank lane Z (V lane))
    (law : targetLaw g h off (min rem cap) l M Y U V)
    (P : Call.Product e u s bank lease X Z (height h) l (min rem cap) ptr stride) :
    ∃ t, Exec (Tile.post e) s (15+Tile.subTailTicks e (height h) (min rem cap)) t ∧
      Protected u t ∧ Footprint u t g q H i h off (min rem cap) bank.val lease ∧
      Strip e g H i h Y t off (min rem cap) := by
  rcases P with ⟨P149,P150,hptr,hstep,upper,wordFit,_,_,_,saved,frame,prod⟩
  have sp := Protected.product saved
  have frame₀ : GroupFrame u s g q H i h off (min rem cap) work :=
    fun a _ hW => frame a (by omega)
  have groupFit : off+min rem cap≤g.packets := by omega
  have resident := (frame₀.core groupFit).parent C J Xr
  have hVL : (if rem≤cap then lastLanes g else g.lanes) ≤ g.lanes := by
    split
    · exact (count_nonempty g hP hn hL).2.2.2.2
    · rfl
  obtain ⟨t,Et,Ft,St,Zt⟩ := post_exact e C J R (sp.header HS) (sp.addresses A)
    (sp.setup G).group P149 P150 groupFit hc (hbank.trans hptr) (upper.trans wordFit.le) hstep hVL
  have Tp : Protected s t := fun a x y _ => Rows.saved Et a (post_saved e a (.inl ⟨by omega,y⟩))
  refine ⟨t,Et,sp.trans Tp,fun a ha hw => (Ft a ha).trans (frame a hw),?_⟩
  intro row j hlo hhi lane hl
  let loc : Fin (min rem cap) := ⟨j-off,Nat.sub_lt_left_of_lt_add hlo hhi⟩
  have offEq : off+loc.val=j := by change off+(j-off)=j;omega
  have activity := local_activity (g:=g) hP hn hL htot loc.isLt hl
  rw [offEq] at activity
  by_cases ha : j*g.lanes+lane.val<g.columns
  · have hrp : j<g.packets := by omega
    let c : Fin g.columns := ⟨_,ha⟩
    have hm := resident.matrix (Fin.natAdd (height h) row) j hrp lane hl ha
    have hm' : Enc (Image.codec e) s
        (word b (Tile.leftBase g q h src off+row.val*rowWords g q+loc.val*q)) lane
        (bottom M row c) := by
      have HA : Tile.leftBase g q h src off+row.val*rowWords g q+loc.val*q=
          src+(Fin.natAdd (height h) row).val*rowWords g q+j*q := by
        unfold Tile.leftBase
        change _=src+(height h+row.val)*rowWords g q+j*q
        rw [← offEq,Nat.add_mul,Nat.add_mul]
        ac_rfl
      rw [HA]
      change Enc (Image.codec e) s
        (word b (src+(Fin.natAdd (height h) row).val*rowWords g q+j*q)) lane
        (M (Fin.natAdd (height h) row) c)
      exact hm
    have mk := prod lane (U lane) (V lane) (Al lane hl) (Bl lane hl) row loc
    have value := St _ row.isLt _ loc.isLt lane (activity.mp ha) _ _ hm' mk
    have hx : Tile.dstBase g q H i off+row.val*rowWords g q+loc.val*q=
        imageAt g q H (2*i+1)+row.val*rowWords g q+j*q := by
      unfold Tile.dstBase
      rw [← offEq,Nat.add_mul]
      ac_rfl
    have ht : Y row c=bottom M row c-(U lane*V lane) row loc := by
      simpa only [offEq,c] using law row loc lane hl (by simpa only [offEq] using ha)
    simpa only [stripValue,dite_eq_left ha,hx,← ht] using value
  · have Hn := fun z => ha (activity.mpr z)
    have Hlast : loc.val+1=min rem cap := by
      have h1 := fun e => Hn (.inl e)
      omega
    have he := Zt _ row.isLt lane (by exact Nat.le_of_not_gt (fun e => Hn (.inr e))) hl
    have hx : Tile.lastAt (Tile.dstBase g q H i off) (min rem cap) q+row.val*rowWords g q =
        imageAt g q H (2*i+1)+row.val*rowWords g q+j*q := by
      unfold Tile.lastAt Tile.dstBase
      rw [show min rem cap-1=loc.val by omega,← offEq,Nat.add_mul]
      ac_rfl
    simpa only [stripValue,dite_eq_right ha,hx] using he

end WMI.Cost.ProfileDriver.Groups

