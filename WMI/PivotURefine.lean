import WMI.PivotUCall

/-! # The packed U write is composable with the V write

This adapter preserves the caller's transient label registers. Only the
new scalar/broadcast U column and two narrow staging vectors may change.
In particular this remains valid when V has already populated its new row.
-/
namespace WMI.PivotCache.URefine
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.FlushBoot

variable {F : Type} [Field F] {b q r n raw L : ℕ} {e : F ≃ Fin q}
  {s t v : State b} {C : Cache F r n} {i : Fin r} {j : Fin n}
  {hL : 0 < L} {hb : L ≤ b}

abbrev area := Mirror.area
abbrev geom := Mirror.layout

abbrev Saved (z : Reg) : Prop :=
  z ∈ ([85,100,101,102,103,104,141,163,165,170,178,179,200,201,
    212,213,214,215,216,217,218,219,222,239,240,251,252,255] : List Reg)

abbrev High (z : Reg) : Prop :=
  z ∈ ([85,212,213,214,215,216,217,218,219,222,251,252,255] : List Reg)

def before : List Op := [.mov 200 163,.mov 201 165]
def after : List Op := [.mov 163 200,.mov 165 201]

-- r200/r201 are scratch, not survivors of the adapter.
def code (e : F ≃ Fin q) := Cmd.seq (block before) (.seq (UCall.code e) (block after))
def ticks (q r k : ℕ) := 2+(UCall.ticks q r k+2)

def RegFrame (s t : State b) : Prop :=
  ∀ z : Reg, Saved z → z ≠ 200 → z ≠ 201 → t.reg z = s.reg z

private theorem orig_saves (e : F ≃ Fin q) (z : Reg)
    (hz : Saved z) (ha : z ≠ 163) (hb : z ≠ 165) : Rows.saves z (UCall.code e) = true := by
  have save_stage : Rows.saves z (UAppend.stage q) = true := by
    apply UAppend.stage_saves
    simp only [Saved,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> decide
  simp only [Saved,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst z
  all_goals first
    | contradiction
    | exact UCall.saves e _ (by decide)
    | (simp only [UCall.code,Rows.saves,UAppend.code,save_stage,
        UCall.setup,UWrite.code,UWrite.start,UWrite.sweep,UWrite.row,UWrite.locate,UWrite.move,
        UDot.inverse,UDot.reciprocal,UDot.code,UDot.setup,Word.dot,Word.dotBody,
        UStore.code,UStore.arith,UStore.setup,Broadcast.fill,Broadcast.item,Broadcast.inner,
        Broadcast.before,Broadcast.after,Broadcast.one,block,Rows.silent]; rfl)

theorem keeps (run : Exec (UCall.code e) (execute before s) k v) :
    RegFrame s (execute after v) := by
  intro z hz hx hy
  by_cases h₁ : z = 163
  · subst z
    change v.reg 200 = s.reg 163
    rw [Rows.saved run _ (orig_saves e _ (by decide) (by decide) (by decide))]
    rfl
  by_cases h₂ : z = 165
  · subst z
    change v.reg 201 = s.reg 165
    rw [Rows.saved run _ (orig_saves e _ (by decide) (by decide) (by decide))]
    rfl
  have h₃ : Rows.saves z (block before) = true := by simp [before,block,Rows.saves,Rows.silent,hx,hy]
  have h₄ : Rows.saves z (block after) = true := by simp [after,block,Rows.saves,Rows.silent,h₁,h₂]
  exact (Rows.saved (block_exec after v) z h₄).trans
    ((Rows.saved run z (orig_saves e z hz h₁ h₂)).trans (Rows.saved (block_exec before s) z h₃))

theorem anchors (A : Anchors s G r P) (R : RegFrame s t) : Anchors t G r P := by
  constructor
  all_goals rw [R _ (by decide) (by decide) (by decide)]
  all_goals first | exact A.offset | exact A.left | exact A.left_stride | exact A.right |
    exact A.right_stride | exact A.dest | exact A.rows | exact A.scratch | exact A.dst_stride | exact A.count

theorem anchors_before (A : Anchors s G r P) : Anchors (execute before s) G r P :=
  ⟨A.offset,A.left,A.left_stride,A.right,A.right_stride,A.dest,A.rows,A.scratch,A.dst_stride,A.count⟩

def UFrame (A : UWrite.Area) (q r k : ℕ) (s t : State b) : Prop :=
  ∀ a : Word b,
    (∀ f<r,a.val ≠ UWrite.raw A f k) →
    (∀ f<r,a.val < UWrite.packed A q f k ∨ UWrite.packed A q f k+q ≤ a.val) →
    (a.val < A.base ∨ A.v+k ≤ a.val) → t.mem a = s.mem a

abbrev kOf (C : Cache F r n) := C.history.length
abbrev pushed (C : Cache F r n) (i : Fin r) (j : Fin n) := C.push (C.prepare i j)

private theorem up_length : (pushed C i j).history.length = kOf C+1 := by simp [Cache.push]

private theorem old_get {l : Fin (pushed C i j).history.length} (h : l.val < kOf C) :
    (pushed C i j).history[l.val] = C.history[l.val] := by
  exact List.getElem_append_left h

private theorem new_get {l : Fin (pushed C i j).history.length} (h : l.val = kOf C) :
    (pushed C i j).history[l.val] = C.prepare i j := by
  change l.val = C.history.length at h
  unfold pushed Cache.push
  rw [List.getElem_append_right h.ge]
  exact List.getElem_singleton _

theorem raw_span (hk : k ≤ r) (row : Fin r) :
    raw ≤ UWrite.raw (area raw q r n L) row.val k ∧
      UWrite.raw (area raw q r n L) row.val k < Mirror.head raw r := by
  have mul := Nat.mul_le_mul_right (r+1) (Nat.succ_le_of_lt row.isLt)
  rw [Nat.succ_mul] at mul
  unfold UWrite.raw area Mirror.area Mirror.head
  dsimp
  omega

theorem plane_span (hk : k ≤ r) (row : Fin r) :
    Mirror.head raw r ≤ UWrite.packed (area raw q r n L) q row.val k ∧
      UWrite.packed (area raw q r n L) q row.val k+q ≤ (geom b raw q r n L).pR := by
  have mul := Nat.mul_le_mul_right (Start.leftStride q r) (Nat.succ_le_of_lt row.isLt)
  rw [Nat.succ_mul] at mul
  have col := Nat.mul_le_mul_right q (show k+1 ≤ r+1 by omega)
  rw [Nat.succ_mul] at col
  change Mirror.head raw r ≤ Mirror.head raw r+row.val*Start.leftStride q r+k*q ∧
    Mirror.head raw r+row.val*Start.leftStride q r+k*q+q ≤
      Mirror.head raw r+r*Start.leftStride q r
  unfold Start.leftStride at *
  omega

theorem bounds (u q r n L : ℕ) :
    u ≤ Mirror.head u r ∧ Mirror.head u r ≤ (geom b u q r n L).pR ∧
    (geom b u q r n L).pR ≤ (geom b u q r n L).addr ∧
    (geom b u q r n L).addr ≤ (geom b u q r n L).scratch ∧
    (geom b u q r n L).scratch ≤ (area u q r n L).base := by
  change u ≤ Mirror.head u r ∧ Mirror.head u r ≤ Start.right (Mirror.head u r) q r ∧
     Start.right (Mirror.head u r) q r ≤ Start.address (Mirror.head u r) q r n ∧
     Start.address (Mirror.head u r) q r n ≤ Start.scratch (Mirror.head u r) q r n L ∧
     Start.scratch (Mirror.head u r) q r n L ≤ Start.scratch (Mirror.head u r) q r n L+2*q
  simp [Mirror.head,Start.right,Start.address,Start.scratch]

theorem outside (fr : UFrame (area raw q r n L) q r k s t) (hk : k ≤ r) (a : Word b)
    (H : a.val < raw ∨
      (geom b raw q r n L).pR ≤ a.val ∧ a.val < (area raw q r n L).base ∨
      (area raw q r n L).v+k ≤ a.val) : t.mem a = s.mem a := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := bounds (b:=b) raw q r n L
  have h₅ : (area raw q r n L).base ≤ (area raw q r n L).v := by
    simp [area,Mirror.area]
  refine fr a (fun f hf => ?_) (fun f hf => ?_) (by omega)
  · have hr := raw_span (q:=q) (n:=n) (L:=L) (raw:=raw) hk (⟨f,hf⟩ : Fin r)
    exact fun he => by change _ ≤ UWrite.raw _ f _ ∧ UWrite.raw _ f _ < _ at hr; omega
  · have hp := plane_span (b:=b) (q:=q) (n:=n) (L:=L) (raw:=raw) hk (⟨f,hf⟩ : Fin r)
    change _ ≤ UWrite.packed _ _ f _ ∧ UWrite.packed _ _ f _+q ≤ _ at hp
    omega

/-- Another bank before the scalar U slab or at/after the product base is
untouched; both V (including the currently inactive target row) and
packed baseline, with their two workspace packets, are untouched too. -/
theorem outside_regions (fr : UFrame (area raw q r n L) q r k s t) (hk : k ≤ r) (a : Word b)
    (H : a.val < raw ∨
      (geom b raw q r n L).pR ≤ a.val ∧
        a.val < (geom b raw q r n L).scratch+2*q ∨
      Start.offset (Mirror.head raw r) q r n L ≤ a.val) : t.mem a = s.mem a := by
  apply outside fr hk
  rcases H with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · apply Or.inr; apply Or.inr
    have ht := Mirror.table_end raw q r n L
    have ha : (area raw q r n L).v+k ≤ Mirror.table raw q r n L := by
      simp only [area,Mirror.area,Mirror.table]
      omega
    exact ha.trans ((Nat.le_add_right _ _).trans (ht.trans h))

private theorem same_raw (fr : UFrame (area raw q r n L) q r k s t) (hk : k ≤ r)
    (p : Fin r) (c : ℕ) (hc : c < k) (fit : Mirror.head raw r ≤ 2^b) :
    t.mem (word b (UWrite.raw (area raw q r n L) p.val c)) =
      s.mem (word b (UWrite.raw (area raw q r n L) p.val c)) := by
  obtain ⟨aa,ab,ac,ad,ae⟩ := bounds (b:=b) raw q r n L
  have hs := raw_span (q:=q) (n:=n) (L:=L) (raw:=raw) (show c ≤ r by omega) p
  have eq := word_exact (hs.2.trans_le fit)
  apply fr
  · rw [eq]
    intro f hf
    change raw+p.val*(r+1)+c ≠ raw+f*(r+1)+k
    rcases lt_trichotomy p.val f with lt|same|gt
    · have h₁ := Nat.mul_le_mul_right (r+1) (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at h₁
      omega
    · rw [same]; omega
    · have h₁ := Nat.mul_le_mul_right (r+1) (Nat.succ_le_of_lt gt)
      rw [Nat.succ_mul] at h₁
      omega
  · intro f hf
    have ha := (plane_span (b:=b) (q:=q) (n:=n) (L:=L) (raw:=raw) hk (⟨f,hf⟩ : Fin r)).1
    left; rw [eq]; exact hs.2.trans_le ha
  · left; rw [eq]; omega

private theorem same_plane (fr : UFrame (area raw q r n L) q r k s t) (hk : k ≤ r)
    (p : Fin r) (c : ℕ) (hc : c < k) (x : Fin q)
    (fit : (geom b raw q r n L).pR ≤ 2^b) :
    t.mem (word b (UWrite.packed (area raw q r n L) q p.val c+x.val)) =
      s.mem (word b (UWrite.packed (area raw q r n L) q p.val c+x.val)) := by
  obtain ⟨aa,ab,ac,ad,ae⟩ := bounds (b:=b) raw q r n L
  have hs := plane_span (b:=b) (q:=q) (n:=n) (L:=L) (raw:=raw) (show c ≤ r by omega) p
  have hx := x.isLt
  have eq := word_exact (b:=b) (show UWrite.packed (area raw q r n L) q p.val c+x.val < 2^b by omega)
  apply fr
  · rw [eq]
    intro f hf
    have h := (raw_span (q:=q) (n:=n) (L:=L) (raw:=raw) hk (⟨f,hf⟩ : Fin r)).2
    change UWrite.raw _ f _ < _ at h
    omega
  · intro f hf
    rw [eq]
    let d := Start.leftStride q r
    change Mirror.head raw r+p.val*d+c*q+x.val < Mirror.head raw r+f*d+k*q ∨
      Mirror.head raw r+f*d+k*q+q ≤ Mirror.head raw r+p.val*d+c*q+x.val
    have col := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul] at col
    rcases lt_trichotomy p.val f with lt|same|gt
    · have h₁ := Nat.mul_le_mul_right d (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at h₁
      have h₂ : k*q ≤ d := Nat.mul_le_mul_right q (show k ≤ r+1 by omega)
      left; omega
    · rw [same]; left; omega
    · have h₁ := Nat.mul_le_mul_right d (Nat.succ_le_of_lt gt)
      rw [Nat.succ_mul] at h₁
      have h₂ : (k+1)*q ≤ d := Nat.mul_le_mul_right q (show k+1 ≤ r+1 by omega)
      rw [Nat.succ_mul] at h₂
      right; omega
  · left; rw [eq]; omega

omit [Field F] in
private theorem cells_eq {xs : List F} {p : ℕ} (H : Word.Cells e s p xs)
    (eq : ∀ c<xs.length, t.mem (word b (p+c)) = s.mem (word b (p+c))) :
    Word.Cells e t p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨first,next⟩ := H
    refine ⟨?_,ih next ?_⟩
    · exact (by simpa using (eq 0 (by simp)).trans first)
    · intro c hc
      have h := eq (1+c) (by simp; omega)
      simpa only [Nat.add_assoc] using h

omit [Field F] in
private theorem cells_snoc {xs : List F} {p : ℕ} {x : F}
    (H : Word.Cells e s p xs) (h : s.mem (word b (p+xs.length)) = Word.enc e b x) :
    Word.Cells e s p (xs++[x]) := by
  induction xs generalizing p with
  | nil => exact ⟨by simpa using h,trivial⟩
  | cons y ys ih =>
    obtain ⟨first,next⟩ := H
    exact ⟨first,ih next (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)⟩

omit [Field F] in
private theorem lane_eq {x : F} {m : Nat} {l : Fin b}
    (old : Enc (Image.codec e) s (word b m) l x)
    (mem : ∀ a : F, t.mem (word b (m+(e a).val)) = s.mem (word b (m+(e a).val))) :
    Enc (Image.codec e) t (word b m) l x := by
  intro a
  have h := old a
  change hit _ (Bin.eval .add (word b m) (word b (e a).val)) _ ↔ _ at h ⊢
  rw [wAdd] at h ⊢
  unfold hit at h ⊢
  rw [mem]
  exact h


private theorem packet_lt (j : Fin n) (h : 0 < L) : j.val/L < Rows.parts n L := by
  unfold Rows.parts
  rw [Nat.lt_div_iff_mul_lt h]
  have a := Nat.div_mul_le_self j.val L
  have z := j.isLt
  omega

theorem right_fit {k : ℕ} (hk : k ≤ r+1) (hL : 0 < L) :
    (geom b raw q r n L).pR+k*(geom b raw q r n L).sR ≤ (geom b raw q r n L).addr := by
  change Start.right (Mirror.head raw r) q r+k*Rows.stride n q L ≤
    Start.right (Mirror.head raw r) q r+(r+1)*(n*q)
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul_right _ hk).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right q (Rows.parts_le hL)))

theorem rom_eq (H : Mirror.Ready e C s hL hb raw) (hk : kOf C ≤ r)
    (fr : UFrame (area raw q r n L) q r (kOf C) s t) :
    Mirror.Tables e (area raw q r n L) t := by
  have ht := Mirror.table_end raw q r n L
  have hd := H.bounds hk
  refine H.tables.frame (ht.trans H.fit.le) fun a ha _ => outside fr hk a (Or.inr (Or.inr ?_))
  exact hd.fourth.trans ha

theorem same_raw_cells (H : Mirror.Ready e C s hL hb raw) (hk : kOf C ≤ r)
    (fr : UFrame (area raw q r n L) q r (kOf C) s t) :
    ∀ p, Word.Cells e t (raw+p.val*(r+1)) (C.history.map fun o => o.u p) := by
  intro p
  obtain ⟨_,hp,ha,hs,ht⟩ := bounds (b:=b) raw q r n L
  have hoff : (area raw q r n L).base ≤ Start.offset (Mirror.head raw r) q r n L := by
    simp [area,Mirror.area,Start.offset,Start.spare]; omega
  refine cells_eq (H.old p) fun c hc => same_raw fr hk p c (by simpa using hc)
    ((hp.trans (ha.trans (hs.trans (ht.trans hoff)))).trans H.fit.le)

def RightOf (e : F ≃ Fin q) (C : Cache F r n) (s : State b) (raw L : ℕ) : Prop :=
  ∀ (k : Fin C.history.length) (p : Fin (Rows.parts n L)) (lane : Fin b), lane.val < L →
    Enc (Image.codec e) s (word b ((geom b raw q r n L).pR+k.val*(geom b raw q r n L).sR+p.val*q))
      lane (Gather.rightOperand C 0 L (Rows.parts n L) lane k p)

def LeftOf (e : F ≃ Fin q) (C : Cache F r n) (s : State b) (raw L : ℕ) : Prop :=
  ∀ (p : Fin r) (k : Fin C.history.length) (lane : Fin b), lane.val < L →
    Enc (Image.codec e) s (word b (UWrite.packed (area raw q r n L) q p.val k.val))
      lane (C.left p k)

theorem same_right {D : Cache F r n} (H : RightOf e D s raw L)
    (M : Mirror.Ready e C s hL hb raw) (hk : kOf C ≤ r) (hD : D.history.length ≤ r+1)
    (fr : UFrame (area raw q r n L) q r (kOf C) s t) : RightOf e D t raw L := by
  intro k p lane hl
  let G := geom b raw q r n L
  have hp := Nat.mul_le_mul_right q (Nat.succ_le_of_lt p.isLt)
  rw [Nat.succ_mul] at hp
  have hd : Rows.parts n L*q = G.sR := rfl
  have hr := Nat.mul_le_mul_right G.sR
    (show k.val+1 ≤ D.history.length from Nat.succ_le_of_lt k.isLt)
  rw [Nat.succ_mul] at hr
  have hbase : G.pR+D.history.length*G.sR ≤ G.addr :=
    right_fit (b:=b) (q:=q) (n:=n) (raw:=raw) hD hL
  have hf := M.fit
  obtain ⟨_,_,_,ha,hs⟩ := bounds (b:=b) raw q r n L
  apply lane_eq (H k p lane hl)
  intro a
  have hq := (e a).isLt
  have ho : (area raw q r n L).base ≤ Start.offset (Mirror.head raw r) q r n L := by
    simp [area,Mirror.area,Start.offset,Start.spare]; omega
  have fit : G.pR+k.val*G.sR+p.val*q+(e a).val < 2^b := by
    change G.addr ≤ G.scratch at ha
    change G.scratch ≤ _ at hs
    omega
  apply outside fr hk
  rw [word_exact fit]
  change G.pR+k.val*G.sR+p.val*q+(e a).val < raw ∨
    G.pR ≤ G.pR+k.val*G.sR+p.val*q+(e a).val ∧
    G.pR+k.val*G.sR+p.val*q+(e a).val < (area raw q r n L).base ∨ _
  change G.addr ≤ G.scratch at ha
  change G.scratch ≤ _ at hs
  omega

theorem same_base (H : Mirror.Ready e C s hL hb raw) (hk : kOf C ≤ r)
    (fr : UFrame (area raw q r n L) q r (kOf C) s t) :
    PlaneFlush.StateOf e C t hL hb (geom b raw q r n L).addr (geom b raw q r n L).ds 0 := by
  intro p j
  let G := geom b raw q r n L
  have hp := Nat.mul_le_mul_right q (Nat.succ_le_of_lt (packet_lt j hL))
  rw [Nat.succ_mul] at hp
  have hr := Nat.mul_le_mul_right G.ds (Nat.succ_le_of_lt p.isLt)
  rw [Nat.succ_mul] at hr
  have hd : Rows.parts n L*q = G.ds := rfl
  have hsc : G.scratch = G.addr+(r+1)*G.ds := rfl
  rw [Nat.succ_mul] at hsc
  obtain ⟨_,_,ha,_,hs⟩ := bounds (b:=b) raw q r n L
  change G.pR ≤ G.addr at ha
  change G.scratch ≤ _ at hs
  apply lane_eq (H.packed.base p j)
  intro a
  have hx := (e a).isLt
  have hf := H.fit
  have hδ : (area raw q r n L).base ≤ Start.offset (Mirror.head raw r) q r n L := by
    simp [area,Mirror.area,Start.offset,Start.spare]; omega
  have fit : G.addr+p.val*G.ds+(j.val/L)*q+(e a).val < 2^b := by omega
  apply outside fr hk
  rw [word_exact fit]
  change G.addr+p.val*G.ds+(j.val/L)*q+(e a).val < raw ∨
    G.pR ≤ G.addr+p.val*G.ds+(j.val/L)*q+(e a).val ∧
    G.addr+p.val*G.ds+(j.val/L)*q+(e a).val < (area raw q r n L).base ∨ _
  omega

theorem same_left (H : Mirror.Ready e C s hL hb raw) (hk : kOf C ≤ r)
    (fr : UFrame (area raw q r n L) q r (kOf C) s t) : LeftOf e C t raw L := by
  intro p k lane hl
  obtain ⟨_,_,hp,ha,hs⟩ := bounds (b:=b) raw q r n L
  have hoff : (area raw q r n L).base ≤ Start.offset (Mirror.head raw r) q r n L := by
    simp [area,Mirror.area,Start.offset,Start.spare]; omega
  apply lane_eq (H.packed.factors.left p k lane hl)
  intro a
  exact same_plane fr hk p _ k.isLt (e a) ((hp.trans (ha.trans (hs.trans hoff))).trans H.fit.le)

theorem pushed_raw (H : Mirror.Ready e C s hL hb raw) (hk : kOf C ≤ r)
    (fr : UFrame (area raw q r n L) q r (kOf C) s t)
    (U : UWrite.RawPrefix e t C i j (area raw q r n L) r) :
    ∀ p, Word.Cells e t (raw+p.val*(r+1)) ((pushed C i j).history.map fun o => o.u p) := by
  intro p
  simp only [pushed,Cache.push,List.map_append,List.map_cons,List.map_nil]
  refine cells_snoc (same_raw_cells H hk fr p) ?_
  rw [List.length_map]
  exact U p p.isLt

theorem pushed_left (H : Mirror.Ready e C s hL hb raw) (hk : kOf C ≤ r)
    (fr : UFrame (area raw q r n L) q r (kOf C) s t)
    (U : UWrite.PlanePrefix e t C i j (area raw q r n L) r) : LeftOf e (pushed C i j) t raw L := by
  intro p k lane hl
  by_cases old : k.val < kOf C
  · let z : Fin C.history.length := ⟨k.val,old⟩
    have eq : (pushed C i j).left p k = C.left p z := by
      unfold Cache.left
      simp only [Matrix.of_apply]
      exact congrArg (fun (f : Outer F r n) => f.u p) (old_get (b:=b) (L:=L) old)
    rw [eq]
    exact same_left H hk fr p z lane hl
  · have rel : k.val < kOf C+1 := k.isLt.trans_le (up_length (C:=C) (i:=i) (j:=j)).le
    have v : k.val = kOf C := by omega
    have eq : (pushed C i j).left p k = (C.prepare i j).u p := by
      unfold Cache.left
      simp only [Matrix.of_apply]
      exact congrArg (fun (f : Outer F r n) => f.u p) (new_get (b:=b) (L:=L) v)
    rw [eq]
    simpa only [← v] using U p p.isLt lane


private theorem before_ready (H : Mirror.Ready e C s hL hb raw) :
    Mirror.Ready e C (execute before s) hL hb raw where
  packed := ⟨anchors_before H.packed.anchors,H.packed.active,H.packed.room,
    H.packed.base,⟨H.packed.factors.left,H.packed.factors.right⟩⟩
  fit := H.fit
  old := fun p => Word.Cells.congr (s:=s) (t:=execute before s) rfl (H.old p)
  tables := ⟨H.tables.sub,H.tables.add,H.tables.mul,H.tables.inv⟩

theorem execute_append (H : Mirror.Ready e C s hL hb raw)
    (leave : s.reg 103 = word b i.val) (ent : s.reg 239 = word b (j.val/L))
    (lane : s.reg 240 = word b (j.val%L)) (hk : kOf C ≤ r) :
    ∃ t, Exec (code e) s (ticks q r (kOf C)) t ∧ RegFrame s t ∧
      UWrite.RawPrefix e t C i j (area raw q r n L) r ∧
      UWrite.PlanePrefix e t C i j (area raw q r n L) r ∧
      UFrame (area raw q r n L) q r (kOf C) s t := by
  obtain ⟨v,run,rw',pw',fr,_,_,_⟩ := UCall.ready (before_ready H) leave ent lane hk
  exact ⟨execute after v,.seq (block_exec before s) (.seq run (block_exec after v)),
    keeps run,rw',pw',fr⟩

theorem old_ready (H : Mirror.Ready e C s hL hb raw) (hk : kOf C ≤ r) (reg : RegFrame s t)
    (fr : UFrame (area raw q r n L) q r (kOf C) s t) : Mirror.Ready e C t hL hb raw :=
  ⟨⟨anchors H.packed.anchors reg,(reg 85 (by decide) (by decide) (by decide)).trans H.packed.active,
    H.packed.room,same_base H hk fr,⟨same_left H hk fr,
      same_right H.packed.factors.right H hk (hk.trans (Nat.le_succ _)) fr⟩⟩,H.fit,same_raw_cells H hk fr,rom_eq H hk fr⟩

def advance : List Op := [.lit 203 1,.alu .add 85 85 203]
def commit (e : F ≃ Fin q) := Cmd.seq (code e) (block advance)

def RegFrameExceptCount (s t : State b) : Prop :=
  ∀ z : Reg, Saved z → z ≠ 200 → z ≠ 201 → z ≠ 85 → t.reg z = s.reg z

private theorem keeps_advance (z : Reg) (ha : Saved z) (hc : z ≠ 85) :
    Rows.saves z (block advance) = true := by
  have hn : z ≠ 203 := by
    intro h; subst z; exact (show ¬Saved 203 by decide) ha
  simp [advance,block,Rows.saves,Rows.silent,hn,hc]

theorem step (H : Mirror.Ready e C s hL hb raw)
    (leave : s.reg 103 = word b i.val) (ent : s.reg 239 = word b (j.val/L))
    (lane : s.reg 240 = word b (j.val%L)) (hk : kOf C ≤ r)
    (R : RightOf e (pushed C i j) s raw L) :
    ∃ t, Exec (commit e) s (ticks q r (kOf C)+2) t ∧
      Mirror.Ready e (pushed C i j) t hL hb raw ∧
      UFrame (area raw q r n L) q r (kOf C) s t ∧ RegFrameExceptCount s t := by
  obtain ⟨v,run,reg,ru,pu,fr⟩ := execute_append H leave ent lane hk
  let t := execute advance v
  have eo := block_exec advance v
  have H' := old_ready H hk reg fr
  have keep : RegFrameExceptCount s t := fun z h a b c =>
    (Rows.saved eo z (keeps_advance z h c)).trans (reg z h a b)
  have A : Anchors t (geom b raw q r n L) r (Rows.parts n L) := by
    have p := H.packed.anchors
    constructor
    all_goals rw [keep _ (by decide) (by decide) (by decide) (by decide)]
    all_goals first | exact p.offset | exact p.left | exact p.left_stride |
      exact p.right | exact p.right_stride | exact p.dest | exact p.rows |
      exact p.scratch | exact p.dst_stride | exact p.count
  have count : t.reg 85 = word b (pushed C i j).history.length := by
    change Bin.eval .add (v.reg 85) (word b 1) = _
    rw [H'.packed.active,wAdd,up_length]
  have pushed_k : (pushed C i j).history.length ≤ r+1 := by
    rw [up_length]; omega
  have room := H.packed.room
  refine ⟨t,.seq run eo,⟨⟨A,count,⟨room.rows,?_,room.rightStride,room.dstStride,
    room.leftFit,right_fit pushed_k hL,room.dstFit,room.scratchFit⟩,?_,?_
    ⟩,H.fit,pushed_raw H hk fr ru,rom_eq H hk fr⟩,fr,keep⟩
  · exact Nat.mul_le_mul_right q pushed_k
  · intro p j
    have old := H'.packed.base p j
    simp only [Nat.not_lt_zero,ite_false] at old ⊢
    exact old
  · exact ⟨pushed_left H hk fr pu,same_right R H hk pushed_k fr⟩

theorem cost_bound (q r k : ℕ) (hr : 0 < r) :
    ticks q r k+2 ≤ (121+15*q)*r*(k+1) := by
  have h := UCall.cost_bound q r k hr
  have g : 1 ≤ r*(k+1) := Nat.mul_pos hr (Nat.succ_pos _)
  have a : 6 ≤ 6*(r*(k+1)) := by simpa using Nat.mul_le_mul_left 6 g
  unfold ticks
  rw [show (121+15*q)*r*(k+1) = (115+15*q)*r*(k+1)+6*(r*(k+1)) by ring]
  omega

end WMI.PivotCache.URefine
