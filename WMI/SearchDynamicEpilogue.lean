import WMI.SearchDynamicPrologue

/-! Transfer the native directory and archived seed tape into the fixed
recursive interpreter ABI. No old descriptor nor host-generated code is
read. The final instructions write registers only. -/
namespace WMI.Search.Build.Rebase.DynamicLayout
open WMI.RAM WMI.Search WMI.Packed.Rows WMI.Packed.Walk
open WMI.Search.Nested.Dispatch WMI.Search.Trials
open WMI.PivotCache.Seed WMI.GX.Net.Lane
variable {caps : Bool→ℕ}
variable {b r n a H h g p : ℕ} {s t : State b} {J : Trials.Job} {seeds : List Seed}

structure Anchor (s : State b) (r n a g h : ℕ) : Prop where
  start : s.reg 36=word b (entry b r n a g h+count r (Keys r n) b+dist r)
  step : s.reg 37=word b (step r (Keys r n) b (Window b r n) g)
  total : s.reg 39=word b (Cuts.total r)
  extent : s.reg 140=word b (PanelLease.extent (Window b r n) g)
  dist : s.reg 155=word b (dist r)
  lo : s.reg 158=word b (entry b r n a g h)

theorem After.anchor (P : After s r n a H g h) : Anchor s r n a g h :=
  ⟨P.start,P.step,P.S.total,P.span,P.G.dist,P.G.lo⟩

theorem Anchor.keep (P : Anchor s r n a g h) (f : ∀ i : Reg,
    i=36 ∨ i=37 ∨ i=39 ∨ i=140 ∨ i=155 ∨ i=158 → t.reg i=s.reg i) :
    Anchor t r n a g h :=
  ⟨(f _ (by decide)).trans P.start,(f _ (by decide)).trans P.step,
    (f _ (by decide)).trans P.total,(f _ (by decide)).trans P.extent,
    (f _ (by decide)).trans P.dist,(f _ (by decide)).trans P.lo⟩

def finish : List Op :=
  [.mov 40 37,.alu .add 41 140 140,.lit 180 8,.alu .mul 42 180 130,
   .lit 180 30,.alu .mul 43 180 130,.alu .add 43 158 43,
   .lit 180 62,.alu .mul 44 180 130,.alu .add 44 158 44,
   .mov 45 158,.mov 52 39,.mov 50 36,.alu .sub 51 36 155,
   .lit 142 3,.alu .add 142 165 142,.load 142 142,
   .lit 152 4,.alu .add 152 165 152,.load 152 152]

def epilogue : Cmd := .seq (block dimensions) (block finish)

structure Limits (b r n a g h : ℕ) : Prop where
  bits : 1<b
  fit : 6*Cuts.total r<2^b
  limit : entry b r n a g h+extent r (Keys r n) b (Window b r n) g<2^b

theorem Limits.from (keys : ℕ→ℕ) (twins : ℕ→ℕ→Dual.Twin b)
    (F : Fits (physical r (Keys r n) (Window b r n) g (a+5) keys twins) J (mass r (Keys r n)))
    (bj : J.base=a+5) (le : h≤J.r) : Limits b r n a g h := by
  have hh := F.high le
  have w := F.lease
  rw [extent_eq,F.order,bj] at hh
  change a+5+stride r (Keys r n) b (Window b r n) g*h+extent r (Keys r n) b (Window b r n) g+
    2*mass r (Keys r n)≤J.queue at hh
  exact ⟨F.bits,F.span,by unfold entry;omega⟩

theorem native_directory (keys : ℕ→ℕ) (twins : ℕ→ℕ→Dual.Twin b)
    (cuts : List ℕ) (fallback : ℕ)
    (src : Cuts.Image s (entry b r n a g h) (entry b r n a g h+headerDelta r (Keys r n))
      (headerStride r (Keys r n) b) cuts)
    (rows : cuts.length=Cuts.total r)
    (agrees : ∀ i : ℕ, keys i=(cuts[i]?).getD fallback)
    (adr : ∀ δ i, (twins δ i).addr=a+5+δ+headerDelta r (Keys r n)+i*headerStride r (Keys r n) b) :
    let G := (physical r (Keys r n) (Window b r n) g (a+5) keys twins).mobile (a+5) h
    ∀ i < 2^G.height, s.mem (word b (G.geometry+2*i))=word b (G.cut i) ∧
      s.mem (word b (G.geometry+2*i+1))=word b (G.twin i).addr := by
  intro G i hi
  have x : i<cuts.length := by rw [rows];exact hi
  obtain ⟨A,B⟩ := src.index i x
  have K : G.cut i=cuts[i] := by
    change keys i=_
    rw [agrees,List.getElem?_eq_getElem x,Option.getD_some]
  have T : (G.twin i).addr=entry b r n a g h+headerDelta r (Keys r n)+i*headerStride r (Keys r n) b :=
    mobile_addr keys twins adr
  exact ⟨by rw [K];exact A,by rw [T];exact B⟩

theorem final_saved (x : Reg) (k : Keep x) (different : x≠52) :
    saves x epilogue=true := by
  unfold Keep Trials.shield at k
  rcases k with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | decide | exact (different rfl).elim

theorem finish_exec (keys : ℕ→ℕ) (twins : ℕ→ℕ→Dual.Twin b)
    (pins : Anchor s r n a g h)
    (ar : Archive J s p seeds) (aj : J.header=a)
    (rows : s.mem (word b 0)=word b r) (cols₀ : s.mem (word b 1)=word b n)
    (bounds : Limits b r n a g h)
    (place : J.base=a+5)
    (cap₀ : s.reg 90=word b (caps false)) (cap₁ : s.reg 91=word b (caps true))
    (capFit : ∀ i, caps i<2^b)
    (dir : let G := (physical r (Keys r n) (Window b r n) g (a+5) keys twins).mobile (a+5) h
      ∀ i < 2^G.height, s.mem (word b (G.geometry+2*i))=word b (G.cut i) ∧
      s.mem (word b (G.geometry+2*i+1))=word b (G.twin i).addr) :
    let D := physical r (Keys r n) (Window b r n) g (a+5) keys twins
    let G := D.mobile (a+5) h
    ∃ t, Exec epilogue s 28 t ∧ t.mem=s.mem ∧
      (∀ z, Trials.shield z → t.reg z=s.reg z) ∧
      Source G t (D.start (a+5) h) (D.pc (a+5) h) ∧
      Initial t p (D.pc (a+5) h) seeds caps := by
  intro D G
  let v := execute dimensions s
  let t := execute finish v
  have same : t.mem=s.mem := rfl
  have E : Exec epilogue s 28 t := .seq (block_exec _ _) (block_exec _ _)
  have Dim := dimensions_exact (a:=a) rows cols₀ (by rw [←aj];exact ar.header.ptr)
  have hand (x : Reg) (h : Keep x) (n : x≠52) := saved E x (final_saved x h n)
  have start : D.start (a+5) h=entry b r n a g h+count r (Keys r n) b+dist r := rfl
  have pc : D.pc (a+5) h=entry b r n a g h+count r (Keys r n) b := rfl
  have gstep : G.step=step r (Keys r n) b (Window b r n) g := rfl
  have hN : G.n=Keys r n := rfl
  have hH : G.height=Cuts.height r := rfl
  have geom : G.geometry=entry b r n a g h := rfl
  have spanRoom : D.start (a+5) h<2^b := by
    rw [start]
    exact Nat.lt_of_le_of_lt (by unfold extent;omega) bounds.limit
  have plen := ar.room
  have plow := ar.endAt
  have abase : a+5 ≤ entry b r n a g h := Nat.le_add_right _ _
  refine ⟨t,E,same,(fun z hz=>hand _ (.inl hz) (by rintro rfl;exact (by unfold Trials.shield;decide : ¬Trials.shield 52) hz)),
    ⟨pins.step,?_,?_,?_,?_,pins.lo,pins.total,pins.start,?_,bounds.bits,bounds.fit,?_,?_,?_,?_,?_⟩,
    ⟨?_,?_,?_,?_,(hand _ (.inr (.inl rfl)) (by decide)).trans cap₀,
      (hand _ (.inr (.inr (.inl rfl))) (by decide)).trans cap₁,capFit⟩⟩
  · change Bin.eval .add (s.reg 140) (s.reg 140)=_
    rw [pins.extent,wAdd]
    change word b (_+_)=word b (2*PanelLease.extent _ _)
    rw [Nat.two_mul]
  · change Bin.eval .mul (word b 8) (v.reg 130)=_
    rw [Dim.keys,wMul,hN]
  · change Bin.eval .add (s.reg 158) (Bin.eval .mul (word b 30) (v.reg 130))=_
    rw [pins.lo,Dim.keys,wMul,wAdd,mobile_atoms,entry]
  · change Bin.eval .add (s.reg 158) (Bin.eval .mul (word b 62) (v.reg 130))=_
    rw [pins.lo,Dim.keys,wMul,wAdd,mobile_ranks,entry]
  · change Bin.eval .sub (s.reg 36) (s.reg 155)=_
    rw [pins.start,pins.dist,←start,wSub (by exact spanRoom) (by rw [start];omega),start,pc,Nat.add_sub_cancel]
  · rw [hN,gstep]
    unfold step
    omega
  · rw [geom,pc,hH]
    unfold count headerStride Cuts.total
    have mul := Nat.mul_le_mul_right (2^Cuts.height r) (show
      2≤105+2*(2*(Keys r n+b)+Keys r n*(planes r+1)) by omega)
    omega
  · simpa [same] using dir
  · rw [pc,start,hH]
    unfold dist
    omega
  · rw [Build.atEnd,start,gstep,hH]
    have H := bounds.limit
    unfold extent at H
    rw [Nat.add_mul,Nat.one_mul] at H
    omega
  · change s.mem (Bin.eval .add (s.reg 165) (word b 3))=_
    rw [ar.header.ptr,wAdd,ar.pos]
  · change s.mem (Bin.eval .add (s.reg 165) (word b 4))=_
    rw [ar.header.ptr,wAdd,ar.count]
  · exact seed_low ar.packed (a:=a+5) (by omega) (by omega) (fun _ _=>congrFun same _)
  · rw [pc]
    omega

end WMI.Search.Build.Rebase.DynamicLayout

