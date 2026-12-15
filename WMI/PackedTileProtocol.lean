import WMI.PackedTilePure

/-! Instantiate all three native traversal invariants with actual
q-plane prefix values. Every innermost visit is the physical
gather/accelerated multiplication/scatter command. -/
namespace WMI.Packed.Tile
open WMI.RAM WMI.PivotCache
noncomputable section
set_option maxHeartbeats 280000
variable {F : Type} [Field F] {b q p k w U V C tmp tile lease u D arch : ℕ}
variable {entry : State b} {enc : F ≃ Fin q} {inner : Cmd} {α time : ℝ}

def TileFee (q u : ℕ) (α time : ℝ) : ℕ :=
  ⌈(time+(96+25*q+12*q*q:ℕ))*(u:ℝ)^α⌉₊

structure AllFits (b q p k w U V C tmp tile lease u D arch : ℕ) : Prop where
  room : WholeRoom b q p k w U V C tmp tile lease
  rowPos : 0<p
  cap : 0<u
  depth : D=Tile.depth u
  archive : C+p*w*q≤arch
  archiveEnd : arch≤tmp
  rightPitch : w*q<2^b
  leftPitch : k*q<2^b

variable (enc entry)

def RowState (p k w U V C tmp tile lease arch u D : ℕ) (i : ℕ) (s : State b) :=
  Carry entry s p k w U V C tmp tile lease arch u D ∧
  Exact enc entry s U V C (stripDone k i) p k w

structure ColState (p k w U V C tmp tile lease arch u D : ℕ) (i j : ℕ) (s : State b) : Prop where
  carry : Carry entry s p k w U V C tmp tile lease arch u D
  row : rowAxis.Prepared s i (p-i) u
  value : Exact enc entry s U V C (panelDone k i (min (p-i) u) j) p k w
  rowRange : i≤p

structure SubState (p k w U V C tmp tile lease arch u D : ℕ) (i j h : ℕ) (s : State b) : Prop where
  carry : Carry entry s p k w U V C tmp tile lease arch u D
  row : rowAxis.Prepared s i (p-i) u
  col : columnAxis.Prepared s j (w-j) u
  value : Exact enc entry s U V C (prefixDone k i (min (p-i) u) j (min (w-j) u) h) p k w
  rowRange : i≤p
  colRange : j≤w

variable {enc entry}

def exactProtocol (G : AllFits b q p k w U V C tmp tile lease u D arch)
    (high : PanelKernel.High inner) (kernel : LocalFamily enc inner b u tile lease α time)
    (exp : 2≤α) (text : (accumulateCode enc inner).span<2^b) :
    Protocol (issue enc inner) p k w u D (TileFee q u α time) b where
  row := fun i _ s => RowState (enc:=enc) (entry:=entry) p k w U V C tmp tile lease arch u D i s
  col := fun i j _ s => ColState (enc:=enc) (entry:=entry) p k w U V C tmp tile lease arch u D i j s
  sub := fun i j h _ s => SubState (enc:=enc) (entry:=entry) p k w U V C tmp tile lease arch u D i j h s
  rowEnter := by
    intro i m n s t pos sum I E shape
    let v := execute columnStart t
    have keep := I.1.pure (Axis.choose_mem E)
      (fun z hz => Rows.saved E z (Axis.core_choose hz).1)
    have V := keep.pure (show v.mem=t.mem from rfl)
      (fun z hz => Rows.saved (block_exec columnStart t) z (core_start hz).1)
    have M : v.mem=s.mem := (show v.mem=t.mem from rfl).trans (Axis.choose_mem E)
    refine ⟨⟨rfl,keep.static.cols,keep.pins.col⟩,V,?_,?_,by omega⟩
    · have hm : p-i=m := by omega
      rw [hm]
      exact Axis.prepared_keep shape rfl rfl rfl rfl
    · rw [panel_initial]
      exact I.2.pure M
  rowLeave := by
    intro i m s pos sum I
    have hm : p-i=m := by omega
    have mat : Exact enc entry s U V C (stripDone k (i+min m u)) p k w := by
      intro l A B la rb ri cj
      have J := I.value l A B la rb ri cj
      simpa only [panel_complete cj.isLt,hm] using J
    have kept := I.carry.pure (show (execute rowAxis.advance s).mem=s.mem from rfl)
      (fun z hz => Rows.saved (block_exec _ _) z (Axis.core_advance hz).1)
    refine ⟨?_,kept,mat.pure rfl⟩
    rw [← hm]
    exact I.row
  colEnter := by
    intro i j m n s t pos sum I E shape
    let v := execute depthStart t
    have keep := I.carry.pure (Axis.choose_mem E)
      (fun z hz => Rows.saved E z (Axis.core_choose hz).2.1)
    have V := keep.pure (show v.mem=t.mem from rfl)
      (fun z hz => Rows.saved (block_exec depthStart t) z (core_start hz).2)
    have M : v.mem=s.mem := (show v.mem=t.mem from rfl).trans (Axis.choose_mem E)
    refine ⟨⟨rfl,keep.static.depth,keep.pins.depth⟩,V,?_,?_,?_,I.rowRange,by omega⟩
    · apply Axis.prepared_keep I.row <;> apply Rows.saved E <;> decide
    · have hm : w-j=m := by omega
      rw [hm]
      exact Axis.prepared_keep shape rfl rfl rfl rfl
    · rw [prefix_initial]
      exact I.value.pure M
  colLeave := by
    intro i j m s pos sum I
    have hm : w-j=m := by omega
    have mat := I.value
    rw [prefix_complete,hm] at mat
    have kept := I.carry.pure (show (execute columnAxis.advance s).mem=s.mem from rfl)
      (fun z hz => Rows.saved (block_exec _ _) z (Axis.core_advance hz).2.1)
    refine ⟨?_,kept,?_,mat.pure rfl,I.rowRange⟩
    · rw [← hm];exact I.col
    · apply Axis.prepared_keep I.row <;> apply Rows.saved (block_exec (columnAxis.advance) s) <;> decide
  issue := by
    intro i j h m n s t pos sum I E shape
    let a := min (p-i) u
    let c := min (w-j) u
    let d := min m D
    have row := I.row
    have col := I.col
    have static := I.carry.pure (Axis.choose_mem E)
      (fun z hz => Rows.saved E z (Axis.core_choose hz).2.2)
    have rowT : rowAxis.Prepared t i (p-i) u := by
      apply Axis.prepared_keep row <;> apply Rows.saved E <;> decide
    have colT : columnAxis.Prepared t j (w-j) u := by
      apply Axis.prepared_keep col <;> apply Rows.saved E <;> decide
    have rlim : i≤p := I.rowRange
    have clim : j≤w := I.colRange
    have dims : Slice p k w i j h a d c := by
      refine ⟨?_,?_,?_⟩
      · have := Nat.min_le_left (p-i) u
        omega
      · have := Nat.min_le_left m D
        omega
      · have := Nat.min_le_left (w-j) u
        omega
    have H : Current t i j h a d c u :=
      ⟨rowT.cursor.offset,rowT.size,rowT.cursor.cap,colT.cursor.offset,colT.size,shape.cursor.offset,shape.size⟩
    have prev : Exact enc entry t U V C (prefixDone k i a j c h) p k w := by
      exact I.value.pure (Axis.choose_mem E)
    have dr : d≤Tile.depth u := (Nat.min_le_right m D).trans_eq G.depth
    have pd : d*q<2^b := (Nat.mul_le_mul_right q (by have := dims.inner;omega)).trans_lt G.leftPitch
    have pc : c*q<2^b := (Nat.mul_le_mul_right q (by have := dims.cols;omega)).trans_lt G.rightPitch
    obtain ⟨v,bill,go,fee,kept,after,mat⟩ := real_step high kernel static prev H G.room dims
      (Nat.min_le_right _ _) (Nat.min_le_right _ _) dr G.cap pd pc G.archive G.archiveEnd text
    have pay : bill≤TileFee q u α time := by
      have bound := final_fee (q:=q) (p:=a) (k:=d) (w:=c) (time:=time) (α:=α) exp
        G.cap (Nat.min_le_right _ _) (dr.trans (Nat.sqrt_le_self u)) (Nat.min_le_right _ _)
      have P : 1≤(u:ℝ)^α := Real.one_le_rpow (by exact_mod_cast G.cap) (by linarith)
      have eq : ((28+inputTicks q a d c+2+PlaneRect.rectCost q a c:ℕ):ℝ)=
          28+((inputTicks q a d c+2+PlaneRect.rectCost q a c:ℕ):ℝ) := by push_cast;ring
      have z : ((bill+1:ℕ):ℝ)≤(time+(96+25*q+12*q*q:ℕ))*(u:ℝ)^α := by
        rw [eq] at fee
        have R := mul_le_mul_of_nonneg_left P (show (0:ℝ)≤28 by norm_num)
        push_cast at bound fee ⊢
        linarith only [bound,fee,R]
      exact (Nat.le_succ bill).trans (by exact_mod_cast z.trans (Nat.le_ceil _))
    have vD : depthAxis.Prepared v h m D := by
      apply Axis.prepared_keep shape <;> apply kept <;> decide
    have vR : rowAxis.Prepared v i (p-i) u := by
      apply Axis.prepared_keep rowT <;> apply kept <;> decide
    have vC : columnAxis.Prepared v j (w-j) u := by
      apply Axis.prepared_keep colT <;> apply kept <;> decide
    refine ⟨v,bill,go,pay,vD,?_⟩
    · let x := execute depthAxis.advance v
      have qR : rowAxis.Prepared x i (p-i) u := by
        apply Axis.prepared_keep vR <;> apply Rows.saved (block_exec _ _) <;> decide
      have qC : columnAxis.Prepared x j (w-j) u := by
        apply Axis.prepared_keep vC <;> apply Rows.saved (block_exec _ _) <;> decide
      have tail := after.pure (show x.mem=v.mem from rfl)
        (fun z hz => Rows.saved (block_exec _ _) z (Axis.core_advance hz).2.2)
      exact ⟨tail,qR,qC,mat.pure rfl,rlim,clim⟩

end
end WMI.Packed.Tile
