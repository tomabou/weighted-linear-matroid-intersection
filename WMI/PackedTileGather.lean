import WMI.PackedDispatch
import WMI.PivotGatherReady
import WMI.PivotPlaneRect
import WMI.PackedTileTariff

/-! A thin multiplication tile obtains both operands by charged packed
rectangular copies. Physical sources can be an arbitrary row-stride slice
of a larger rectangle, and the result is added in place to a row-stride
destination, permitting repeated interior (history-depth) tiles. -/
namespace WMI.Packed.Tile
open WMI.RAM WMI.Packed.Walk WMI.PivotCache
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {b q p k w : ℕ} {e : F ≃ Fin q} {s t : State b}
  {off : Word b} {X Y bank u a ad c cd : ℕ}

structure Ports (s : State b) (a ad c cd : ℕ) : Prop where
  lhs : s.reg 230=word b a
  lhsStride : s.reg 231=word b ad
  rhs : s.reg 232=word b c
  rhsStride : s.reg 233=word b cd

def preCopy (q : ℕ) : List Op :=
  [.lit 197 q,.lit 186 1,.mov 180 230,.mov 182 231,
    .alu .mul 181 124 197,.alu .add 181 255 181,
    .alu .mul 185 128 197,.mov 183 185,.mov 184 127,
    .mov 191 232,.mov 193 233,.alu .mul 192 125 197,.alu .add 192 255 192,
    .alu .mul 196 129 197,.mov 194 196,.mov 195 128]

def inputs (q : ℕ) := Cmd.seq (block (preCopy q)) Gather.gather

def inputTicks (q p k w : ℕ) := 24+9*(p+k)+7*q*(p*k+k*w)

theorem input_saves (q : ℕ) (z : Reg) (hz : z.val<180 ∨ 197<z.val) :
    Rows.saves z (inputs q)=true := by
  have ne (i : Reg) (hi : 180 ≤ i.val ∧ i.val ≤ 197) : z≠i := by intro eq;subst z;omega
  simp [inputs,preCopy,Gather.gather,Gather.rightSetup,Gather.copy,Gather.row,Gather.seed,
    Gather.next,Gather.line,Gather.body,block,Rows.saves,Rows.silent,
    ne 180 (by decide),ne 181 (by decide),ne 182 (by decide),ne 183 (by decide),
    ne 184 (by decide),ne 185 (by decide),ne 186 (by decide),ne 187 (by decide),ne 188 (by decide),
    ne 189 (by decide),ne 190 (by decide),ne 191 (by decide),ne 192 (by decide),ne 193 (by decide),
    ne 194 (by decide),ne 195 (by decide),ne 196 (by decide),ne 197 (by decide)]

omit [Field F] in
theorem inputs_exec (A : Call.Args s off bank u X Y p k w) (D : Ports s a ad c cd)
    (RA : Gather.Room b a (off.val+X*q) ad (k*q) p (k*q))
    (RB : Gather.Room b c (off.val+Y*q) cd (w*q) k (w*q))
    (sep : Gather.Separated (off.val+X*q) (k*q) p (k*q) c (off.val+Y*q) cd (w*q) k (w*q)) :
    ∃ t, Exec (inputs q) s (inputTicks q p k w) t ∧ Call.Args t off bank u X Y p k w ∧
      (∀ (l : Fin b) (U : Matrix (Fin p) (Fin k) F) (V : Matrix (Fin k) (Fin w) F),
        Call.RowsAt e s l a ad U → Call.RowsAt e s l c cd V →
        Call.InMatrix e t off l X U ∧ Call.InMatrix e t off l Y V) ∧
      (∀ z : Word b, (z.val<off.val+X*q ∨ off.val+X*q+p*(k*q)≤z.val) →
        (z.val<off.val+Y*q ∨ off.val+Y*q+k*(w*q)≤z.val) → t.mem z=s.mem z) := by
  let v := execute (preCopy q) s
  have lr : v.reg 181=word b (off.val+X*q) := by
    change Bin.eval .add (s.reg 255) (Bin.eval .mul (s.reg 124) (word b q))=_
    rw [A.offset,A.left,wMul]
    simpa only [word_round] using (wAdd (b:=b) off.val (X*q))
  have rr : v.reg 192=word b (off.val+Y*q) := by
    change Bin.eval .add (s.reg 255) (Bin.eval .mul (s.reg 125) (word b q))=_
    rw [A.offset,A.right,wMul]
    simpa only [word_round] using (wAdd (b:=b) off.val (Y*q))
  have lw : v.reg 185=word b (k*q) := by
    change Bin.eval .mul (s.reg 128) (word b q)=_
    rw [A.inner,wMul]
  have rw' : v.reg 196=word b (w*q) := by
    change Bin.eval .mul (s.reg 129) (word b q)=_
    rw [A.columns,wMul]
  have L : Gather.Ready v a (off.val+X*q) ad (k*q) p (k*q) :=
    ⟨D.lhs,lr,D.lhsStride,lw,A.rows,lw,rfl⟩
  have R : Gather.RightArgs v c (off.val+Y*q) cd (w*q) k (w*q) :=
    ⟨D.rhs,rr,D.rhsStride,rw',A.inner,rw'⟩
  obtain ⟨t,E,l,r,f⟩ := Gather.two L RA R RB sep
  have ex : Exec (inputs q) s (inputTicks q p k w) t := by
    rw [show inputTicks q p k w=16+(Gather.ticks p (k*q)+6+Gather.ticks k (w*q)) by
      unfold inputTicks Gather.ticks;ring]
    exact .seq (block_exec _ _) E
  have save (z : Reg) (hz : z.val<180 ∨ 197<z.val) : t.reg z=s.reg z :=
    Rows.saved ex z (input_saves q _ hz)
  refine ⟨t,ex,?_,?_,?_⟩
  · constructor
    all_goals rw [save _ (by decide)]
    all_goals first | exact A.offset | exact A.alphabet | exact A.scale | exact A.left |
      exact A.right | exact A.rows | exact A.inner | exact A.columns
  · intro lane U V Lu Rv
    constructor
    · intro i j z
      have out := Lu i j z
      rw [hit,RowMajor.slot_word] at out ⊢
      change (t.mem (word b (off.val+X*q+i.val*(k*q)+j.val*q+(e z).val))).val.testBit lane.val=true ↔ _
      rw [show off.val+X*q+i.val*(k*q)+j.val*q+(e z).val=
        off.val+X*q+i.val*(k*q)+(j.val*q+(e z).val) by ring,l i.val i.isLt _ ?_]
      · simpa only [Nat.add_assoc,show v.mem=s.mem from rfl] using out
      · have z' := (e z).isLt
        have h := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
        rw [Nat.succ_mul] at h
        omega
    · intro i j z
      have out := Rv i j z
      rw [hit,RowMajor.slot_word] at out ⊢
      change (t.mem (word b (off.val+Y*q+i.val*(w*q)+j.val*q+(e z).val))).val.testBit lane.val=true ↔ _
      rw [show off.val+Y*q+i.val*(w*q)+j.val*q+(e z).val=
        off.val+Y*q+i.val*(w*q)+(j.val*q+(e z).val) by ring,r i.val i.isLt _ ?_]
      · simpa only [Nat.add_assoc,show v.mem=s.mem from rfl] using out
      · have z' := (e z).isLt
        have h := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
        rw [Nat.succ_mul] at h
        omega
  · intro z hL hR
    apply f z
    · intro j hj
      have x := Nat.mul_le_mul_right (k*q) (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at x
      rcases hL with h | h
      · exact Or.inl (h.trans_le (Nat.le_add_right _ _))
      · exact Or.inr (by omega)
    · intro j hj
      have x := Nat.mul_le_mul_right (w*q) (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at x
      rcases hR with h | h
      · exact Or.inl (h.trans_le (Nat.le_add_right _ _))
      · exact Or.inr (by omega)

end WMI.Packed.Tile
