import WMI.SearchTallMask

/-!
# Source-lane assembly on arbitrary, data-dependent caller lists

The command uses the actual call count r224. It copies, transposes
and tail-masks a compact a×k rectangle, preserving the order and
multiplicity of the selected slot IDs.
-/
namespace WMI.Search.Gather.Tall
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {b q H k a x y src stride line table d tile buf p : ℕ} {s t u : State b}
variable {K : Type} {enc : K ≃ Fin q} {ids : ℕ → ℕ} {hb : 2^H≤b}
variable {X : Fin a → Fin k → K}
variable [Zero K]

def turn (q : ℕ) := Cmd.seq (block (transposeArgs q)) (Planes.code q)
def code (enc : K ≃ Fin q) := Cmd.seq (copy q)
  (.seq (turn q) (.seq (block (transposeArgs q)) (TailRows.cold enc)))
def ticks (q a k H : ℕ) := copyTicks q a k H + 8 + q*Planes.costPlane a k H+8+15+(13+6*q)*k

theorem setup_saves (q : ℕ) (i : Reg) (hi : Saved i) :
    Rows.saves i (block (transposeArgs q))=true := by
  have ne (r : Reg) (hr : r.val<63) : i≠r := by rintro rfl;unfold Saved at hi;omega
  simp [transposeArgs,block,Rows.saves,Rows.silent,ne 6 (by decide),ne 7 (by decide),
    ne 8 (by decide),ne 9 (by decide),ne 12 (by decide),ne 13 (by decide),ne 16 (by decide),
    ne 17 (by decide)]

theorem turn_saves (q : ℕ) (i : Reg) (hi : Saved i) :
    Rows.saves i (turn q)=true := by
  rw [turn,Rows.saves,setup_saves q i hi,
    ReverseRefresh.transpose_saves q i (by unfold ReverseRefresh.Stable;unfold Saved at hi;omega)]
  rfl

theorem saves (i : Reg) (hi : Saved i) (lo : i.val<232) :
    Rows.saves i (code enc)=true := by
  have ne (r : Reg) (hr : 232≤r.val) : i≠r := by rintro rfl;omega
  simp [code,Rows.saves,copy_preserves q i hi,turn_saves q i hi,setup_saves q i hi,
    TailRows.cold,TailRows.prepare,TailRows.code,TailRows.advance,block,Rows.silent,
    Tail.saves enc i (by omega),ne 232 (by decide),ne 233 (by decide),
    ne 234 (by decide),ne 236 (by decide),ne 237 (by decide),ne 238 (by decide),
    ne 239 (by decide),ne 240 (by decide),ne 241 (by decide)]

def Frame (s t : State b) (buf d tile q H a k : ℕ) :=
  ∀ z : Word b, (z.val<buf ∨ buf+a*Rows.stride k q (2^H)≤z.val) →
    (z.val<d ∨ Planes.endDst d q H a k≤z.val) →
    (z.val<tile ∨ tile+2^H≤z.val) → t.mem z=s.mem z

theorem output_size (d q H a k : ℕ) : d+k*Rows.stride a q (2^H) ≤ Planes.endDst d q H a k := by
  have mul := Nat.mul_le_mul_right (Rows.stride a q (2^H)) (Rect.cover k _ (Nat.two_pow_pos H))
  change _≤d+(Rows.parts k (2^H)*2^H+1)*Rows.stride a q (2^H)+q
  rw [Nat.succ_mul];omega

theorem execute_code (A : Args s src stride line table buf d tile H a k)
    (R : Planes.Room b q buf d tile H a k)
    (room : IndexCopy.RectRoom b q src line table stride q buf a (Rows.parts k (2^H)) ids id)
    (ri : IndexCopy.Index s line a ids) (ci : IndexCopy.Index s table (Rows.parts k (2^H)) id)
    (I : source enc s src stride H R.lanes ids X) (ha : 0<a) :
    ∃ t steps, Exec (code enc) s steps t ∧ steps≤ticks q a k H ∧
      Frame s t buf d tile q H a k ∧ Full enc t d H X ∧
      ∀ i : Reg, Saved i → i.val<232 → t.reg i=s.reg i := by
  obtain ⟨u,copyRun,low,A',input⟩ := selected A R room ri ci I
  obtain ⟨v,j,core,cost,middle,out⟩ :=
    Planes.field_exec enc (transpose_ready A') R X input
  have trans : Exec (turn q) u (8+j) v := .seq (block_exec _ _) core
  have A'' := A'.frame (fun i hi => Rows.saved trans _ (turn_saves _ i hi))
  obtain ⟨t,l,mask,price,last,done⟩ := mask_exec (transpose_ready A'') R ha out
  have run : Exec (code enc) s (copyTicks q a k H+(8+j+(8+l))) t :=
    .seq copyRun (.seq trans (.seq (block_exec _ _) mask))
  refine ⟨_,_,run,by unfold ticks;omega,?_,done,fun i hi h => Rows.saved run _ (saves i hi h)⟩
  intro z hz hd ht
  have hi := output_size d q H a k
  unfold Rows.stride at hi
  exact (last _ (by omega)).trans ((middle _ hd ht).trans (low _ hz))

end WMI.Search.Gather.Tall
