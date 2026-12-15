import WMI.SearchNumericRoom
import WMI.PivotReverseMove

/-!
# Surviving a walk of the RAM controller

Only actual low cells of the two cache images have to survive. No
anchor or kernel pointer is required to survive the traversal.
-/
namespace WMI.Search.Gather.Numeric
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.Packed WMI.PivotCache WMI.PivotCache.CrossBlock
variable {b h q a p k w d z n m L valid addr amount off fee : ℕ} {s t u origin : State b}
variable {side permute : Bool} {ids : ℕ → ℕ} {ys : List Packet} {f : Frozen}
variable {B : Panel b} {M : Meta} {rows : Node → ℕ}
variable {K : Type} [Field K] {enc : K ≃ Fin q} {op : Cmd}
variable {T : Warp} {N space : ℕ} {α time : ℝ} {inner : Cmd}
variable {D : Cache K n ((p+1)*L)}
open WMI.PivotCache.PlaneFlush
variable {r c raw before base up : ℕ} {C : Cache K r c}
variable {hL : 0<L} {hb : L≤b}

structure Live (enc : K ≃ Fin q) (C : Cache K r c) (s : State b)
    (hL : 0<L) (hb : L≤b) (raw : ℕ) : Prop where
  base : StateOf enc C s hL hb (Start.address (Mirror.head raw r) q r c) (Rows.stride c q L) 0
  factors : PanelCallback.Source enc C s L (Rows.parts c L) (Mirror.head raw r)
    (Start.leftStride q r) (Start.right (Mirror.head raw r) q r) (Rows.stride c q L)

theorem live (data : Mirror.Ready enc C origin hL hb raw)
    (low : Start.offset (Mirror.head raw r) q r c L≤h)
    (was : Held h origin s) : Live enc C s hL hb raw := by
  let G := Mirror.layout b raw q r c L
  have room := data.packed.room
  change PanelCallback.Room q r C.history.length (Rows.parts c L) G.pL G.sL G.pR G.sR
    G.addr G.ds G.scratch G.offset.val at room
  have lim : G.offset.val≤h := by
    change (word b (Start.offset (Mirror.head raw r) q r c L)).val≤h
    rw [word_exact data.fit];exact low
  have := room.leftFit; have := room.rightFit;have := room.dstFit; have := room.scratchFit
  have := room.leftStride;have := room.rightStride;have := room.dstStride
  have := G.offset.isLt
  refine ⟨?_,⟨?_,?_⟩⟩
  · intro i j
    change Enc (Image.codec enc) s (word b (G.addr+i.val*G.ds+(j.val/L)*q)) (lane j hL hb)
      (if j.val/L<0 then C.eval i j else C.base i j)
    have hi := Nat.mul_le_mul_right G.ds (Nat.succ_le_of_lt i.isLt)
    have hj := Nat.mul_le_mul_right q (Nat.succ_le_of_lt (PanelWalk.covers hL j))
    rw [Nat.succ_mul] at hi hj
    exact PlaneTerm.enc_keep enc (by omega) (fun a _ _ => was a (by omega)) (data.packed.base i j)
  · intro i k l hl
    change Enc (Image.codec enc) s (word b (G.pL+i.val*G.sL+k.val*q)) l (C.left i k)
    have hi := Nat.mul_le_mul_right G.sL (Nat.succ_le_of_lt i.isLt)
    have hj := Nat.mul_le_mul_right q (Nat.succ_le_of_lt k.isLt)
    rw [Nat.succ_mul] at hi hj
    exact PlaneTerm.enc_keep enc (by omega) (fun a _ _ => was a (by omega))
      (data.packed.factors.left i k l hl)
  · intro k j l hl
    change Enc (Image.codec enc) s (word b (G.pR+k.val*G.sR+j.val*q)) l
      (WMI.PivotCache.Gather.rightOperand C 0 L (Rows.parts c L) l k j)
    have hi := Nat.mul_le_mul_right G.sR (Nat.succ_le_of_lt k.isLt)
    have hj := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at hi hj
    exact PlaneTerm.enc_keep enc (by omega) (fun a _ _ => was a (by omega))
      (data.packed.factors.right k j l hl)

structure Back (enc : K ≃ Fin q) (C : Cache K r c) (s : State b)
    (hL : 0<L) (hb : L≤b) (up base a : ℕ) : Prop where
  right : ReverseU.Image enc C s up L hL hb
  baseT : BaseTranspose enc C s base L hL hb
  lookup : Slice.Coordinate s a c L 0

omit [Field K] in
theorem Back.keep (data : Back enc C origin hL hb up base a)
    (low : up+C.history.length*Rows.stride r q L≤h)
    (mid : base+c*Rows.stride r q L≤h)
    (top : a+2*c≤h) (fit : h<2^b)
    (was : Held h origin s) : Back enc C s hL hb up base a := by
  refine ⟨ReverseMove.u_keep data.right (by omega) (fun x _ _ => was _ (by omega)),
    data.baseT.keep (by omega) (fun x _ _ => was _ (by omega)),?_⟩
  intro j hj
  rw [was _ (by rw [word_exact (by omega)];omega),was (word b (a+2*j+1))
    (by rw [word_exact (by omega)];omega)]
  exact data.lookup _ hj

end WMI.Search.Gather.Numeric
