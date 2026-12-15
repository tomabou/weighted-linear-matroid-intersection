import WMI.CostProfileDriverExec
import WMI.CostMergeNode
import WMI.CostLeafPacked

/-! The heap-indexed layout for the actual profile DFS callbacks. Each
matrix input is passed by a single metadata pointer; left descent
aliases its parent's initial rows, without copying the wide matrix.
Counted output tapes are fixed-stride and retained until their union. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed.Walk WMI.Packed.Rows
open WMI.Cost.Merge (Apart)
variable {b i j h p d m : ℕ} {s t : State b}

structure Layout where
  metadata : ℕ
  tapes : ℕ
  slots : ℕ
  packets : ℕ
  lanes : ℕ
  columns : ℕ
  mask : ℕ
  half : ℕ

def Layout.ptr (g : Layout) (i : ℕ) := g.metadata+i
def Layout.out (g : Layout) (i : ℕ) := g.tapes+i*g.slots

structure Header (g : Layout) (s : State b) : Prop where
  metadata : s.reg 230 = word b g.metadata
  tapes : s.reg 231 = word b g.tapes
  slots : s.reg 232 = word b g.slots
  packets : s.reg 233 = word b g.packets
  lanes : s.reg 234 = word b g.lanes
  width : s.reg 235 = word b g.columns
  mask : s.reg 236 = word b g.mask
  half : s.reg 237 = word b g.half

theorem Header.saved {g : Layout} {code : Cmd} {k : ℕ} (H : Header g s) (e : Exec code s k t)
    (S : ∀ z : Reg, 230≤z.val → saves z code = true) : Header g t := by
  constructor <;> first
  | exact (WMI.Packed.Rows.saved e 230 (S 230 (by decide))).trans H.metadata
  | exact (WMI.Packed.Rows.saved e 231 (S 231 (by decide))).trans H.tapes
  | exact (WMI.Packed.Rows.saved e 232 (S 232 (by decide))).trans H.slots
  | exact (WMI.Packed.Rows.saved e 233 (S 233 (by decide))).trans H.packets
  | exact (WMI.Packed.Rows.saved e 234 (S 234 (by decide))).trans H.lanes
  | exact (WMI.Packed.Rows.saved e 235 (S 235 (by decide))).trans H.width
  | exact (WMI.Packed.Rows.saved e 236 (S 236 (by decide))).trans H.mask
  | exact (WMI.Packed.Rows.saved e 237 (S 237 (by decide))).trans H.half

structure Arena (g : Layout) (b slots bound : ℕ) : Prop where
  pitch : slots+1≤g.slots
  ptrFit : g.metadata+bound<2^b
  outFit : g.tapes+bound*g.slots<2^b
  sep : g.metadata+bound≤g.tapes

theorem Arena.out_room {g : Layout} {cap bound : ℕ} (H : Arena g b cap bound)
    (hi : i<bound) (hn : j≤cap) : g.out i+1+j<2^b := by
  have ha := H.outFit
  have hM := Nat.mul_le_mul_right g.slots (show i+1≤bound by omega)
  rw [Nat.add_mul,Nat.one_mul] at hM
  have hh := H.pitch
  unfold Layout.out
  omega

theorem Arena.apart {g : Layout} {cap bound n k : ℕ} (H : Arena g b cap bound)
    (hi : i<j) (hn : n≤cap) (_ : k≤cap) : Apart (g.out i) (n+1) (g.out j) (k+1) := by
  have hM := Nat.mul_le_mul_right g.slots (show i+1≤j by omega)
  rw [Nat.add_mul,Nat.one_mul] at hM
  have hh := H.pitch
  unfold Apart Layout.out
  omega

theorem Arena.merge_room {g : Layout} {cap bound n k : ℕ} (H : Arena g b cap bound)
    (hi : 0 < i) (hj : 2*i+1 < bound) (hn : n+k≤cap) (hb : 1<2^b) :
    WMI.Cost.Merge.CountedRoom b (g.out (2*i)) (g.out (2*i+1)) (g.out i) n k := by
  refine ⟨H.apart (by omega) (by omega) (by omega),?_,?_,
    H.out_room (by omega) (by omega),H.out_room (by omega) (by omega),?_,hb⟩
  · have H := H.apart (i:=i) (j:=2*i) (n:=n+k) (k:=n) (by omega) (by omega) (by omega)
    unfold Apart at *
    omega
  · have H := H.apart (i:=i) (j:=2*i+1) (n:=n+k) (k:=k) (by omega) (by omega) (by omega)
    unfold Apart at *
    omega
  · have H := H.out_room (i:=i) (j:=n+k) (by omega) hn
    omega

def aliasOps : List Op :=
  [.alu .add 214 230 220,.load 215 214,.alu .shl 213 220 226,
   .alu .add 213 230 213,.store 213 215]

def lefted := block aliasOps

def mergeOps : List Op :=
  [.alu .shl 214 220 226,.alu .add 215 214 226,
   .alu .mul 174 214 232,.alu .mul 175 215 232,.alu .mul 176 220 232,
   .alu .add 174 231 174,.alu .add 175 231 175,.alu .add 176 231 176]

def merged := Cmd.seq (block mergeOps) WMI.Cost.Merge.code

def leafOps : List Op :=
  [.alu .add 205 230 220,.load 205 205,.mov 206 236,.mov 207 235,.mov 208 233,.mov 209 234,
   .alu .mul 210 220 232,.alu .add 210 231 210,.mov 216 237]

def leafed {F : Type} [Field F] {q : ℕ} (e : F ≃ Fin q) :=
  Cmd.seq (block leafOps) (WMI.Cost.Leaf.packedCode e)

def callbacks {F : Type} [Field F] {q : ℕ} (e : F ≃ Fin q) (residual : Cmd) : Calls :=
  ⟨leafed e, lefted, residual, merged⟩

private theorem shl2 {x : ℕ} (hw : 1<b) (hx : x<2^b) :
    Bin.eval .shl (word b x) (word b 1) = word b (2*x) := by
  rw [Bin.eval,word_exact hx,word_exact (Nat.one_lt_two_pow (by omega)),
    ite_eq_left hw,Nat.shiftLeft_eq]
  simp [Nat.mul_comm]

private theorem wMul (x y : ℕ) : Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,←Nat.mul_mod]

theorem alias_effect {g : Layout} (H : Header g s) (A : Cursor s i h p d m)
    (hw : 1<b) (hi : i<2^b) :
    let u := execute aliasOps s
    Exec lefted s 5 u ∧ u.mem =
      (s.write (word b (g.ptr (2*i))) (s.mem (word b (g.ptr i)))).mem := by
  refine ⟨block_exec aliasOps s,?_⟩
  change (s.write (Bin.eval .add (s.reg 230) (Bin.eval .shl (s.reg 220) (s.reg 226)))
    (s.mem (Bin.eval .add (s.reg 230) (s.reg 220)))).mem = _
  rw [H.metadata,A.node,A.one,shl2 hw hi,wAdd,wAdd]
  rfl

theorem alias_saved (z : Reg) (h : 216<z.val) : saves z lefted = true := by
  have ne (a : Reg) (ha : a.val≤216) : z ≠ a := fun e => by rw [e] at h;omega
  simp [lefted,aliasOps,block,saves,silent,ne 213 (by decide),ne 214 (by decide),ne 215 (by decide)]

theorem mergeOps_exact {g : Layout} (H : Header g s) (A : Cursor s i h p d m)
    (hw : 1<b) (hi : i<2^b) :
    let u := execute mergeOps s
    u.reg 174 = word b (g.out (2*i)) ∧ u.reg 175 = word b (g.out (2*i+1)) ∧
      u.reg 176 = word b (g.out i) ∧ u.mem=s.mem := by
  refine ⟨?_,?_,?_,rfl⟩
  · change Bin.eval .add (s.reg 231) (Bin.eval .mul (Bin.eval .shl (s.reg 220) (s.reg 226)) (s.reg 232)) = _
    rw [H.tapes,A.node,A.one,H.slots,shl2 hw hi,wMul,wAdd]
    rfl
  · change Bin.eval .add (s.reg 231) (Bin.eval .mul (Bin.eval .add
      (Bin.eval .shl (s.reg 220) (s.reg 226)) (s.reg 226)) (s.reg 232)) = _
    rw [H.tapes,A.node,A.one,H.slots,shl2 hw hi,wAdd,wMul,wAdd]
    rfl
  · change Bin.eval .add (s.reg 231) (Bin.eval .mul (s.reg 220) (s.reg 232)) = _
    rw [H.tapes,A.node,H.slots,wMul,wAdd]
    rfl

theorem merged_saved (z : Reg) (h : 216<z.val) : saves z merged = true := by
  have ne (a : Reg) (ha : a.val≤216) : z ≠ a := fun e => by rw [e] at h;omega
  simp [merged,mergeOps,block,saves,silent,WMI.Cost.Merge.code_saved z (.inr (by omega)),
    ne 214 (by decide),ne 215 (by decide),ne 174 (by decide),ne 175 (by decide),ne 176 (by decide)]

theorem leafOps_exact {g : Layout} {src bits : ℕ} (H : Header g s) (A : Cursor s i h p d m)
    (ht : s.mem (word b (g.ptr i)) = word b src)
    (hbits : g.half=2^bits) (hfit : 2^bits<2^b) :
    let u := execute leafOps s
    WMI.Cost.Leaf.PackedArgs u src g.mask g.packets g.lanes g.columns (g.out i) bits ∧
      u.mem=s.mem := by
  refine ⟨⟨?_,H.mask,H.width,H.packets,H.lanes,?_,?_⟩,rfl⟩
  · change s.mem (Bin.eval .add (s.reg 230) (s.reg 220)) = _
    rw [H.metadata,A.node,wAdd]
    exact ht
  · change Bin.eval .add (s.reg 231) (Bin.eval .mul (s.reg 220) (s.reg 232)) = _
    rw [H.tapes,A.node,H.slots,wMul,wAdd]
    rfl
  · change (s.reg 237).val = _
    rw [H.half,hbits,word_exact hfit]

end WMI.Cost.ProfileDriver

