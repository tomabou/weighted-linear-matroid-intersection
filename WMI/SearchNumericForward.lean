import WMI.SearchNumericLive

/-!
# Compact forward crossing from a resident dictionary

The final physical packet need not have zero padding. We use only its
live lanes, and `compactCommand` masks the tail in the gathered copy.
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

def forwardD (C : Cache K r c) (R : Fin n → Fin r)
    (before off L p valid : ℕ) : Cache K n ((p+1)*L) :=
  pull R (shortEmbed (targetOrder c) before off (p*L+valid) L) C

theorem physical {j lane : ℕ} (hL : 0<L) (hl : lane<L) :
    (before*L+(j*L+lane))/L=before+j ∧
      (before*L+(j*L+lane))%L=lane := by
  rw [show before*L+(j*L+lane)=L*(before+j)+lane by ring,
    Nat.mul_add_div hL,Nat.mul_add_mod,Nat.div_eq_of_lt hl,Nat.add_zero,Nat.mod_eq_of_lt hl]
  exact ⟨rfl,rfl⟩

theorem Live.compact (data : Live enc C s hL hb raw)
    (R : Fin n → Fin r) (map : ∀ i : Fin n, ids i.val=(R i).val)
    (interval : before*L+off+(p*L+valid)≤c) :
    let D := forwardD C R before off L p valid
    let RF := fun (i : Fin D.history.length) (j : ℕ) =>
      (targetOrder c (before*L+j)).elim 0
        (C.right (Fin.cast (pull_length R (shortEmbed (targetOrder c) before off (p*L+valid) L)) i))
    let BF := fun (i : Fin n) (j : ℕ) => (targetOrder c (before*L+j)).elim 0 (C.base (R i))
    CompactData enc L valid D s off (Mirror.head raw r) (Start.leftStride q r)
      (Start.right (Mirror.head raw r) q r+before*q) (Rows.stride c q L)
      (Start.address (Mirror.head raw r) q r c+before*q) (Rows.stride c q L) ids RF BF := by
  dsimp only
  simp only [forwardD]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j lane hl
    rw [map,pull_left]
    exact data.factors.left (R i) (Fin.cast (pull_length R _) j) lane hl
  · intro i j l hl _ bound
    let z : Fin c := ⟨before*L+(j.val*L+l.val),by omega⟩
    let k : Fin C.history.length :=
      Fin.cast (pull_length R (shortEmbed (targetOrder c) before off (p*L+valid) L)) i
    let cut : Fin (Rows.parts c L) := ⟨z.val/L,PanelWalk.covers hL z⟩
    have eq := physical (before:=before) (j:=j.val) hL hl
    have E := data.factors.right k cut l hl
    have ix : cut.val*L+l.val=z.val := by
      change ((before*L+(j.val*L+l.val))/L)*L+l.val=_
      rw [eq.1,Nat.add_mul]
      unfold z
      simp only
      omega
    have val : WMI.PivotCache.Gather.rightOperand C 0 L (Rows.parts c L) l k cut = C.right k z := by
      unfold WMI.PivotCache.Gather.rightOperand WMI.PivotCache.Gather.packetIndex
      simp only [Matrix.of_apply,Nat.zero_add,ix,dite_eq_left z.isLt]
    have addr : (Start.right (Mirror.head raw r) q r)+k.val*Rows.stride c q L+cut.val*q =
        (Start.right (Mirror.head raw r) q r)+before*q+id i.val*Rows.stride c q L+j.val*q := by
      rw [show cut.val=before+j.val from eq.1,Nat.add_mul before j.val q]
      simp only [id_eq,k,Fin.val_cast]
      omega
    rw [addr,val] at E
    have some : targetOrder c (before*L+(j.val*L+l.val))=Option.some z :=
      dite_eq_left (show before*L+(j.val*L+l.val)<c from z.isLt)
    simp only [some,Option.elim_some]
    exact E
  · intro i j l hl _ bound
    let z : Fin c := ⟨before*L+(j.val*L+l.val),by omega⟩
    have E := data.base (R i) z
    have eq := physical (before:=before) (j:=j.val) hL hl
    have laneEq : lane z hL hb=l := Fin.ext eq.2
    rw [laneEq,ite_eq_right (Nat.not_lt_zero _)] at E
    have addr : Start.address (Mirror.head raw r) q r c+(R i).val*Rows.stride c q L+(z.val/L)*q =
        Start.address (Mirror.head raw r) q r c+before*q+ids i.val*Rows.stride c q L+j.val*q := by
      rw [map,show z.val/L=before+j.val from eq.1,Nat.add_mul before j.val q]
      omega
    rw [addr] at E
    have some : targetOrder c (before*L+(j.val*L+l.val))=Option.some z :=
      dite_eq_left (show before*L+(j.val*L+l.val)<c from z.isLt)
    simp only [some,Option.elim_some]
    exact E
  · intro i j
    rw [pull_right]
    unfold Slice.zeroAfter shortEmbed
    by_cases h : j.val<p*L+valid
    · rw [ite_eq_left (by omega),ite_eq_left h,Nat.add_assoc]
    · rw [ite_eq_right (by omega),ite_eq_right h]
      rfl
  · intro i j
    change Slice.zeroAfter off (p*L+valid)
      (fun i j => (targetOrder c (before*L+j)).elim 0 (C.base (R i))) i (off+j.val) =
      (shortEmbed (targetOrder c) before off (p*L+valid) L j).elim 0 (C.base (R i))
    unfold Slice.zeroAfter shortEmbed
    by_cases h : j.val<p*L+valid
    · rw [ite_eq_left (by omega),ite_eq_left h,Nat.add_assoc]
    · rw [ite_eq_right (by omega),ite_eq_right h]
      rfl

end WMI.Search.Gather.Numeric
