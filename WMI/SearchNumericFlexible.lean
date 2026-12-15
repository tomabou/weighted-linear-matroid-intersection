import WMI.SearchNumericInstall
import WMI.PivotCrossCompactFlexible

/-!
# Forward product, including ID consumption and preservation

The primary and transposed source strides are not free parameters.
Each one is fixed by the Step frame and the interval's starting
packet. The local allocation `Site` is shared by rows of all lengths.
-/
namespace WMI.Search.Gather.Numeric.Flexible
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.Packed WMI.PivotCache WMI.PivotCache.CrossBlock WMI.Search.Gather.Numeric
variable {b h q a p k w d z n m L valid addr amount off fee : ℕ} {s t u origin : State b}
variable {side permute : Bool} {ids : ℕ → ℕ} {ys : List Packet} {f : Frozen}
variable {B : Panel b} {M : Meta} {rows : Node → ℕ}
variable {K : Type} [Field K] {enc : K ≃ Fin q} {op : Cmd}
variable {T : Warp} {N space : ℕ} {α time : ℝ} {inner : Cmd}
variable {D : Cache K n ((p+1)*L)}
open WMI.PivotCache.PlaneFlush
variable {r c raw before base up : ℕ} {C : Cache K r c}
variable {hL : 0<L} {hb : L≤b}

def Kernel (inner : Cmd) (enc : K ≃ Fin q) (b N space : ℕ)
    (T : Warp) (n k p : ℕ) (quota : ℝ) : Prop :=
  ∀ v : State b, Call.Args v (word b T.lease)
      (n*k+k*p) T.up 0 (n*k) n k p →
      ∃ y ticks ptr step, Exec inner v ticks y ∧ ((ticks+1:ℕ):ℝ)≤quota ∧
        Call.Product enc v y (word b T.lease) ((N+2)^space) 0 (n*k) n k p ptr step

variable {U : Site}

theorem forward {quota : ℝ} (R : Fin n → Fin r)
    (map : ∀ i : Fin n, ids i.val=(R i).val)
    (interval : before*L+U.off+(p*L+valid)≤c)
    (data : Mirror.Ready enc C origin hL hb raw)
    (low : Start.offset (Mirror.head raw r) q r c L≤h)
    (shape : T=U.fwd raw q r c L before)
    (cache : D=forwardD C R before U.off L p valid)
    (room : Room b q h d N space T M n D.history.length p L valid ids)
    (baseL : IndexCopy.RectRoom b q T.lp M.line T.table T.ls q T.lease n D.history.length ids id)
    (uniform : IndexCopy.Index origin T.table (max D.history.length (max n (p+1))) id)
    (recipe : Kernel inner enc b N space T n D.history.length (p+1) quota)
    (text : (compactCommand enc inner).span<2^b)
    (price : quota+(compactOverhead q n D.history.length (p+1):ℝ)+129≤(fee:ℝ)) :
    Core (compactCommand enc inner) origin M T h d (p*L+valid) fee enc D ids := by
  intro s was args
  obtain ⟨ik,it,iu⟩ := selector room uniform was
  have tab := room.table
  obtain ⟨bottom,_,_,_,_,_,_⟩ := room.separate
  have liveData := live data low was
  subst T D
  obtain ⟨t,ticks,E,_,cost,result,still,fr⟩ := compact_flexible recipe
    args.plan room.pos room.lanes baseL room.right room.base args.id ik
    room.sep room.scratch (by omega) room.bank room.before args.tail room.small room.tail
    room.extraR room.extraB (liveData.compact R map interval) args.stripe room.packet
    it iu (by omega) (by omega) text
  refine ⟨_,_,E,?_,result,still,room.frame fr⟩
  apply fee_of _ price
  unfold compactOverhead
  push_cast at cost ⊢
  linarith only [cost]

end WMI.Search.Gather.Numeric.Flexible
