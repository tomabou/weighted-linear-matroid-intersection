import WMI.SearchNumericPrimary

/-!
# Reverse product on the transposed Step dictionary

The right side reads Uᵀ and the old transposed base already maintained
by the pivot program; V is read in its forward storage via a physical
slot-coordinate table. Only selected V columns are broadcast.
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
variable {U : Site}

theorem backward (R : Fin n → Fin c)
    (map : ∀ i : Fin n, ids i.val=(R i).val)
    (interval : before*L+U.off+(p*L+valid)≤r)
    (data : Mirror.Ready enc C origin hL hb raw)
    (low : Start.offset (Mirror.head raw r) q r c L≤h)
    (copies : Back enc C origin hL hb up base U.radix)
    (ulo : up+C.history.length*Rows.stride r q L≤h)
    (blo : base+c*Rows.stride r q L≤h)
    (top : U.radix+2*c≤h)
    (shape : T=U.rev raw up base q r c L before)
    (cache : D=reverseD C R before U.off L p valid)
    (room : Room b q h d N space T M n D.history.length p L valid ids)
    (baseV : ReverseGather.Room b q c L T.vp T.vs T.radix M.line T.lease n D.history.length ids)
    (uniform : IndexCopy.Index origin T.table (max D.history.length (max n (p+1))) id)
    (recipe : Kernel inner enc b N space T n D.history.length (p+1) time α)
    (text : (reverseCommand enc inner).span<2^b)
    (price : time*(T.up:ℝ)^α+(reverseOverhead q n D.history.length (p+1):ℝ)+129≤(fee:ℝ)) :
    Core (reverseCommand enc inner) origin M T h d (p*L+valid) fee enc D ids := by
  intro s was args
  obtain ⟨ik,it,iu⟩ := selector room uniform was
  have tab := room.table
  obtain ⟨bottom,_,_,_,_,_,_⟩ := room.separate
  have active := copies.keep ulo blo top (by omega) was
  have current := live data low was
  subst T
  obtain ⟨t,ticks,E,_,cost,result,still,fr⟩ := native_reverse R D cache
    recipe.high recipe.multiply args.plan room.pos room.lanes (by omega)
    room.right room.base args.id ik room.sep room.scratch (by omega) room.bank room.before
    args.tail room.small room.tail room.extraR room.extraB current.factors
    active.right active.baseT map interval args.rev baseV active.lookup args.stripe room.packet
    it iu (by omega) (by omega) text
  exact ⟨_,_,E,fee_of cost price,result,still,room.frame fr⟩

end WMI.Search.Gather.Numeric
