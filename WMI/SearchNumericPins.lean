import WMI.SearchGatherLoad
import WMI.SearchStripeReady
import WMI.PivotCrossCompactCost
import WMI.PivotCrossReverse

/-!
# Numerical extension of a crossing descriptor

The extension is the last sixteen words of the existing orientation
slot. The two dimensions of the target interval are read back from the
seed that physically generated its masks. Row count and IDs are
obtained from the running search, never from the descriptor.
-/
namespace WMI.Search.Gather.Numeric
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.Packed WMI.PivotCache WMI.PivotCache.CrossBlock
variable {b h q a p k w d z n m L valid addr amount off fee : ℕ} {s t u origin : State b}
variable {side permute : Bool} {ids : ℕ → ℕ} {ys : List Packet} {f : Frozen}
variable {B : Panel b} {M : Meta} {rows : Node → ℕ}
variable {K : Type} [Field K] {enc : K ≃ Fin q} {op : Cmd}

structure Warp where
  off : ℕ
  lease : ℕ
  scratch : ℕ
  dst : ℕ
  up : ℕ
  lp : ℕ
  ls : ℕ
  rp : ℕ
  rs : ℕ
  zp : ℕ
  table : ℕ
  out : ℕ
  vp : ℕ
  vs : ℕ
  radix : ℕ

def Warp.words (T : Warp) (k : ℕ) := [k,T.off,T.lease,T.scratch,T.dst,T.up,T.lp,T.ls,
    T.rp,T.rs,T.zp,T.table,T.out,T.vp,T.vs,T.radix]

variable {T : Warp}

structure Deck (s : State b) (side : Bool) (addr k L amount : ℕ) (T : Warp) : Prop where
  interval : Lanes.Written s (addr+beginAt side+18) [L,amount]
  base : Lanes.Written s (addr+beginAt side+32) (T.words k)

theorem Deck.keep (deck : Deck s side addr k L amount T)
    (low : addr+beginAt side+48 ≤ h) (fit : h<2^b)
    (fr : ∀ x : Word b, x.val<h → t.mem x=s.mem x) :
    Deck t side addr k L amount T := by
  constructor
  · exact Cross.write_frame deck.interval (by change addr+beginAt side+18+2<2^b;omega)
      (fun x _ hx => fr x (by change x.val<addr+beginAt side+18+2 at hx;omega))
  · exact Cross.write_frame deck.base (by change addr+beginAt side+32+16<2^b;omega)
      (fun x _ hx => fr x (by change x.val<addr+beginAt side+32+16 at hx;omega))

theorem deck_seed {i j r x : ℕ}
    (seed : Lanes.Written s (addr+beginAt side+13) (Stripe.seed M B i j r x amount))
    (base : Lanes.Written s (addr+beginAt side+32) (T.words k)) :
    Deck s side addr k B.slots.L amount T :=
  ⟨⟨seed.2.2.2.2.2.1,seed.2.2.2.2.2.2.1,trivial⟩,base⟩

def targets : List Reg :=
  [85,228,230,231,232,233,216,217,218,219,212,225,234,176,177,181]
def assign : List Op := [.mov 215 219,.mov 235 225,.mov 226 75]
def prepare (side : Bool) := readers side 32 targets ++ readers side 18 [227,221] ++ assign

structure Pins (s : State b) (M : Meta) (T : Warp) (n k p L amount : ℕ)
    (ids : ℕ → ℕ) : Prop where
  plan : CrossBlock.Plan s n k p L T.off T.lease T.scratch T.dst T.up T.lp T.ls T.rp T.rs T.zp T.rs M.line T.table
  tail : s.reg 221=word b amount
  stripe : StripeArgs s n p T.dst T.out T.table
  rev : ReversePort s T.vp T.vs T.radix
  id : IndexCopy.Index s M.line n ids

theorem prepare_preserve (side : Bool) (i : Reg) (hi : i ∈ CrossSpill.visible) :
    (execute (prepare side) s).reg i=s.reg i := by
  apply Rows.saved (block_exec _ s)
  simp only [CrossSpill.visible,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases side <;> decide

set_option maxRecDepth 4096 in
theorem load_ports (deck : Deck s side addr k L amount T)
    (chosen : Chosen s M n ids) (pin : s.reg 92=word b addr) (pack : s.reg 75=word b p) :
    let t := execute (prepare side) s
    Pins t M T n k p L amount ids ∧ t.mem=s.mem ∧ t.reg 211=word b M.spill := by
  obtain ⟨r,mem,fr⟩ := readers_load side (rs:=targets)
    (by decide) (by decide) rfl pin deck.base
  let v := execute (readers side 32 targets) s
  obtain ⟨g,mem',fr'⟩ := readers_load side (s:=v) (rs:=[227,221]) (a:=18) (by decide) (by decide)
    (xs:=[L,amount]) rfl ((fr _ (by decide)).trans pin) (written_same mem deck.interval)
  let y := execute (readers side 18 [227,221]) v
  have aux (i : Reg) (hi : i ∉ [215,235,226]) : (execute assign y).reg i=y.reg i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    simp only [assign,execute_cons,execute_nil,Op.exec,State.put_ne _ _ hi.1,State.put_ne _ _ hi.2.1,
      State.put_ne _ _ hi.2.2]
  have src (i : Reg) (hi : i ∉ [215,235,226]) (hj : i ∉ [227,221]) :
      (execute assign y).reg i=v.reg i := (aux _ hi).trans (fr' _ hj)
  have strong (i : Reg) (hi : i ∉ [215,235,226]) (hj : i ∉ [227,221]) (hk : i ∉ targets) :
      (execute assign y).reg i=s.reg i := (src _ hi hj).trans (fr _ hk)
  have count : (execute assign y).reg 224=word b n :=
    (strong _ (by decide) (by decide) (by decide)).trans chosen.length
  have size : (execute assign y).reg 226=word b p :=
    (fr' _ (by decide : (75:Reg) ∉ [227,221])).trans ((fr _ (by decide)).trans pack)
  have eq : (execute assign y).mem=s.mem := mem'.trans mem
  have raw : Trials.Values y targets (T.words k) := r.shift (fun j hj => by
    refine fr' j ?_
    simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  intro t
  unfold t prepare
  rw [execute_append,execute_append]
  have f₀ := raw.2.2.2.2
  have f₁ := f₀.2.2.2.2
  have f₂ := f₁.2.2.2.2
  have dest := (aux _ (by decide : (232:Reg) ∉ [215,235,226])).trans f₀.1
  refine ⟨⟨⟨count,(aux _ (by decide)).trans raw.1,size,
    (aux _ (by decide)).trans g.1,(aux _ (by decide)).trans raw.2.1,
    (aux _ (by decide)).trans raw.2.2.1,(aux _ (by decide)).trans raw.2.2.2.1,dest,
    (aux _ (by decide)).trans f₀.2.1,(aux _ (by decide)).trans f₀.2.2.1,
    (aux _ (by decide)).trans f₀.2.2.2.1,(aux _ (by decide)).trans f₁.1,
    (aux _ (by decide)).trans f₁.2.1,(aux _ (by decide)).trans f₁.2.2.1,f₁.2.1,
    (strong _ (by decide) (by decide) (by decide)).trans chosen.ptr,(aux _ (by decide)).trans f₁.2.2.2.1⟩,
    (aux _ (by decide)).trans g.2.1,
    ⟨dest,(aux _ (by decide)).trans f₂.1,f₁.2.2.2.1,count,size⟩,
    ⟨(aux _ (by decide)).trans f₂.2.1,(aux _ (by decide)).trans f₂.2.2.1,
      (aux _ (by decide)).trans f₂.2.2.2.1⟩,?_⟩,eq,
    (strong _ (by decide) (by decide) (by decide)).trans chosen.spill⟩
  intro i hi
  rw [show (execute assign y).mem=s.mem from eq]
  exact chosen.index i hi

end WMI.Search.Gather.Numeric
