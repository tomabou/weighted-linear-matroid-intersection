import WMI.SearchGatherNative

/-!
# Oriented RAM loader: select → guarded arithmetic → compare operands

The numerical implementation and the price path consume the same
selected IDs from the current trial and the same number of stripes.
The only extra input to the numeric kernel is its subregion of the
scratch arena. All comparator control registers, the operands and the
active-lane proof are supplied by this program.
-/
namespace WMI.Search.Gather
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.GX.Bits WMI.GX.Net.Lane
open WMI.PivotCache.CrossBlock WMI.Search.Nested.Dispatch
variable {E K F₀ F₁ : Type} [Field K] {b r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]
variable {A : WMI.GX.Net.Priority.Stage c F₀ F₁} {B : Panel b}
variable {q a p fwd off d out fee n w k z : ℕ} {s t u : State b}
variable {side : Bool} {ids : ℕ → ℕ} {ys : List Packet} {f : Frozen} {C : Slots b}
variable {enc : K ≃ Fin q} {vs : Seen}
variable {M : Meta} {addr h lo inv : ℕ} {origin : State b} {op : Cmd}
variable {rows : Node → ℕ} {permute : Bool}
variable {D : WMI.PivotCache.Cache K (Dual.inputs side ys).length (B.slots.k*B.slots.L)}

def load (side permute : Bool) (op : Cmd) :=
  Cmd.seq (early side permute) (.seq (guarded side op) (late side))

structure Directory (origin : State b) (A : WMI.GX.Net.Priority.Stage c F₀ F₁)
    (side permute : Bool) (M : Meta) (B : Panel b) (addr inv h : ℕ)
    (vs : Seen) (rows : Node → ℕ) : Prop where
  record : Lanes.Written origin (addr+beginAt side) (M.header B)
  span : addr+beginAt side+13≤h
  inverse : origin.reg (Dual.IDs.inv side)=word b inv
  slots : ∀ v ∈ vs, QueryIDs.Slot permute origin inv M.remap h v (rows v)
  cols : columns B.slots origin B.table
  data : Operands A B.slots origin M.sources M.targets side vs (rowID rows vs)

theorem loader
    (geo : Layout A enc M B out h d f side (Dual.inputs side ys) (rowID rows (Dual.inputs side ys)))
    (dir : Directory origin A side permute M B addr inv h (Dual.inputs side ys) rows)
    (agreement : Agrees A B.slots (Dual.inputs side ys) D)
    (work : Native op origin M B h addr out fee enc D (rowID rows (Dual.inputs side ys)))
    (price : 21*ys.length+24+fee+lateCost B (Dual.inputs side ys).length ≤
      B.loadCost ys.length (Dual.inputs side ys).length)
    (low : h ≤ lo) (leased : lo≤M.line) (gap : p+2*ys.length≤lo)
    (width : 20<2^b) :
    Dual.Load (load side permute op) Trials.shield origin h B p addr lo d f side ys := by
  intro s before tape
  have fit := geo.fit
  have line : M.line+(Dual.inputs side ys).length≤B.flags := geo.line
  have span := dir.span
  have input : Typed s addr side M B := ⟨tape.descriptor,
    before.old dir.record span (by omega)⟩
  have invS : s.reg (Dual.IDs.inv side)=word b inv :=
    (before.keep _ (by cases side <;> decide) (by cases side <;> unfold Trials.shield;all_goals decide)).trans
      dir.inverse
  obtain ⟨v,i,go,cost,st,fr,chosen⟩ := lookup input tape invS width (by omega)
    (line.trans_lt fit) (rows:=rows) (permute:=permute)
    (fun x hx => (dir.slots _ hx).keep (by omega) (by omega)
      (fun z hz => before.mem _ (.inl hz)))
  have reg : v.reg 92=s.reg 92 := st.visible _ (by unfold Trials.shield;decide)
  have tip := input.move reg (by omega) (fun _ hz => fr _ (.inl (by omega)))
  have old : Zone Trials.shield h (M.line+(Dual.inputs side ys).length) origin v :=
    ⟨fun z hz => (fr z (by omega)).trans (before.mem _ (by omega)),
     fun r hr ok => (st.visible r (by exact .inr (.inr (.inr (.inr ok))))).trans
       (before.keep r hr ok)⟩
  obtain ⟨u,k,numeric,paid,num,pass,frame⟩ :=
    guarded_exec work old tip chosen (by omega) geo.lim.stripes
  have stable : Stable v u := fun i hi _ => pass _ hi
  have post := tip.move (stable.visible _ (by unfold Trials.shield;decide)) (by omega)
    (fun _ hz => frame _ (.inl (by omega)))
  have current : WMI.PivotCache.IndexCopy.Index u M.line (Dual.inputs side ys).length (rowID rows (Dual.inputs side ys)) := by
    intro j hj
    rw [frame _ (.inl (by rw [word_exact (by omega)];omega))]
    exact chosen.index j hj
  have keep (z : Word b) (hz : z.val<h) : u.mem z=origin.mem z :=
    (frame z (.inl (by omega))).trans (old.mem _ (.inl hz))
  obtain ⟨t,finish,regs,safe,result⟩ := oriented geo post
    ((pass _ (by decide)).trans chosen.saved) current
    (dir.data.keep geo.sources geo.targets (by omega) keep)
    (dir.cols.keep geo.records (by omega) keep) num agreement
  have final := st.trans (stable.trans regs)
  have upper : B.mask ≤ d := by have := geo.lim.capacity;have := geo.lim.separate;omega
  have flags : B.flags ≤ B.mask := (Nat.le_add_right _ _).trans geo.lim.enough
  refine ⟨t,_,.seq go (.seq numeric finish),by omega,
    fun r h₁ h₂ => final.visible _ (.inr (.inr (.inr (.inl ⟨h₁,by omega⟩)))),
    ⟨fun z hz => (safe z (by omega)).trans
      ((frame z (by omega)).trans (fr z (by omega))),
     fun r _ ok => final.visible _ (.inr (.inr (.inr (.inr ok))))⟩,
    result,final.visible _ (by unfold Trials.shield;decide),final.visible _ (by unfold Trials.shield;decide),
      final.visible _ (by unfold Trials.shield;decide),final.visible _ (by unfold Trials.shield;decide)⟩

end WMI.Search.Gather
