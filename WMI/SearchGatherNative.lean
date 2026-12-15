import WMI.SearchGatherImage

/-!
# Positive-size crossing call on an actual chosen ID tape

There is no native call on a zero-by-anything or anything-by-zero
rectangle. The row count is the length just computed by the
chronological selector, not a bound read from the directory.
-/
namespace WMI.Search.Gather
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
variable {b h e q a p k w d z n m : ℕ} {s t u : State b}
variable {side permute : Bool} {ids : ℕ → ℕ} {ys : List Packet} {f : Frozen} {C : Slots b}
variable {B : Panel b} {rows : Node → ℕ}
open WMI.PivotCache WMI.PivotCache.CrossBlock
variable {M : Meta} {K : Type} [Field K] {enc : K ≃ Fin q}
variable {D : Cache K n (B.slots.k*B.slots.L)} {origin : State b}
variable {addr out fee : ℕ} {op : Cmd}

def guarded (side : Bool) (op : Cmd) : Cmd :=
  .seq (block (readAt side 75 5)) (.branch 35 (.branch 75 op .skip) .skip)

def Native (op : Cmd) (origin : State b) (M : Meta) (B : Panel b)
    (h addr out fee : ℕ) (enc : K ≃ Fin q) (D : Cache K n (B.slots.k*B.slots.L))
    (ids : ℕ → ℕ) :=
  0<n → 0<B.slots.k → ∀ s : State b, Zone Trials.shield h (M.line+n) origin s →
    s.reg 92=word b addr → s.reg 75=word b B.slots.k → Chosen s M n ids →
    ∃ t k, Exec op s k t ∧ k≤fee ∧ StripeResult enc D t out ∧
      (∀ r ∈ CrossSpill.visible, t.reg r=s.reg r) ∧
      (∀ z : Word b, z.val<M.line+n ∨ B.flags≤z.val → t.mem z=s.mem z)

theorem guarded_exec (work : Native op origin M B h addr out fee enc D ids)
    (old : Zone Trials.shield h (M.line+n) origin s)
    (head : Typed s addr side M B) (g : Chosen s M n ids)
    (fit : M.line+n<2^b) (width : B.slots.k<2^b) :
    ∃ t k, Exec (guarded side op) s k t ∧ k≤fee+7 ∧ StripeResult enc D t out ∧
      (∀ r ∈ CrossSpill.visible, t.reg r=s.reg r) ∧
      (∀ z : Word b, z.val<M.line+n ∨ B.flags≤z.val → t.mem z=s.mem z) := by
  let v := execute (readAt side 75 5) s
  have ptr : v.reg 75=word b B.slots.k := by
    change s.mem (Bin.eval .add (s.reg 92) (word b (beginAt side+5)))=_
    rw [head.1,Parser.add,←Nat.add_assoc]
    exact head.2.2.2.2.2.2.1
  have height : v.reg 35=word b n := g.saved
  have save (i : Reg) (hi : i≠75) : v.reg i=s.reg i := by
    simp [v,readAt,execute_cons,execute_nil,Op.exec,State.put_ne _ _ hi]
  have ok (i : Reg) (hi : i ∈ CrossSpill.visible) : v.reg i=s.reg i := by
    apply save
    rintro rfl
    revert hi;decide
  by_cases hz : n=0
  · rw [hz] at height
    exact ⟨_,_,.seq (block_exec _ s) (.no height .skip),
      by change 3+(1+0)≤_;omega,fun i => False.elim (by have := i.isLt;omega),
      ok,fun _ _ => rfl⟩
  have hn : v.reg 35≠word b 0 := height ▸ (Emit.nz (by omega : 0<n) (by omega : n<2^b))
  by_cases hk : B.slots.k=0
  · rw [hk] at ptr
    exact ⟨_,_,.seq (block_exec _ s) (.yes hn (.no ptr .skip)),
      by change 3+(1+(1+0)+1)≤_;omega,fun _ j => False.elim (by have := j.isLt;omega),
      ok,fun _ _ => rfl⟩
  have hk' : v.reg 75≠word b 0 := by rw [ptr];exact Emit.nz (by omega) width
  have before : Zone Trials.shield h (M.line+n) origin v :=
    ⟨old.mem,fun i hi sh => (save i (by rintro rfl;revert hi;decide)).trans (old.keep i hi sh)⟩
  have chosen : Chosen v M n ids := ⟨g.spill,g.ptr,g.length,height,g.index⟩
  obtain ⟨t,k,go,cost,num,ctrl,frame⟩ := work (by omega) (by omega) v before head.1 ptr chosen
  exact ⟨t,_,.seq (block_exec _ s) (.yes hn (.yes hk' go)),
    by change 3+(1+(1+k+1)+1)≤_;omega,num,fun i hi => (ctrl _ hi).trans (ok _ hi),frame⟩

end WMI.Search.Gather
