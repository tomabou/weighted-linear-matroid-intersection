import WMI.SearchNumericCall

/-!
# The numeric bank, its leases and the actual product ABI

An identity selector of length at least max(rows, history, packets) is
shared by both numerical gathers and the output transpose. This is a
single physical table: there is no per-query column list to supply.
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

structure Room (b q h d N space : ℕ) (T : Warp) (M : Meta)
    (n k p L valid : ℕ) (ids : ℕ → ℕ) : Prop where
  right : Slice.GatherRoom b q T.rp T.table T.rs (T.lease+n*k*q) T.off L k (p+1) id
  base : Slice.GatherRoom b q T.zp M.line T.rs T.dst T.off L n (p+1) ids
  packet : IndexCopy.RectRoom b q T.dst T.table T.table q ((p+1)*q) T.out (p+1) n id id
  pos : 0<L
  lanes : L≤b
  tail : valid≤L
  small : p*L+valid<2^b
  floor : h≤M.spill
  table : T.table+max k (max n (p+1))≤h
  start : M.spill+16≤T.dst
  sep : T.dst+n*((p+1)*q)≤T.scratch
  scratch : T.scratch+q≤T.lease
  bank : (n*k+k*(p+1))*q≤(N+2)^space
  before : ∀ j<k, T.rp+j*T.rs+(p+2)*q≤T.lease
  extraR : T.lease+n*k*q+p*q+k*((p+1)*q)≤2^b
  extraB : T.dst+p*q+n*((p+1)*q)≤2^b
  lease : T.lease+(N+2)^space≤T.out
  finish : T.out+(p+1)*(n*q)≤d
  fit : d<2^b

variable {R : Room b q h d N space T M n k p L valid ids}

theorem Room.separate (R : Room b q h d N space T M n k p L valid ids) :
    h≤T.dst ∧ M.spill+16≤T.dst ∧ T.dst≤T.scratch ∧ T.scratch≤T.lease ∧
      T.lease≤T.out ∧ T.out≤d ∧ d<2^b := by
  have := R.floor;have := R.start;have := R.sep;have := R.scratch
  have := R.lease;have := R.finish;have := R.fit
  omega

theorem selector (R : Room b q h d N space T M n k p L valid ids)
    (raw : IndexCopy.Index origin T.table (max k (max n (p+1))) id) (was : Held h origin s) :
    IndexCopy.Index s T.table k id ∧ IndexCopy.Index s T.table (p+1) id ∧
    IndexCopy.Index s T.table n id := by
  have bound := R.table
  obtain ⟨_,_,_,_,_,_,_⟩ := R.separate
  have val (i : ℕ) (hi : i<max k (max n (p+1))) :
      s.mem (word b (T.table+i))=word b (id i) := by
    rw [was _ (by rw [word_exact (by omega)];omega)]
    exact raw _ hi
  exact ⟨fun i hi => val i (by omega),fun i hi => val i (by omega),fun i hi => val i (by omega)⟩

theorem Room.frame (R : Room b q h d N space T M n k p L valid ids)
    (fr : ∀ x : Word b, (x.val<T.dst ∨ T.dst+n*((p+1)*q)≤x.val) →
        (x.val<T.scratch ∨ T.scratch+q≤x.val) →
        (x.val<T.lease ∨ T.lease+(N+2)^space≤x.val) →
        (x.val<T.out ∨ T.out+(p+1)*(n*q)≤x.val) → t.mem x=s.mem x) : Local M d s t := by
  have := R.sep; have := R.scratch; have := R.lease;have := R.finish
  obtain ⟨_,_,_,_,_,_,_⟩ := R.separate
  intro x hx
  exact fr x (by omega) (by omega) (by omega) (by omega)

structure Kernel (inner : Cmd) (enc : K ≃ Fin q) (b N space : ℕ)
    (T : Warp) (n k p : ℕ) (time α : ℝ) : Prop where
  high : PanelKernel.High inner
  multiply : ∀ v : State b, Call.Args v (word b T.lease)
      (n*k+k*p) T.up 0 (n*k) n k p →
      ∃ y ticks ptr step, Exec inner v ticks y ∧ ((ticks+1:ℕ):ℝ)≤time*(T.up:ℝ)^α ∧
        Call.Product enc v y (word b T.lease) ((N+2)^space) 0 (n*k) n k p ptr step

theorem fee_of {ticks price : ℕ} {quota : ℝ}
    (cost : ((ticks+1:ℕ):ℝ) ≤ quota+(price:ℝ))
    (bound : quota+(price:ℝ)+129≤(fee:ℝ)) :
    ticks+129≤fee := by
  have : ((ticks+129:ℕ):ℝ) ≤ (fee:ℝ) := by
    push_cast at cost ⊢
    linarith only [cost,bound]
  exact_mod_cast this

end WMI.Search.Gather.Numeric
