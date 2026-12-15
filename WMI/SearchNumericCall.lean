import WMI.SearchNumericPins

/-!
# Caller-save discipline and the measured dispatcher

The IDs have just been selected, and are not in the stable input
frame. The spill is strictly above this fresh tape. Inner arithmetic
may overwrite its whole local lease but never has to preserve the
recursive search registers, a job performed by the outer wrapper.
-/
namespace WMI.Search.Gather.Numeric
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.Packed WMI.PivotCache WMI.PivotCache.CrossBlock
variable {b h q a p k w d z n m L valid addr amount off fee : ℕ} {s t u origin : State b}
variable {side permute : Bool} {ids : ℕ → ℕ} {ys : List Packet} {f : Frozen}
variable {B : Panel b} {M : Meta} {rows : Node → ℕ}
variable {K : Type} [Field K] {enc : K ≃ Fin q} {op : Cmd}
variable {T : Warp} {D : Cache K n (p*L)}

def code (side : Bool) (op : Cmd) :=
  CrossSpill.protect (.seq (block (prepare side)) op)

def Held (h : ℕ) (s t : State b) :=
  ∀ x : Word b, x.val<h → t.mem x=s.mem x

def Local (M : Meta) (d : ℕ) (s t : State b) :=
  ∀ x : Word b, x.val<M.spill+16 ∨ d≤x.val → t.mem x=s.mem x

def Core (op : Cmd) (origin : State b) (M : Meta) (T : Warp)
    (h d amount fee : ℕ) (enc : K ≃ Fin q) (D : Cache K n (p*L)) (ids : ℕ → ℕ) :=
  ∀ s : State b, Held h origin s → Pins s M T n D.history.length p L amount ids →
    ∃ t k, Exec op s k t ∧ k+129≤fee ∧ StripeResult enc D t T.out ∧
      t.reg 211=s.reg 211 ∧ Local M d s t

structure Gap (b : ℕ) (M : Meta) (addr h n d : ℕ) (side : Bool) : Prop where
  head : addr+beginAt side+48≤h
  low : h≤M.line
  line : M.line+n≤M.spill
  top : M.spill+16≤d
  fit : d<2^b

theorem run (gap : Gap b M addr h n d side)
    (deck : Deck origin side addr D.history.length L amount T)
    (work : Core op origin M T h d amount fee enc D ids)
    (old : Held h origin s) (pin : s.reg 92=word b addr)
    (pack : s.reg 75=word b p) (chosen : Chosen s M n ids) :
    ∃ t k, Exec (code side op) s k t ∧ k≤fee ∧ StripeResult enc D t T.out ∧
      (∀ r ∈ CrossSpill.visible, t.reg r=s.reg r) ∧
      (∀ x : Word b, x.val<M.line+n ∨ d≤x.val → t.mem x=s.mem x) := by
  obtain ⟨head,low,line,top,fit⟩ := gap
  let v := execute CrossSpill.saveBook s
  obtain ⟨save,_,fr⟩ := CrossSpill.save_exec chosen.spill (by omega)
  have was : Held h origin v :=
    fun z hz => (fr _ (.inl (by omega))).trans (old _ hz)
  have list : Chosen v M n ids := by
    refine ⟨(Rows.saved save _ (by decide)).trans chosen.spill,
      (Rows.saved save _ (by decide)).trans chosen.ptr,
      (Rows.saved save _ (by decide)).trans chosen.length,
      (Rows.saved save _ (by decide)).trans chosen.saved,?_⟩
    intro i hi
    rw [show v.mem _=_ from fr (word b (M.line+i)) (.inl (by rw [word_exact (by omega)];omega))]
    exact chosen.index i hi
  obtain ⟨args,mem,ptr⟩ := load_ports (deck.keep (t:=v) head (by omega) was) list
    ((Rows.saved save _ (by decide)).trans pin) ((Rows.saved save _ (by decide)).trans pack)
  obtain ⟨t,k,run,cost,num,still,frame⟩ :=
    work _ (fun x hx => (congrFun mem x).trans (was _ hx)) args
  have go : Exec (.seq (block (prepare side)) op) v (57+k) t :=
    .seq (block_exec _ _) run
  obtain ⟨done,next,regs⟩ := CrossSpill.wrap chosen.spill (by omega) go
    (fun x _ hx => (frame x (.inl hx)).trans (congrFun mem x)) (still.trans ptr)
  refine ⟨_,_,done,by omega,?_,regs,?_⟩
  · intro i j z hz y
    unfold hit
    rw [next]
    exact num i j z hz y
  intro x hx
  exact (congrFun next x).trans ((frame x (by omega)).trans
    ((congrFun mem x).trans (fr _ (by omega))))

theorem native {D : Cache K n (B.slots.k*B.slots.L)}
    (gap : Gap b M addr h n B.flags side)
    (deck : Deck origin side addr D.history.length B.slots.L amount T)
    (work : 0<n → 0<B.slots.k → Core op origin M T h B.flags amount fee enc D ids) :
    Native (code side op) origin M B h addr T.out fee enc D ids := by
  intro hn hp s old pin pack chosen
  exact run gap deck (work hn hp) (fun _ hz => old.mem _ (.inl hz)) pin pack chosen

end WMI.Search.Gather.Numeric
