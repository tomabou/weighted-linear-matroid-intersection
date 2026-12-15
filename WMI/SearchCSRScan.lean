import WMI.SearchCSRStore
import WMI.SearchEmitPorts

/-!
# The row scan

On entry r32 points to the next descriptor reference and r33 is
nonzero. A zero reference ends the row. Otherwise its first word,
the seen bit, simultaneously tests continuation and increments r32.
This leaves the first new child *at* the cursor. It will be marked
before returning to the emitter. There is no look-ahead and no
length input.
-/
namespace WMI.Search.Emit.CSR
open Cut Cut.Frozen Stack WMI.RAM

variable {b r n p k a : ℕ} {f : Frozen} {v w : Node} {m : Marks} {s t : State b}
variable {x y : Word b → Word b} {xs ys : Seen} {R : Node → Seen}
variable {C : Chart b f}

def advance : List Op := [.load 33 30,.alu .add 32 32 33]
def inspect : Cmd := .seq (.op (.load 30 32)) (.branch 30 (block advance) (.op (.lit 33 0)))
def scan : Cmd := .loop 33 inspect

def Chart.candidate (C : Chart b f) : Option Node → ℕ
  | none => 0
  | some v => C.ptr v

def firstFresh (f : Frozen) (m : Marks) (xs : Seen) :=
  xs.find? (fun w => decide (¬ f.Was m w))

theorem Chart.present (hv : v ∈ C.nodes) : word b (C.ptr v) ≠ word b 0 := by
  have := C.pos; have := C.lower v; have := C.cap hv
  exact nz (by omega) (by omega)

theorem Chart.one (C : Chart b f) : word b 1 ≠ word b 0 := by
  have := C.pos
  have h : C.first ≤ C.mid := C.reserve
  exact nz (by decide) (by have := C.endBound.trans_lt C.fits;omega)

theorem Chart.Image.scan (g : C.Image s.mem m R) (tape : C.Row s.mem p xs)
    (lo : C.mid ≤ p) (hi : p+xs.length < C.stop)
    (pool : ∀ z ∈ xs, z ∈ C.nodes)
    (addr : s.reg 32 = word b p) (flag : s.reg 33 ≠ word b 0) :
    ∃ (t : State b) (n : ℕ) (pre rest : Seen),
      Exec CSR.scan s n t ∧ n ≤ 7*pre.length+8 ∧
      xs = pre ++ rest ∧ (∀ z ∈ pre, f.Was m z) ∧
      t.mem = s.mem ∧ t.reg 32 = word b (p+pre.length) ∧
      t.reg 30 = word b (C.candidate (firstFresh f m xs)) ∧
      C.Row s.mem (p+pre.length) rest := by
  induction xs generalizing s p with
  | nil =>
    let u := Op.exec (.load 30 32) s
    have miss : u.reg 30 = word b 0 := by
      change s.mem (s.reg 32) = _
      rw [addr];exact tape
    exact ⟨_,_,[],[],.more flag (.seq .op (.no miss .op)) (.stop rfl),
      by decide,rfl,by simp,rfl,addr,miss,tape⟩
  | cons w ws ih =>
    let u := Op.exec (.load 30 32) s
    let t := execute CSR.advance u
    obtain ⟨ptr,row⟩ := tape
    obtain ⟨hw,tail⟩ := List.forall_mem_cons.mp pool
    have hit : u.reg 30 = word b (C.ptr w) := by
      change s.mem (s.reg 32) = _
      rw [addr,ptr]
    have body : Exec inspect s 5 t :=
      .seq .op (.yes (r:=30) (by rw [hit];exact C.present hw) (block_exec CSR.advance u))
    have test : t.reg 33 = word b (bit f m w) := by
      change s.mem (u.reg 30) = _
      rw [hit,g.mark _ hw]
    have next : t.reg 32 = word b (p+bit f m w) := by
      change Bin.eval .add (s.reg 32) (t.reg 33) = _
      rw [addr,test,Parser.add]
    by_cases old : f.Was m w
    · simp only [bit,ite_eq_left old] at test next
      rw [List.length_cons] at hi
      obtain ⟨y,n,pre,rest,run,charge,split,seen,mem,out,who,rem⟩ :=
        ih (s:=t) g row (by omega) (by omega) tail next (by rw [test]; exact C.one)
      refine ⟨y,_,w::pre,rest,.more flag body run,?_,by rw [split,List.cons_append],
        List.forall_mem_cons.mpr ⟨old,seen⟩,mem,?_,?_,?_⟩
      · rw [List.length_cons];omega
      · rw [out,List.length_cons,show p+1+pre.length=p+(pre.length+1) by omega]
      · simpa [firstFresh,old] using who
      · rw [List.length_cons,show p+(pre.length+1)=p+1+pre.length by omega];exact rem
    · simp only [bit,ite_eq_right old,Nat.add_zero] at test next
      refine ⟨t,_,[],w::ws,.more flag body (.stop test),by decide,rfl,by simp,
        rfl,next,?_,ptr,row⟩
      simp [firstFresh,old,candidate];exact hit

theorem scan_keeps (h : Exec scan s k t) : t.reg 31 = s.reg 31 := by
  apply PivotCache.Move.Preserves.value h
  simp only [scan,inspect,advance,block,PivotCache.Move.Preserves]
  decide

end WMI.Search.Emit.CSR
