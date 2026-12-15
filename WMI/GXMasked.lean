import WMI.GXSupport

/-!
# One fixed support-plus-relax row call

The mask input pointer is computed by the program. The caller supplies
a strided zero-plane stream and a strided eligible-label stream, both
below the row arena. Assembly leaves stale mask and temporary contents
unconstrained. The command uses only registers 100 through 124.
-/
namespace WMI.GX.Net.Lane.Stream
open WMI.GX.Bits WMI.RAM

variable {b k base r a c da dc : ℕ} {s u t : State b} {side : Bool}

def header (side : Bool) := launch side ++ [.mov 112 108,.mov 113 109]

def maskedCode (side : Bool) :=
  Cmd.seq (block (header side)) (.seq Support.program rowsCode)

def total (r k : ℕ) := 13+(12*k+1+clocksRow r k)

theorem total_bound (r k : ℕ) : total r k ≤ 2 * work r k := by
  have h : 12 ≤ bill (planes r)+9 := by unfold bill;omega
  have hm := Nat.mul_le_mul_right k h
  unfold total work clocksRow
  omega

structure Inputs (s : State b) (base k w a c da dc : ℕ) : Prop where
  addr : (s.reg 100).val = base
  width : (s.reg 106).val = w
  count : (s.reg 109).val = k
  input : (s.reg 110).val = a
  avail : (s.reg 111).val = c
  stepA : (s.reg 114).val = da
  stepC : (s.reg 115).val = dc
  first : a+k*da < base
  second : c+k*dc < base

theorem prepare (side : Bool) (fit : endAddr base k (planes r) < 2^b)
    (h : Inputs s base k (planes r) a c da dc) :
    let L := layout side fit
    let t := execute (header side) s
    t.mem = s.mem ∧ Preserved s t ∧ Ready L t 0 ∧ Support.Ready t a c L.mask da dc k := by
  intro L t
  have start : Ready L (execute (launch side) s) 0 :=
    launch_ready side fit (by unfold planes;omega) h.addr h.width h.count
  have hm : base ≤ L.mask := Nat.le_add_right _ _
  have cap : L.mask + k < 2^b := fit
  have fa := h.first
  have fc := h.second
  have ready : Ready L t 0 := by
    unfold t header
    rw [execute_append]
    exact ⟨start.idx,start.basic,start.time,start.free,start.out,start.aux,start.temp,
      start.width,start.mask,start.todo,start.sa,start.sf⟩
  refine ⟨?_,?_,ready,⟨?_,?_,?_,?_,?_,?_,by omega,by omega,cap,?_,?_⟩⟩
  · cases side <;> rfl
  · intro p hp
    have hx : p ≠ 112 := by rintro rfl;revert hp;decide
    have hy : p ≠ 113 := by rintro rfl;revert hp;decide
    unfold t header
    rw [execute_append]
    simp only [execute_cons,execute_nil,Op.exec]
    rw [State.put_ne _ _ hy,State.put_ne _ _ hx]
    exact (launch_frame side s).1 p hp
  · cases side <;> exact h.input
  · cases side <;> exact h.avail
  · unfold t header
    rw [execute_append]
    exact start.mask
  · unfold t header
    rw [execute_append]
    exact start.todo
  · cases side <;> exact h.stepA
  · cases side <;> exact h.stepC
  · intro j hj
    have := Nat.mul_le_mul_right da hj.le
    left;omega
  · intro j hj
    have := Nat.mul_le_mul_right dc hj.le
    left;omega

theorem Ready.after {L : Plan b (planes r)} (h : Ready L s 0)
    (fr : Frame s t L.mask k) : Ready L t 0 := by
  refine ⟨h.idx,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    rw [fr.reg _ (by decide)]
  · exact h.basic
  · exact h.time
  · exact h.free
  · exact h.out
  · exact h.aux
  · exact h.temp
  · exact h.width
  · exact h.mask
  · exact h.todo
  · exact h.sa
  · exact h.sf

def Operands (s : State b) (a c da dc j : ℕ) :=
  Support.live (s.mem (word b (a+j*da))) (s.mem (word b (c+j*dc)))

theorem maskedRow (side : Bool) (fit : endAddr base k (planes r) < 2^b)
    (h : Inputs s base k (planes r) a c da dc) :
    let L := layout side fit
    ∃ u t, Exec (maskedCode side) s (total r k) t ∧
      Exec (.seq (block (header side)) Support.program) s (13+(12*k+1)) u ∧
      Exec rowsCode u (clocksRow r k) t ∧ Preserved s t ∧
      (∀ addr : Word b, addr.val < L.mask ∨ L.mask+k ≤ addr.val → u.mem addr = s.mem addr) ∧
      (∀ j < k, u.mem (word b (L.mask+j)) = Operands s a c da dc j) ∧
      Swept L 0 u t ∧ (∀ j < k, Worked L j u t) := by
  intro L
  obtain ⟨mem,stable,start,hs⟩ := prepare side fit h
  obtain ⟨u,go,fr,done⟩ := Support.run hs
  obtain ⟨t,e,_,pr,sw,atj⟩ := dispatch (start.after fr)
  refine ⟨u,t,.seq (block_exec _ _) (.seq go e),.seq (block_exec _ _) go,e,?_,?_,?_,sw,fun j hj => atj j (Nat.zero_le j) hj⟩
  · intro p hp
    rw [pr p hp,fr.reg _ (by omega),stable p hp]
  · intro addr ha
    rw [fr.mem addr ha,mem]
  · intro j hj
    rw [done j hj,mem]
    rfl

theorem operand_preserved (fit : endAddr base k (planes r) < 2^b)
    (fr : ∀ addr : Word b, addr.val < (layout side fit).mask ∨ (layout side fit).mask+k ≤ addr.val →
      u.mem addr = s.mem addr) (hb : 0 < b)
    {j : ℕ} (hj : j/b < k) {p : Reg} (hp : Port p) {v : ℕ}
    (l : At (layout side fit) s hb j p v) :
    At (layout side fit) u hb j p v := by
  refine ⟨l.1,?_⟩
  intro m hm
  rw [fr _ ?_]
  · exact l.2 _ hm
  · have := (layout side fit).space _ hj.le p hp
    rw [word_exact (by omega)]
    left
    apply lt_of_lt_of_le (Nat.add_lt_add_left hm _)
    exact offset hj.le _ _ _ hp.2

end WMI.GX.Net.Lane.Stream
