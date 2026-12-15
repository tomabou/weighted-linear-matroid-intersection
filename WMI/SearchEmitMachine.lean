import WMI.SearchEmitLoop
import WMI.CostPriorityWidth

/-!
# The event writer from a resident active suffix

No event count, success indicator, path, output record or candidate
is an input. Given the local engine, the writer runs until a terminal
or empty stack and empty seed list. Its count and two-word records
connect directly to the parser. The allocated space is a bound computed
from the problem sizes, not the number of events reached.
-/
namespace WMI.Search.Emit
open Cut Cut.Frozen Stack WMI.RAM
variable {b p z d k u room : ℕ} {f : Frozen} {s t : State b}
variable {ss : List Seed} {E : Engine b f}

structure Start (E : Engine b f) (s : State b) (p z d u room k : ℕ) (ss : List Seed) : Prop where
  roomBound : Room E z d room
  low : E.lo ≤ p
  seeds : p+3*ss.length ≤ z
  split : d+2*room ≤ u
  high : u+room < 2^b
  data : SeedRAM.Tape s p ss
  base : s.reg 142 = word b p
  count : (s.reg 152).val = ss.length
  stack : s.reg 161 = word b z
  out : s.reg 162 = word b d
  pairing : s.reg 163 = word b u
  engine : E.hold s.mem ([],[]) k
  eligible : ∀ a ∈ ss, E.ok (forget a.2)

theorem Start.launch (x : Start E s p z d u room k ss) :
    let t := execute init s
    Ready E t p z d ss [] [] ([],[]) k ∧ guard t ss [] ∧ Protected E s t := by
  intro t
  have rows : s.reg 152 = word b ss.length := by rw [←x.count,word_round]
  have hz := x.roomBound.stack
  have ho := x.roomBound.out
  have data : Data E s p z d ss [] [] := ⟨x.data,trivial,trivial,x.low,x.seeds,by simp;omega,
    by simp;omega⟩
  refine ⟨⟨data.upper (fun _ _ => rfl),⟨x.base,rows,?_,rfl,?_,rfl,rfl,rfl⟩,x.engine⟩,
    ⟨rfl,rows⟩,⟨?_,fun _ _ => rfl⟩⟩
  · simp only [List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact x.stack
  · simp only [List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact x.out
  · intro i hi
    apply PivotCache.Move.Preserves.value (block_exec init s)
    simp only [init,block,PivotCache.Move.Preserves]
    repeat' first | constructor | exact later i hi _ (by decide)

theorem emit (x : Start E s p z d u room k ss)
    (split : f.Unsplit) (shape : ∀ a ∈ ss, ∃ v, a.2 = f.part v)
    (roots : LeftRoots ss) (bound : 4*ss.length+6*f.cols.length ≤ room) :
    let ts := reference f.dag ss [] []
    ∃ t clocks, Exec (code E.code) s clocks t ∧ clocks ≤ 12+k+E.fees.cost (answer ts) ∧
      Parser.Input t d u (answer ts) ∧
      (∀ j : Reg, 100 ≤ j.val → j.val ≠ 164 → t.reg j=s.reg j) ∧
      (∀ i : Word b, i.val < E.first → t.mem i=s.mem i) := by
  intro ts
  obtain ⟨m,tr⟩ := reference_sweep split ss shape [] []
  obtain ⟨ready,on,stable⟩ := x.launch
  have len := tr.raw_bound (fun ⟨j,v⟩ hv => roots j v hv)
  have fits := (trim_short _).trans (len.trans bound)
  obtain ⟨v,n,he,hk,pr,tape,count⟩ := (flight tr roots).run x.roomBound ready on x.eligible
    (by simp) (by simp) le_rfl (by simpa using fits)
  rw [List.nil_append,trim_ticks] at tape count
  rw [trim_ticks] at hk fits
  have regs (j : Reg) (hj : 100 ≤ j.val) : v.reg j = s.reg j := (stable.trans pr).1 j hj
  let t := v.put 164 (v.reg 15)
  have total : Exec (code E.code) s (10+(n+1)) t := .seq (block_exec _ _) (.seq he .op)
  have split := x.split;have high := x.high
  have mem : Parser.Tape t d (answer ts) := Tape.upper tape (u:=0) (by omega)
    (by change (answer ts).length ≤ room at fits;omega) (fun _ _ => rfl)
  change (answer ts).length ≤ room at fits
  change n ≤ k+E.fees.cost (answer ts)+1 at hk
  refine ⟨_,_,total,by omega,⟨mem,(regs 162 (by decide)).trans x.out,
    (regs 163 (by decide)).trans x.pairing,?_,by omega,by omega,x.roomBound.width⟩,?_,
    (stable.trans pr).2⟩
  · change v.reg 15 = word b (answer ts).length
    rw [← count,word_round]
  · intro j hj ne
    exact (State.put_ne v _ (show j ≠ 164 from fun hh => ne (congrArg Fin.val hh))).trans
      (regs j hj)

end WMI.Search.Emit

