import WMI.SearchGatherLoop
import WMI.SearchQuerySlot

/-! # Fixed-format crossing descriptor to native registers

The first nine words are the two-way merge header. Each orientation then
owns a fixed-size extension. No count of future rows occurs in it: r35 is
reused after physical ID selection and saved by the numerical caller.
-/
namespace WMI.Search.Gather
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
variable {b h e q a p k w d z n m : ℕ} {s t u : State b}
variable {side permute : Bool} {ids : ℕ → ℕ} {ys : List Packet} {f : Frozen} {C : Slots b}
variable {B : Panel b} {rows : Node → ℕ}

structure Meta where
  line : ℕ
  remap : ℕ
  spill : ℕ
  sources : ℕ
  targets : ℕ

variable {M : Meta}

def Meta.header (M : Meta) (B : Panel b) :=
  [M.line,M.remap,M.spill,M.sources,M.targets,B.slots.k,B.planes,B.flags,
   B.mask,2^B.shift,B.lanes,B.fields,B.stride]

def beginAt (side : Bool) := 9+side.toNat*48

def Typed (s : State b) (q : ℕ) (side : Bool) (M : Meta) (B : Panel b) :=
  s.reg 92=word b q ∧ Lanes.Written s (q+beginAt side) (M.header B)

theorem Typed.move (h : Typed s q side M B)
    (pin : t.reg 92=s.reg 92) (fit : q+beginAt side+13 < 2^b)
    (pass : ∀ z : Word b, z.val<q+beginAt side+13 → t.mem z=s.mem z) :
    Typed t q side M B :=
  ⟨pin.trans h.1,Cross.write_frame h.2 fit (fun _ _ hz => pass _ hz)⟩

def readAt (side : Bool) (r : Reg) (i : ℕ) : List Op :=
  [.lit r (beginAt side+i),.alu .add r 92 r,.load r r]

def readers (side : Bool) : ℕ → List Reg → List Op
 | _,[] => []
 | i,r::rs => readAt side r i ++ readers side (i+1) rs

private theorem not_cons {r j : Reg} {rs : List Reg} (h : j ∉ r::rs) : j≠r ∧ j∉rs :=
  not_or.mp (mt List.mem_cons.mpr h)

theorem readers_load (side : Bool) {rs : List Reg} {xs : List ℕ}
    (ok : 92 ∉ rs) (distinct : rs.Nodup) (len : rs.length=xs.length)
    (pin : s.reg 92=word b q) (data : Lanes.Written s (q+beginAt side+a) xs) :
    let t := execute (readers side a rs) s
    Trials.Values t rs xs ∧ t.mem=s.mem ∧ ∀ r : Reg, r ∉ rs → t.reg r=s.reg r := by
  induction rs generalizing xs a s with
  | nil =>
    cases xs
    · exact ⟨trivial,rfl,fun _ _ => rfl⟩
    · contradiction
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨ne,avoid⟩ := not_cons ok
      obtain ⟨absent,nodup⟩ := List.nodup_cons.mp distinct
      let v := execute (readAt side r a) s
      have fr (j : Reg) (hj : j≠r) : v.reg j=s.reg j := by
        simp [v,readAt,execute_cons,execute_nil,Op.exec,State.put_ne _ _ hj]
      have hit : v.reg r=word b x := by
        simp only [v,readAt,execute_cons,execute_nil,Op.exec,State.put_ne _ _ ne,
          State.put_eq,State.put_mem,pin,Parser.add,← Nat.add_assoc]
        exact data.1
      have tail : Lanes.Written v (q+beginAt side+(a+1)) xs := by
        rw [←Nat.add_assoc]
        exact Splice.written_same (s:=s) rfl data.2
      obtain ⟨values,mem,save⟩ := ih avoid nodup (Nat.succ.inj len)
        ((fr _ ne).trans pin) tail
      intro t
      unfold t
      rw [readers,execute_append]
      exact ⟨⟨(save _ absent).trans hit,values⟩,mem,
        fun j hj => (save _ (not_cons hj).2).trans (fr _ (not_cons hj).1)⟩

def bind (side : Bool) := readers side 0 [223,35,211]
def boot (side : Bool) :=
  readers side 0 [71,81,82,70,73,74,75,76,0,43,44,60,61] ++
  [.mov 72 35,.lit 77 1,.mov 6 74,.mov 7 35,.mov 62 76,.mov 63 75]

theorem bind_ports (h : Typed s q side M B) :
    let t := execute (bind side) s
    t.reg 223=word b M.line ∧ t.reg 35=word b M.remap ∧ t.reg 211=word b M.spill ∧
    t.mem=s.mem ∧ ∀ j : Reg, j ∉ [223,35,211] → t.reg j=s.reg j := by
  have head : Lanes.Written s (q+beginAt side+0) [M.line,M.remap,M.spill] :=
    ⟨h.2.1,h.2.2.1,h.2.2.2.1,trivial⟩
  obtain ⟨r,mem,fr⟩ := readers_load side (rs:=[223,35,211]) (by decide)
    (by decide) rfl h.1 head
  exact ⟨r.1,r.2.1,r.2.2.1,mem,fr⟩

structure Limits (B : Panel b) (n d : ℕ) : Prop where
  separate : B.mask+B.slots.k*n ≤ B.lanes
  capacity : B.lanes+(n*B.slots.k+B.slots.k*b) ≤ d
  fit : d < 2^b
  scale : Cross.Scale b B.shift
  spare : B.fields+(B.slots.k*n)*B.stride < B.mask
  enough : B.flags+(B.slots.k*n)*(1+2*B.planes) ≤ B.mask
  stripes : B.slots.k < 2^b
  planes : B.planes < 2^b
  rows : n<2^b

set_option maxRecDepth 4096 in
theorem boot_ports (h : Typed s q side M B) (count : s.reg 35=word b n)
    (L : Limits B n d) :
    let t := execute (boot side) s
    Args t M.sources M.line n M.targets B.slots.k B.planes B.flags ∧
    Cross.Filter.Inputs t B.mask n B.slots.k B.lanes B.shift B.fields B.flags
      B.stride B.planes ∧ t.mem=s.mem := by
  obtain ⟨r,mem,fr⟩ := readers_load side (a:=0)
    (rs:=[71,81,82,70,73,74,75,76,0,43,44,60,61]) (by decide) (by decide)
    (xs:=M.header B) rfl h.1 h.2
  let v := execute (readers side 0 [71,81,82,70,73,74,75,76,0,43,44,60,61]) s
  have row : v.reg 35=word b n := (fr _ (by decide)).trans count
  have base : v.reg 0=word b B.mask := r.2.2.2.2.2.2.2.2.1
  have step : v.reg 43=word b (2^B.shift) := r.2.2.2.2.2.2.2.2.2.1
  have small := L.separate
  have cap := L.capacity
  have fit := L.fit
  intro t
  unfold t boot
  rw [execute_append]
  refine ⟨⟨r.2.2.2.1,r.1,row,r.2.2.2.2.1,r.2.2.2.2.2.1,r.2.2.2.2.2.2.1,
    r.2.2.2.2.2.2.2.1,rfl⟩,⟨⟨?_,?_,?_,?_,r.2.2.2.2.2.2.2.2.2.2.1,small,by omega,L.scale⟩,
    r.2.2.2.2.2.2.2.2.2.2.2.1,r.2.2.2.2.2.2.2.2.2.2.2.2.1,r.2.2.2.2.2.2.2.1,?_,L.spare,L.enough⟩,mem⟩
  · change (v.reg 0).val=_
    rw [base,word_exact (by omega)]
  · change (v.reg 74).val=_
    rw [show v.reg 74=word b B.slots.k from r.2.2.2.2.2.1,word_exact L.stripes]
  · change (v.reg 35).val=_
    rw [row,word_exact L.rows]
  · change (v.reg 43).val=_
    rw [step,word_exact (L.scale.fit.trans Nat.lt_two_pow_self)]
  · change (v.reg 75).val=_
    rw [show v.reg 75=word b B.planes from r.2.2.2.2.2.2.1,word_exact L.planes]

set_option maxRecDepth 4096 in
theorem boot_saved (h : Typed s q side M B) (i : Reg)
    (ok : 20 ≤ i.val ∧ i.val ≤ 39 ∨ 87 ≤ i.val) :
    (execute (boot side) s).reg i=s.reg i := by
  obtain ⟨_,_,fr⟩ := readers_load side (a:=0)
    (rs:=[71,81,82,70,73,74,75,76,0,43,44,60,61]) (by decide) (by decide)
    (xs:=M.header B) rfl h.1 h.2
  rw [boot,execute_append]
  have ne (j : Reg) (le : j.val<20 ∨ 39 < j.val ∧ j.val < 87) : i≠j := by
    rintro rfl;omega
  refine Eq.trans ?_ (fr _ ?_)
  · apply PivotCache.Move.Preserves.value (block_exec _ _)
    simp only [block,PivotCache.Move.Preserves]
    repeat' first | constructor | exact ne _ (by decide)
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    repeat' first | constructor | exact ne _ (by decide)

end WMI.Search.Gather
