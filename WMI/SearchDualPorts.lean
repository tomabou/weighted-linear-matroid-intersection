import WMI.SearchDualFilter

/-! # Two independent lane-stream cursors on the same RAM -/
namespace WMI.Search.Dual
open WMI.RAM WMI.Search.Cut WMI.Search.Cross WMI.Search.Splice
variable {b p d n q k l j h c a r : ℕ} {s t u : State b}
variable {f : Frozen} {caps : Budget} {x : Packet} {xs : List Token} {ys zs : List Packet}
variable {i : Bool} {v : Node} {rs : Parts} {C : Slots b} {prior : Seen}

variable {a' p' q' d' z w m : ℕ} {B : Nested.Dispatch.Panel b}

variable {c' n' : ℕ} {tokens : List Token}

def base (i : Bool) : Reg := if i then 60 else 56
def size (i : Bool) : Reg := if i then 61 else 57
def width (i : Bool) : Reg := if i then 62 else 58
def ptr (i : Bool) : Reg := if i then 63 else 59

structure Cache (i : Bool) (s : State b) (C : Slots b) (a p : ℕ) : Prop where
  table : s.reg (base i)=word b a
  count : s.reg (size i)=word b C.k
  lanes : s.reg (width i)=word b (2*C.L)
  input : s.reg (ptr i)=word b p

structure Ports (s : State b) (q n d c : ℕ) : Prop where
  read : s.reg 72=word b q
  left : s.reg 73=word b n
  dest : s.reg 74=word b d
  one : s.reg 79=word b 1
  count : s.reg 80=word b c

def Bank (f : Frozen) (i : Bool) (prior : Seen) (ys : List Packet)
    (s : State b) (d j : ℕ) :=
  ∃ C a p rs, Cache i s C a p ∧ Deck C s a p d rs ∧ Ready f i C prior ys rs ∧ Splice.fee rs = j

def Fixed (i : Bool) (s t : State b) :=
  ∀ r : Reg, r.val < 72 → r ≠ ptr i → t.reg r=s.reg r

theorem Bank.frame (h : Bank f i prior ys s d j)
    (le : d ≤ d') (fit : d' < 2^b)
    (fr : ∀ z : Word b, z.val < d → t.mem z=s.mem z)
    (reg : ∀ r : Reg, r.val < 72 →
      (r=base i ∨ r=size i ∨ r=width i ∨ r=ptr i) → t.reg r=s.reg r) :
    Bank f i prior ys t d' j := by
  obtain ⟨C,a,p,rs,key,data,view,fee⟩ := h
  refine ⟨C,a,p,rs,⟨?_,?_,?_,?_⟩,data.frame le fit fr,view,fee⟩
  · rw [reg _ (by cases i <;> decide) (by simp),key.table]
  · rw [reg _ (by cases i <;> decide) (by simp),key.count]
  · rw [reg _ (by cases i <;> decide) (by simp),key.lanes]
  · rw [reg _ (by cases i <;> decide) (by simp),key.input]

theorem Bank.jump (h : Bank f (!i) prior (.row v::ys) s d j)
    (hit : side v=i)
    (le : d ≤ d') (fit : d' < 2^b)
    (fr : ∀ z : Word b, z.val < d → t.mem z=s.mem z)
    (reg : Fixed i s t) :
    Bank f (!i) (v::prior) ys t d' j := by
  obtain ⟨C,a,p,rs,key,data,view,fee⟩ := h.frame le fit fr (by
    intro r hr keys
    exact reg _ hr (by rcases keys with rfl|rfl|rfl|rfl <;> cases i <;> decide))
  exact ⟨C,a,p,rs,key,data,passed view (by simp [hit]),fee⟩

def recall (i : Bool) : List Op :=
  [.mov 75 (base i),.mov 76 (size i),.mov 77 (width i),.mov 78 (ptr i)]
def serve (i : Bool) := Cmd.seq (block (recall i)) (.seq Splice.expand (.op (.mov (ptr i) 78)))

theorem reg_expand (go : Exec Splice.expand s k t) (j : Reg)
    (keep : j.val<72 ∨ 87 ≤ j.val) : t.reg j=s.reg j := by
  have ne (r : Reg) (h : 72 ≤ r.val ∧ r.val<87) : j ≠ r := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value go
  simp only [Splice.expand,Splice.setup,Splice.stripes,stripe,header,lanes,emit,loadLane,push,bump,
    block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

theorem serve_one (h : Bank f i prior (.row v::ys) s d j) (hit : side v=i)
    (ports : Ports s q n d c) (fit : d+2*(fresh f prior v).length < 2^b) :
    let ts := fresh f prior v
    ∃ t cpu j', Exec (serve i) s cpu t ∧ cpu+j' ≤ j+8 ∧
      Done s t d ts ∧ Ports t q n (d+2*ts.length) (c+ts.length) ∧
      Bank f i (v::prior) ys t (d+2*ts.length) j' ∧ Fixed i s t := by
  obtain ⟨C,a,p,rs,key,data,view,rfl⟩ := h
  obtain ⟨small,clean,eq,tail⟩ := picked view hit
  let u := execute (recall i) s
  let left := rs.take C.k
  let right := rs.drop C.k
  have parts : left++right=rs := List.take_append_drop _ _
  have len : left.length=C.k := by rw [show left=rs.take C.k from rfl,List.length_take,min_eq_left small]
  have er : encode left++encode right=encode rs := by
    simpa [encode] using congrArg encode parts
  have ready : Splice.Ready C u a q n d p c (encode left++encode right) := by
    rw [er]
    refine ⟨⟨ports.read,ports.left,ports.dest,?_,?_,?_,?_,ports.one,ports.count⟩,
      written_same (s:=s) rfl data.data,data.table.same rfl,data.low,data.gap,data.fit,data.stripes⟩
    all_goals cases i <;> first | exact key.table | exact key.count | exact key.lanes | exact key.input
  dsimp only
  rw [←eq,cross_length] at fit ⊢
  obtain ⟨z,go,done,post⟩ := consume ready len clean fit
  let t := (Op.mov (ptr i) 78).exec z
  have reg (r : Reg) (hr : r.val<72) : z.reg r=s.reg r := by
    rw [reg_expand go r (.inl hr)]
    exact PivotCache.Move.Preserves.value (block_exec (recall i) s) (by
      have ne (j : Reg) (ok : 72 ≤ j.val) : r ≠ j := by rintro rfl;omega
      simp only [recall,block,PivotCache.Move.Preserves]
      repeat' first | constructor | exact ne _ (by decide))
  have fix : Fixed i s t := by
    intro r hr ne
    exact (State.put_ne _ _ ne).trans (reg r hr)
  refine ⟨t,_,Splice.fee right,.seq (block_exec _ _) (.seq go .op),?_,
    done_pre (t:=u) rfl (done_same (s:=z) rfl done),?_,?_,fix⟩
  · have e : Splice.fee rs=Splice.fee left+Splice.fee right := by rw [←fee_add,parts]
    rw [e,show Splice.fee left=7*C.k+15*bits left by rw [Splice.fee,len]]
    change 4+(7*C.k+15*bits left+3+1)+Splice.fee right ≤ _
    omega
  · cases i <;> exact ⟨post.upper,post.left,post.dest,post.one,post.written⟩
  · exact ⟨C,a,_,right,⟨(fix _ (by cases i <;> decide) (by cases i <;> decide)).trans key.table,
      (fix _ (by cases i <;> decide) (by cases i <;> decide)).trans key.count,
      (fix _ (by cases i <;> decide) (by cases i <;> decide)).trans key.lanes,
      (State.put_eq _ _ _).trans post.input⟩,
      ⟨written_same (s:=z) rfl post.data,post.table.same rfl,post.low,post.gap,post.fit,post.stripes⟩,
      tail,rfl⟩

end WMI.Search.Dual
