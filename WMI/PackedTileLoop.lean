import WMI.PackedTileTariff
import WMI.PackedWalk

/-! Runtime clipped traversal of a tiling axis. The loop visits exactly the
ceiling number of slabs, including the last partial slab; it computes its
offset and extent on the machine and never reads a list of tiles. -/
namespace WMI.Packed.Tile
open WMI.RAM WMI.Packed.Walk
variable {b k x m u : ℕ} {s t : State b}

structure Axis where
  offset : Reg
  left : Reg
  size : Reg
  cap : Reg
  test : Reg
  apart : offset≠left ∧ offset≠size ∧ offset≠cap ∧ offset≠test ∧
    left≠size ∧ left≠cap ∧ left≠test ∧ size≠cap ∧ size≠test ∧ cap≠test

def Axis.choose (G : Axis) : Cmd :=
  .seq (.op (.alu .lt G.test G.left G.cap))
    (.branch G.test (.op (.mov G.size G.left)) (.op (.mov G.size G.cap)))

def Axis.advance (G : Axis) : List Op :=
  [.alu .sub G.left G.left G.size,.alu .add G.offset G.offset G.size]

def Axis.sweep (G : Axis) (call : Cmd) : Cmd :=
  .loop G.left (.seq G.choose (.seq call (block G.advance)))

structure Axis.Cursor (G : Axis) (s : State b) (x m u : ℕ) : Prop where
  offset : s.reg G.offset=word b x
  left : s.reg G.left=word b m
  cap : s.reg G.cap=word b u

structure Axis.Prepared (G : Axis) (s : State b) (x m u : ℕ) : Prop where
  cursor : G.Cursor s x m u
  size : s.reg G.size=word b (min m u)

variable {G : Axis}

theorem Axis.choose_exec (P : G.Cursor s x m u) (hm : m<2^b) (hu : u<2^b) :
    ∃ t k, Exec G.choose s k t ∧ k≤4 ∧ G.Prepared t x m u ∧ t.mem=s.mem := by
  obtain ⟨ol,os,oc,ot,ls,lc,lt,sc,st,ct⟩ := G.apart
  let v := s.put G.test (Bin.eval .lt (s.reg G.left) (s.reg G.cap))
  have off : v.reg G.offset=word b x := (State.put_ne _ _ ot).trans P.offset
  have rem : v.reg G.left=word b m := (State.put_ne _ _ lt).trans P.left
  have cap : v.reg G.cap=word b u := (State.put_ne _ _ ct).trans P.cap
  have flag : v.reg G.test=word b (if m<u then 1 else 0) := by
    change (s.put G.test (Bin.eval .lt (s.reg G.left) (s.reg G.cap))).reg G.test=_
    rw [State.put_eq,P.left,P.cap,Bin.eval,word_exact hm,word_exact hu]
  have first : Exec (.op (.alu .lt G.test G.left G.cap)) s 1 v := .op
  by_cases h : m<u
  · have nz : v.reg G.test≠word b 0 := by
      rw [flag,ite_eq_left h]
      exact wNonzero (lt_of_le_of_lt (show 1≤u by omega) hu) (by decide)
    refine ⟨v.put G.size (v.reg G.left),_,.seq first (.yes nz .op),by decide,⟨⟨?_,?_,?_⟩,?_⟩,rfl⟩
    · exact (State.put_ne _ _ os).trans off
    · exact (State.put_ne _ _ ls).trans rem
    · exact (State.put_ne _ _ sc.symm).trans cap
    · rw [State.put_eq,rem,min_eq_left h.le]
  · have hz : v.reg G.test=word b 0 := by rw [flag,ite_eq_right h]
    refine ⟨v.put G.size (v.reg G.cap),_,.seq first (.no hz .op),by decide,⟨⟨?_,?_,?_⟩,?_⟩,rfl⟩
    · exact (State.put_ne _ _ os).trans off
    · exact (State.put_ne _ _ ls).trans rem
    · exact (State.put_ne _ _ sc.symm).trans cap
    · rw [State.put_eq,cap,min_eq_right (by omega)]

theorem Axis.advance_post (I : G.Prepared s x m u) (hm : m<2^b) :
    G.Cursor (execute G.advance s) (x+min m u) (m-min m u) u ∧
      (execute G.advance s).mem=s.mem := by
  obtain ⟨ol,os,oc,ot,ls,lc,lt,sc,st,ct⟩ := G.apart
  change G.Cursor ((s.put G.left (Bin.eval .sub (s.reg G.left) (s.reg G.size))).put G.offset
    (Bin.eval .add ((s.put G.left (Bin.eval .sub (s.reg G.left) (s.reg G.size))).reg G.offset)
      ((s.put G.left (Bin.eval .sub (s.reg G.left) (s.reg G.size))).reg G.size))) _ _ _ ∧ _
  refine ⟨⟨?_,?_,?_⟩,rfl⟩
  · rw [State.put_eq,State.put_ne _ _ ol,State.put_ne _ _ ls.symm,I.cursor.offset,I.size,wAdd]
  · rw [State.put_ne _ _ ol.symm,State.put_eq,I.cursor.left,I.size,wSub hm (Nat.min_le_left _ _)]
  · rw [State.put_ne _ _ oc.symm,State.put_ne _ _ lc.symm,I.cursor.cap]

theorem parts_step (hm : 0<m) (hu : 0<u) :
    Rows.parts m u=Rows.parts (m-min m u) u+1 := by
  by_cases h : u≤m
  · unfold Rows.parts
    rw [min_eq_right h]
    calc
      (m+u-1)/u = (m+u-1-u)/u+1 := Nat.div_eq_sub_div hu (by omega)
      _ = (m-u+u-1)/u+1 := by rw [show m+u-1-u=m-u+u-1 by omega]
  · unfold Rows.parts
    rw [min_eq_left (by omega),Nat.sub_self,Nat.zero_add,Nat.div_eq_of_lt (by omega : u-1<u),Nat.zero_add]
    apply Nat.le_antisymm
    · have ht : m+u-1<2*u := by omega
      have := (Nat.div_lt_iff_lt_mul hu).mpr ht
      omega
    · exact (Nat.le_div_iff_mul_le hu).mpr (by omega)

inductive Axis.Trace (G : Axis) (call : Cmd) (u : ℕ)
    (I : ℕ → ℕ → State b → Prop) : ℕ → ℕ → State b → State b → ℕ → Prop
  | done (j : ℕ) (s : State b) : Trace G call u I j 0 s s 0
  | more {j m : ℕ} {s v w t : State b} {c k d : ℕ} :
    Exec G.choose s d v → Exec call v c w →
    Trace G call u I (j+min m u) (m-min m u) (execute G.advance w) t k →
    Trace G call u I j m s t (c+k)

theorem Axis.sweep_exec {call : Cmd} {I : ℕ → ℕ → State b → Prop} {fee : ℕ}
    (hu : 0<u) (huFit : u<2^b) (fit : x+m<2^b)
    (P : G.Cursor s x m u) (inv : I x m s)
    (stage : ∀ {j left} {a v : State b} {n}, 0<left → j+left=x+m →
      I j left a → Exec G.choose a n v → G.Prepared v j left u →
      ∃ w k, Exec call v k w ∧ k≤fee ∧ G.Prepared w j left u ∧
        I (j+min left u) (left-min left u) (execute G.advance w)) :
    ∃ t k billed, Exec (G.sweep call) s k t ∧ k≤billed+8*Rows.parts m u+1 ∧
      billed≤fee*Rows.parts m u ∧ G.Cursor t (x+m) 0 u ∧ I (x+m) 0 t ∧
      G.Trace call u I x m s t billed := by
  have gen : ∀ left j, j+left=x+m → ∀ a : State b, G.Cursor a j left u → I j left a →
      ∃ t k billed, Exec (G.sweep call) a k t ∧ k≤billed+8*Rows.parts left u+1 ∧
      billed≤fee*Rows.parts left u ∧ G.Cursor t (x+m) 0 u ∧ I (x+m) 0 t ∧
      G.Trace call u I j left a t billed := by
    intro left
    induction left using Nat.strong_induction_on with
    | h left ih =>
      intro j eq a A H
      by_cases e : left=0
      · subst left
        have eq' : j=x+m := by omega
        refine ⟨a,1,0,.stop A.left,by omega,by omega,?_,?_,.done _ _⟩
        · rwa [←eq']
        · rwa [←eq']
      · have hf : left<2^b := by omega
        have pos : 0<left := Nat.pos_of_ne_zero e
        obtain ⟨v,jump,J,dev,shape,_⟩ := choose_exec A hf huFit
        obtain ⟨w,paid,W,cost,next,C⟩ := stage pos eq H J shape
        have dPos : 0<min left u := lt_min pos hu
        have nextEq : j+min left u+(left-min left u)=x+m := by have := Nat.min_le_left left u;omega
        obtain ⟨t,k,bill,go,price,pay,out,finish,T⟩ := ih (left-min left u) (by omega)
          (j+min left u) nextEq _ (advance_post next hf).1 C
        have flag : a.reg G.left≠word b 0 := by rw [A.left];exact wNonzero hf pos
        refine ⟨t,_,paid+bill,.more flag (.seq J (.seq W (block_exec _ _))) go,?_,?_,out,finish,.more J W T⟩
        · rw [parts_step pos hu]
          change 1+(jump+(paid+2))+1+k≤_
          omega
        · rw [parts_step pos hu,Nat.mul_add,Nat.mul_one]
          omega
  exact gen m x rfl s P inv

def rowAxis : Axis := ⟨214,215,216,217,218,by decide⟩
def columnAxis : Axis := ⟨219,220,221,222,223,by decide⟩
def depthAxis : Axis := ⟨224,225,226,227,228,by decide⟩

end WMI.Packed.Tile
