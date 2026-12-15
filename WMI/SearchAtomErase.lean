import WMI.SearchAtomReuse

/-! # A single token's sparse clear touches the four possible role marks. -/
namespace WMI.Search.Atom.Reuse
open WMI.RAM WMI.Search.Cross WMI.Search.Splice
variable {b z n a p r d c g : ℕ} {s t y : State b} {m : Seen} {xs ys : List Packet}
variable {J : Job} {v : Node} {rows : Bool} {desc : Node → Mode} {ts : List Token}
variable {x : Token} {P : Skeleton}

def erase : List Op :=
  [.alu .mul 6 18 16,.alu .add 6 5 6,.alu .add 6 6 19,
   .store 6 14,.alu .add 6 6 13,.store 6 14,.alu .add 6 6 13,
   .store 6 14,.alu .add 6 6 13,.store 6 14]

def clear4 (s : State b) (i : ℕ) :=
  (((s.write (word b i) (word b 0)).write (word b (i+1)) (word b 0)).write
     (word b (i+2)) (word b 0)).write (word b (i+3)) (word b 0)

structure Cursor (J : Job) (s : State b) (p n : ℕ) : Prop where
  base : s.reg 5=word b J.z
  src : s.reg 11=word b p
  left : s.reg 12=word b n
  unit : s.reg 13=word b 1
  zero : s.reg 14=word b 0
  stride : s.reg 18=word b 8
  off : s.reg 19=word b 3

theorem effect (h : Cursor J s p n) (label : s.reg 16=word b g) :
    let t := execute erase s
    Cursor J t p n ∧ t.mem=(clear4 s (J.z+8*g+3)).mem := by
  intro t
  refine ⟨⟨h.base,h.src,h.left,h.unit,h.zero,h.stride,h.off⟩,?_⟩
  simp only [t,erase,execute_cons,execute_nil,Op.exec,State.write_reg,
    State.put_eq,State.put_ne _ _ (show (5:Reg)≠6 by decide),
    State.put_ne _ _ (show (13:Reg)≠6 by decide),State.put_ne _ _ (show (14:Reg)≠6 by decide),
    State.put_ne _ _ (show (19:Reg)≠6 by decide),h.base,h.unit,h.zero,h.stride,h.off,label,mul,Parser.add]
  rfl

def Delta (J : Job) (s t : State b) :=
  ∀ u : Word b, t.mem u=s.mem u ∨ (J.z≤u.val ∧ u.val<J.z+8*J.n ∧ t.mem u=word b 0)

theorem Delta.chain (h : Delta J s t) (k : Delta J t y) : Delta J s y := by
  intro u
  rcases k u with eq|clr
  · rw [eq];exact h u
  · exact Or.inr clr

theorem Delta.frame (h : Delta J s t) (u : Word b) (out : u.val<J.z ∨ J.z+8*J.n≤u.val) :
    t.mem u=s.mem u := (h u).resolve_right (fun x => by omega)

theorem Delta.keep (h : Delta J s t) {u : Word b} (eq : s.mem u=word b 0) :
    t.mem u=word b 0 := (h u).elim (fun a => a.trans eq) (fun a => a.2.2)

theorem wipe_one (s : State b) {i : ℕ} (lo : J.z ≤ i) (hi : i<J.z+8*J.n)
    (width : J.z+8*J.n<2^b) : Delta J s (s.write (word b i) (word b 0)) := by
  intro u
  by_cases eq : u=word b i
  · subst u;right;rw [State.write_eq,word_exact (by omega)]
    exact ⟨lo,hi,rfl⟩
  · exact Or.inl (State.write_ne _ _ eq)

theorem wiped (s : State b) (sm : g<J.n) (width : J.z+8*J.n<2^b) :
    let t := clear4 s (J.z+8*g+3)
    Delta J s t ∧ ∀ v, Parser.label v=g → t.mem (word b (index J v))=word b 0 := by
  let i := J.z+8*g+3
  intro t
  have h₀ := wipe_one s (i:=i) (by unfold i;omega) (by unfold i;omega) width
  have h₁ := wipe_one (s.write (word b i) (word b 0)) (i:=i+1)
    (by unfold i;omega) (by unfold i;omega) width
  have h₂ := wipe_one ((s.write (word b i) (word b 0)).write (word b (i+1)) (word b 0))
    (i:=i+2) (by unfold i;omega) (by unfold i;omega) width
  have h₃ := wipe_one (((s.write (word b i) (word b 0)).write (word b (i+1))
    (word b 0)).write (word b (i+2)) (word b 0)) (i:=i+3)
    (by unfold i;omega) (by unfold i;omega) width
  refine ⟨((h₀.chain h₁).chain h₂).chain h₃,?_⟩
  intro v eq
  rw [index,eq]
  rcases v with ⟨_|_,_⟩|⟨_|_,_⟩
  · exact h₃.keep (h₂.keep (h₁.keep (State.write_eq _ _ _)))
  · exact h₃.keep (h₂.keep (State.write_eq _ _ _))
  · exact h₃.keep (State.write_eq _ _ _)
  · exact State.write_eq _ _ _

end WMI.Search.Atom.Reuse
