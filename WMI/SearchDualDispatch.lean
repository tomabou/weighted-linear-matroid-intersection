import WMI.SearchDualWeave

/-! # Uniform recursive DFS dispatcher with two orientation-specific numerical loaders -/
namespace WMI.Search.Dual
open WMI.RAM WMI.Search.Cut WMI.Search.Cross WMI.Search.Splice
variable {b p d n q k l j h c a r : ℕ} {s t u : State b}
variable {f : Frozen} {caps : Budget} {x : Packet} {xs : List Token} {ys zs : List Packet}
variable {i : Bool} {v : Node} {rs : Parts} {C : Slots b} {prior : Seen}

variable {a' p' q' d' z w m : ℕ} {B : Nested.Dispatch.Panel b}

open WMI.Search.Nested.Dispatch
variable {shield : Reg → Prop} {origin : State b} {load left right : Cmd} {e : ℕ}
variable {A : Twin b} {us vs : Parts}

def command (left right : Cmd) := Cmd.seq (.op (.mov 92 2)) (mix left right)

def bus (b : ℕ) (left right : Cmd) (shield : Reg → Prop) : Bus b (Twin b) where
  line := fun B p d => ⟨.cross,p,B.addr,0,d⟩
  fee := fun B ys => B.time ys+28
  required := fun origin h B p a d e f ys =>
    Paired ys ∧ Route left right shield origin h B p a d e f ys

theorem actual {trial : Budget}
    (route : Route left right shield origin h A p a d e f (Nested.result f xs trial)) :
    (bus b left right shield).required origin h A p a d e f (Nested.result f xs trial) :=
  ⟨paired _ _ _,route⟩

theorem sound (b : ℕ) (left right : Cmd) (shield : Reg → Prop)
    (scratch : ¬shield 92) : Sound (bus b left right shield) (command left right) shield := by
  refine ⟨?_⟩
  intro origin s h p a d e caps A f ys ok ctrl input
  obtain ⟨pairs,route⟩ := ok
  apply Nested.Dispatch.singleton
  intro pc n _ dec
  let start := execute fetch s
  let u := (Op.mov 92 2).exec ((Op.mov 34 0).exec start)
  have keep (r : Reg) (hi : 87 ≤ r.val) (ne : r ≠ 92) : u.reg r=start.reg r := by
    have no : r ≠ 34 := by rintro rfl;revert hi;decide
    exact (State.put_ne _ _ ne).trans (State.put_ne _ _ no)
  have pre : Zone shield h a origin u :=
    ⟨ctrl.mem,fun r hr pass =>
      ((keep r (by omega) (by rintro rfl;exact scratch pass)).trans (fetch_kept _ _ hr)).trans
        (ctrl.keep _ hr pass)⟩
  have tape : Tape u p A.addr ys :=
    ⟨dec.input,dec.arg,input.2.1,input.2.2,written_same (s:=s) rfl input.1,pairs⟩
  obtain ⟨t,cpu,go,le,kept,fr,out,size⟩ := run_mix route pre tape
  let r := (Op.mov 24 80).exec t
  have post (j : Reg) (hi : 87 ≤ j.val) : r.reg j=t.reg j := by
    have ne : j ≠ 24 := by rintro rfl;revert hi;decide
    exact State.put_ne _ _ ne
  refine ⟨r,_,.seq .op (.seq (.seq .op go) .op),?_,?_,⟨fr.mem,?_⟩,written_same (s:=t) rfl out,size⟩
  · change 1+(1+cpu+1)+25 ≤ A.time ys+28
    omega
  · exact fun i hi lim => ((post i hi).trans (kept i hi lim)).trans
      (keep i hi (by rintro rfl;revert lim;decide))
  · intro i hi pass
    exact ((post i (by omega)).trans (fr.keep i hi pass)).trans
      ((keep i (by omega) (by rintro rfl;exact scratch pass)).trans (fetch_kept _ i hi))

variable {T : Nested.Dispatch.Plan (Twin b)} {pc : ℕ} {ss : List Seed}

theorem packed_dual (scratch : ¬shield 92) (h : Nested.Ordered f) (ok : Nested.Correct f ss)
    (st : Start (bus b left right shield) T s pc a p d e f ss caps)
    (text : (Nested.Dispatch.code (command left right)).span < 2^b) :
    ∃ t k, run (compile (Nested.Dispatch.code (command left right))) k (word b 0) s = some t ∧
      k ≤ charge (bus b left right shield) T f ss caps+1 ∧ deliver t e (epoch caps f.dag ss [] []) ∧
      Zone (fun i => shield i ∧ i ≠ 162 ∧ i ≠ 164)
        d (e+2*(Nested.result (Nested.full f) (Nested.roots ss) caps).length) s t := by
  obtain ⟨t,k,go,hk,done,fr⟩ := Nested.Dispatch.exec (sound b left right shield scratch) h ok st
  exact ⟨t,_,go.run_compile text,by omega,done,fr⟩

end WMI.Search.Dual
