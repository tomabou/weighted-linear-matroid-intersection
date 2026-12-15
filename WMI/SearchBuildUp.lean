import WMI.SearchBuildDown

/-! # Returning from each child using arithmetic rather than a stored stack -/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {shield' : Reg → Prop}
variable {G : Grid b}
variable {ls rs : List Line} {up : Bool} {w : Reg} {regs : List Reg}

def turn (G : Grid b) (p q j h : ℕ) :=
  [joinLine false p q (q+G.step),⟨.cross,q+G.step,(G.twin (j+2^h)).addr,0,middle G q⟩,
    projectLine (middle G q) G.ranks (G.cut j) (q+G.step+G.step+G.step)]

theorem same_upper (s : State b) : Same s (execute upper s) := by
  intro r hr
  apply PivotCache.Move.Preserves.value (block_exec _ _)
  simp only [upper,block,PivotCache.Move.Preserves]
  repeat' first | constructor | rintro rfl;revert hr;unfold Care;decide

theorem turn_tick (args : Args G s (p+delta G h) pc (j+2^h) h true)
    (bound : j+2^(h+1) ≤ 2^G.height) (aligned : 2^(h+1) ∣ j)
    (fit : pc+24<2^b) (adr : p+delta G h<2^b) :
    let q := p+delta G h
    ∃ t cpu, Exec tick s cpu t ∧ cpu ≤ 100 ∧
      Emitted s t pc (turn G p q j h) ∧
      Args G t (q+G.step+G.step+G.step) (pc+24) j h false := by
  intro q
  rw [Nat.pow_succ] at bound
  have pos : 0 < (2:ℕ)^h := Nat.pow_pos (by decide)
  have lim := args.fit
  obtain ⟨f,_,eq,which⟩ := args.flags_ok (by omega)
  obtain ⟨u,old⟩ := f.parent_ok (by omega) adr
  let v := execute parent (execute flags s)
  let w := execute upper v
  have fst : w.reg 61=word b (q+G.step) := by
    change Bin.eval .add (v.reg 50) (v.reg 40)=_
    rw [u.pos,u.step,Parser.add]
  have add : w.reg 50=word b (q+G.step+G.step+G.step) := by
    change Bin.eval .add (Bin.eval .add (w.reg 61) (v.reg 40)) (v.reg 40)=_
    rw [fst,u.step,Parser.add,Parser.add]
  have dst : w.reg 62=word b (middle G q) := by
    change Bin.eval .add (Bin.eval .add (w.reg 61) (v.reg 40)) (v.reg 41)=_
    rw [fst,u.step,u.offset,Parser.add,Parser.add];rfl
  have tag : w.reg 63=word b (G.twin (j+2^h)).addr := by
    change v.mem (Bin.eval .add (Bin.eval .add (v.reg 45)
      (Bin.eval .add (v.reg 53) (v.reg 53))) (v.reg 47))=_
    rw [u.geometry,u.idx,u.unit,Parser.add,Parser.add,Parser.add,←two_mul]
    exact (u.dir _ (by omega)).2
  have idx : w.reg 53=word b j := by
    change Bin.eval .sub (v.reg 53) (v.reg 54)=_
    rw [u.idx,u.width,Parser.sub (by omega) (by omega),Nat.add_sub_cancel]
  have key : w.reg 65=word b (G.cut j) := by
    change v.mem (Bin.eval .add (v.reg 45) (Bin.eval .add (w.reg 53) (w.reg 53)))=_
    rw [u.geometry,idx,Parser.add,Parser.add,←two_mul]
    exact (u.dir _ (by omega)).1
  have next : Args G w (q+G.step+G.step+G.step) pc j h false :=
    u.pure (same_upper v) rfl ⟨add,u.out,idx,u.width,rfl⟩
  have data : Trials.Values w upperRegs (encode (turn G p q j h)) :=
    ⟨u.zero,u.zero,u.unit,u.zero,old,u.pos,u.zero,fst,u.zero,u.zero,u.zero,u.zero,fst,tag,
      u.zero,dst,u.unit,u.zero,u.zero,u.zero,dst,u.ranks,key,add,trivial⟩
  obtain ⟨out,post⟩ := written next (by decide) data fit
  have ret : (execute flags s).reg 55≠word b 0 := by
    rw [f.back];exact Trials.nz (by omega)
  have notroot : (execute flags s).reg 62=word b 0 :=
    eq.trans (by rw [ite_eq_right (by omega : ¬2^h=2^G.height)])
  have sel : v.reg 63≠word b 0 := by
    change (execute flags s).reg 63≠_
    rw [which,(pivot_bit _ _ aligned).2]
    intro bad
    have hh := congrArg Fin.val bad
    rw [word_exact (by omega),word_val,Nat.zero_mod] at hh
    omega
  exact ⟨_,_,.seq (block_exec _ _) (.yes ret (.no notroot
    (.seq (block_exec _ _) (.yes sel (.seq (block_exec _ _) (block_exec _ _)))))),by decide,
    Emitted.before (same_flags _) rfl (Emitted.before (same_parent _) rfl
      (Emitted.before (same_upper v) rfl out)),post⟩

theorem same_lower (s : State b) : Same s (execute lower s) := by
  intro r hr
  apply PivotCache.Move.Preserves.value (block_exec _ _)
  simp only [lower,block,PivotCache.Move.Preserves]
  repeat' first | constructor | rintro rfl;revert hr;unfold Care;decide

theorem last_tick (args : Args G s (p+delta G h) pc j h true)
    (bound : j+2^(h+1) ≤ 2^G.height) (aligned : 2^(h+1) ∣ j)
    (fit : pc+8<2^b) (adr : p+delta G h<2^b) :
    let q := p+delta G h
    ∃ t cpu, Exec tick s cpu t ∧ cpu ≤ 100 ∧
      Emitted s t pc [joinLine true (p+G.offset) q (q+G.step)] ∧
      Args G t (q+G.step) (pc+8) j (h+1) true := by
  intro q
  rw [Nat.pow_succ] at bound
  have pos : 0 < (2:ℕ)^h := Nat.pow_pos (by decide)
  obtain ⟨f,_,eq,which⟩ := args.flags_ok (by omega)
  obtain ⟨u,old⟩ := f.parent_ok (by omega) adr
  let v := execute parent (execute flags s)
  let w := execute lower v
  have add : w.reg 50=word b (q+G.step) := by
    change Bin.eval .add (v.reg 50) (v.reg 40)=_
    rw [u.pos,u.step,Parser.add]
  have offset : w.reg 64=word b (p+G.offset) := by
    change Bin.eval .add (v.reg 64) (v.reg 41)=_
    rw [old,u.offset,Parser.add]
  have width : w.reg 54=word b (2^(h+1)) := by
    change Bin.eval .add (v.reg 54) (v.reg 54)=_
    rw [u.width,Parser.add,Nat.pow_succ,mul_two]
  have next : Args G w (q+G.step) pc j (h+1) true :=
    u.pure (same_lower v) rfl ⟨add,u.out,u.idx,width,u.back⟩
  have data : Trials.Values w lowerRegs (encode [joinLine true (p+G.offset) q (q+G.step)]) :=
    ⟨u.zero,u.zero,u.zero,u.unit,offset,u.pos,u.zero,add,trivial⟩
  obtain ⟨out,post⟩ := written next (by decide) data fit
  have ret : (execute flags s).reg 55≠word b 0 := by
    rw [f.back];exact Trials.nz (by omega)
  have notroot : (execute flags s).reg 62=word b 0 :=
    eq.trans (by rw [ite_eq_right (by omega : ¬2^h=2^G.height)])
  have sel : v.reg 63=word b 0 := which.trans (by rw [(pivot_bit _ _ aligned).1])
  exact ⟨_,_,.seq (block_exec _ _) (.yes ret (.no notroot
    (.seq (block_exec _ _) (.no sel (.seq (block_exec _ _) (block_exec _ _)))))),by decide,
    Emitted.before (same_flags _) rfl (Emitted.before (same_parent _) rfl
      (Emitted.before (same_lower v) rfl out)),post⟩

end WMI.Search.Build
