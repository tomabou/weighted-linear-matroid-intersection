import WMI.SearchBuildCode

/-! # Descending to the high child and processing singleton intervals -/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {shield' : Reg → Prop}
variable {G : Grid b}
variable {ls rs : List Line} {up : Bool} {w : Reg} {regs : List Reg}

theorem same_leaf (s : State b) : Same s (execute leaf s) := by
  intro r hr
  apply PivotCache.Move.Preserves.value (block_exec _ _)
  simp only [leaf,block,PivotCache.Move.Preserves]
  repeat' first | constructor | rintro rfl;revert hr;unfold Care;decide

theorem atom_tick (args : Args G s p pc j 0 false)
    (bound : j+1 ≤ 2^G.height) (fit : pc+8<2^b) (adr : p+G.step<2^b) :
    ∃ t cpu, Exec tick s cpu t ∧ cpu ≤ 100 ∧
      Emitted s t pc [leafLine p (p+G.step) (atom G p)] ∧
      Args G t (p+G.step) (pc+8) j 0 true := by
  obtain ⟨u,eq,_,_⟩ := args.flags_ok bound
  let v := execute flags s
  let w := execute leaf v
  have add : w.reg 50=word b (p+G.step) := by
    change Bin.eval .add (v.reg 50) (v.reg 40)=_
    rw [u.pos,u.step,Parser.add]
  have next : Args G w (p+G.step) pc j 0 true :=
    u.pure (same_leaf v) rfl ⟨add,u.out,u.idx,u.width,rfl⟩
  have m : w.reg 61=word b (p+G.step-8*G.n) := by
    change Bin.eval .sub (w.reg 50) (v.reg 42)=_
    rw [add,u.marks,Parser.sub (by have := args.gap;omega) adr]
  have data : Trials.Values w leafRegs (encode [leafLine p (p+G.step) (atom G p)]) :=
    ⟨u.zero,u.unit,u.zero,u.zero,u.pos,add,u.atoms,m,trivial⟩
  obtain ⟨out,post⟩ := written next (by decide) data fit
  have one : 1 < 2^b := by omega
  have flag : v.reg 61≠word b 0 := eq.symm ▸ Trials.nz one
  refine ⟨_,_,.seq (block_exec _ _) (.no u.back (.yes flag
    (.seq (block_exec _ _) (block_exec _ _)))),by decide,
    Emitted.before (same_flags s) rfl (Emitted.before (same_leaf v) rfl out),post⟩

theorem same_descend (s : State b) : Same s (execute descend s) := by
  intro r hr
  apply PivotCache.Move.Preserves.value (block_exec _ _)
  simp only [descend,block,PivotCache.Move.Preserves]
  repeat' first | constructor | rintro rfl;revert hr;unfold Care;decide

theorem down_tick (args : Args G s p pc j (h+1) false)
    (bound : j+2^(h+1) ≤ 2^G.height) (fit : pc+8<2^b) :
    ∃ t cpu, Exec tick s cpu t ∧ cpu ≤ 100 ∧
      Emitted s t pc [projectLine p G.ranks (G.cut (j+2^h)) (p+G.step)] ∧
      Args G t (p+G.step) (pc+8) (j+2^h) h false := by
  obtain ⟨u,eq,_,_⟩ := args.flags_ok bound
  let v := execute flags s
  let w := execute descend v
  have pos : 0 < (2:ℕ)^h := Nat.pow_pos (by decide)
  have lim := args.fit
  have add : w.reg 50=word b (p+G.step) := by
    change Bin.eval .add (v.reg 50) (v.reg 40)=_
    rw [u.pos,u.step,Parser.add]
  have half : w.reg 54=word b (2^h) := by
    change Bin.eval .shr (v.reg 54) (v.reg 47)=_
    rw [u.width,u.unit,Bin.eval,word_exact (by omega : 1 < 2^b),
      ite_eq_left u.bits,word_exact (by omega : 2^(h+1)<2^b),Nat.shiftRight_eq_div_pow,
      Nat.pow_succ];congr 1;omega
  have mid : w.reg 53=word b (j+2^h) := by
    change Bin.eval .add (v.reg 53) (w.reg 54)=_
    rw [u.idx,half,Parser.add]
  have next : Args G w (p+G.step) pc (j+2^h) h false :=
    u.pure (same_descend v) rfl ⟨add,u.out,mid,half,u.back⟩
  rw [Nat.pow_succ] at bound
  have m : w.reg 61=word b (G.cut (j+2^h)) := by
    change v.mem (Bin.eval .add (v.reg 45) (Bin.eval .add (w.reg 53) (w.reg 53)))=_
    rw [u.geometry,mid,Parser.add,Parser.add,←two_mul]
    exact (u.dir _ (by omega)).1
  have data : Trials.Values w downRegs (encode [projectLine p G.ranks (G.cut (j+2^h)) (p+G.step)]) :=
    ⟨u.unit,u.zero,u.zero,u.zero,u.pos,u.ranks,m,add,trivial⟩
  obtain ⟨out,post⟩ := written next (by decide) data fit
  have flag : v.reg 61=word b 0 :=
    eq.trans (by rw [Nat.pow_succ,ite_eq_right (by omega : ¬2^h*2=1)])
  exact ⟨_,_,.seq (block_exec _ _) (.no u.back (.no flag
    (.seq (block_exec _ _) (block_exec _ _)))),by decide,
    Emitted.before (same_flags s) rfl (Emitted.before (same_descend v) rfl out),post⟩

end WMI.Search.Build
