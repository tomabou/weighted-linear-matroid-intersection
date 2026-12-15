import WMI.SearchRebaseDecode

/-! # Fixed decoder followed by the measured relocation loop -/
namespace WMI.Search.Build.Rebase
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m pc z x y : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {ss : List Seed} {J : Trials.Job} {origin : State b}
variable {R : ℕ → ℕ → ℕ}
variable {D : Atlas}

def command := Cmd.seq (block prologue) loop

theorem hold (i : Reg) (safe : i=90 ∨ i=91 ∨ shield i) :
    (execute prologue s).reg i=s.reg i := by
  have ne (j : Reg) (h : j.val<90 ∨ j=92 ∨ j=142 ∨ j=152) : i≠j := by
    rintro rfl
    rcases safe with rfl|rfl|h'
    · revert h;decide
    · revert h;decide
    · rcases h' with rfl|rfl|rfl|rfl|rfl|rfl <;> revert h <;> decide
  apply PivotCache.Move.Preserves.value (block_exec _ _)
  simp only [prologue,fetch,Gather.readers,Gather.readAt,registers,applyShift,
    List.cons_append,List.nil_append,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

theorem Pins.done (pre : Pins s D p n a) (run : Exec loop s k t) :
    Pins t D p n a :=
  ⟨(stable run _ (by decide)).trans pre.ptr,(stable run _ (by decide)).trans pre.num,
   (stable run _ (by decide)).trans pre.step,(stable run _ (by decide)).trans pre.offset,
   (stable run _ (by decide)).trans pre.marks,(stable run _ (by decide)).trans pre.atoms,
   (stable run _ (by decide)).trans pre.ranks,(stable run _ (by decide)).trans pre.geometry,
   (stable run _ (by decide)).trans pre.total,(stable run _ (by decide)).trans pre.pos,
   (stable run _ (by decide)).trans pre.out⟩

theorem ready (arch : Archive J s p ss) (info : book s D J.base p)
    (rom : Template s D.rom D.count R)
    (fit : p<2^b) (trial : s.reg 170=word b h)
    (base : J.beginAt h=J.base+D.stride*h)
    (low : D.rom+2*D.count≤J.beginAt h) (high : J.beginAt h+D.count<2^b) :
    ∃ t, Exec command s (48+11*D.count) t ∧ Pins t D p ss.length (J.beginAt h) ∧
      Written t (J.beginAt h) D.count (D.stride*h) R ∧
      Zone Trials.shield (J.beginAt h) (J.beginAt h+D.count) s t ∧
      t.reg 90=s.reg 90 ∧ t.reg 91=s.reg 91 := by
  obtain ⟨pin,args,mem⟩ := decoded arch info fit trial
  generalize hv : execute prologue s=v at *
  have code : Exec (block prologue) s 47 v := by rw [←hv];exact block_exec _ _
  rw [←base] at pin args
  have shifted : Template v D.rom D.count R := by
    intro i hi
    obtain ⟨x,y,l,r,e⟩ := rom i hi
    exact ⟨x,y,(congrFun mem _).trans l,(congrFun mem _).trans r,e⟩
  obtain ⟨t,run,wrote,fr⟩ := relocate args shifted low high
  have keep (i : Reg) (hi : 90 ≤ i.val) (hf : i=90 ∨ i=91 ∨ shield i) :
      t.reg i=s.reg i := by
    rw [stable run _ (by omega),←hv]
    exact hold i hf
  refine ⟨t,?_,pin.done run,wrote,
    ⟨fun _ hz => (fr _ hz).trans (congrFun mem _),
      fun _ hi hf => keep _ (by omega) (.inr (.inr hf))⟩,
    keep _ (by decide) (.inl rfl),keep _ (by decide) (.inr (.inl rfl))⟩
  rw [show 48+11*D.count=47+(11*D.count+1) by omega]
  exact .seq code run

end WMI.Search.Build.Rebase
