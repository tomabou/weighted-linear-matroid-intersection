import WMI.SearchClinicAssign

/-! # Identity terms and both price broadcasts -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Search.Cut WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {b r n H k l x j : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache WMI.PivotCache.Seed
variable {side : Bool} {C : Slots b} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
variable {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
open WMI.GX.Net.Priority.Stage
variable {pos : Node → ℕ} {w : ℕ} {v₀ v₁ : Node}
variable {a p q h d e u g : ℕ} {s t : State b} {X : Axis A side w}
variable {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)} {Bk : Twin.Book K r n}
variable {hb : 2^H≤b}
open WMI.Search.Gather

open Machine WMI.Packed.Walk
variable {count top addr maskBase mapL mapR basic fwd inv : ℕ}
variable {keys : ℕ → ℕ}


def iotaPins : List Op := [.mov 198 234,.mov 199 213]
def iota := Cmd.seq (block iotaPins) IndexCopy.iota

theorem identity (arg : Layout s a r n count maskBase mapL mapR basic fwd inv)
    (fit : off a r n 103+cols r n < 2^b) :
    ∃ t, Exec iota s (2+(3+6*cols r n)) t ∧
      IndexCopy.Index t (off a r n 103) (cols r n) id ∧
      Wrote (off a r n 103) (off a r n 103+cols r n) s t := by
  obtain ⟨t,go,idx,out⟩ := IndexCopy.iota_exec (s:=execute iotaPins s)
    arg.uniform arg.ports.size (by omega) fit.le
  have run : Exec iota s (2+(3+6*cols r n)) t := .seq (block_exec _ _) go
  refine ⟨_,run,idx,?_,out⟩
  intro i hi
  unfold Machine.keep at hi
  apply PivotCache.Move.Preserves.value run
  have ne (j : Reg) (h : 198≤j.val ∧ j.val≤201) : i≠j := by rintro rfl;omega
  simp only [iota,iotaPins,IndexCopy.iota,IndexCopy.iotaStart,IndexCopy.iotaStep,block,
    PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

def sourcePins (side : Bool) : List Op :=
  [.mov 93 (if side then 219 else 178),.mov 95 (if side then 238 else 237),
   .mov 96 (if side then 236 else 235),.mov 98 135,.lit 99 1,
   .mov 103 (if side then 213 else 211)]

/-- Basis tags immediately precede the left inverse, by exactly the
size of the full tag domain, not the number of live columns. -/
def sourceStart (side : Bool) :=
  sourcePins side ++ (if side then [] else [.alu .sub 93 93 213])

def flood (side : Bool) := Cmd.seq (block (sourceStart side)) Stripe.SourceRows.code

theorem pins
    (arg : Layout s a r n count maskBase mapL mapR basic fwd (SlotsInit.inv false r n))
    (inv : s.reg 178=word b (SlotsInit.inv false r n)) (bound : SlotsInit.inv false r n<2^b) :
    Stripe.SourceRows.Pins (execute (sourceStart side) s)
      (if side then bank (beginSlots a r n) r n 3+r else SlotsInit.index false r n)
      (if side then off a r n 27 else off a r n 26)
      (if side then rightStart a r n else off a r n 110)
      (planes r) (if side then cols r n else r) := by
  cases side
  · refine ⟨?_,arg.namesL,arg.rowsL,arg.width,rfl,arg.ports.rank⟩
    change Bin.eval .sub (s.reg 178) (s.reg 213)=word b (SlotsInit.index false r n)
    rw [inv,arg.ports.size]
    unfold SlotsInit.inv at *
    rw [wSub bound (by omega),Nat.add_sub_cancel]
  · exact ⟨arg.ports.rsources,arg.namesR,arg.rowsR,arg.width,rfl,arg.ports.size⟩

omit [DecidableEq E] [DecidableEq K] in
theorem flooded {f : Fin w → (E ⊕ Fin r)} {rows : Node → ℕ}
    (image : SourceImage A side s a q d f) (links : Decodes A side f rows)
    (arg : Stripe.SourceRows.Pins (execute (sourceStart side) s) a q d (planes r) w)
    (small : planes r≤b) (big : 1<b) (fit : d+w*planes r<2^b) :
    ∃ t, Exec (flood side) s ((sourceStart side).length+(w*(10*planes r+11)+1)) t ∧
      Wrote d (d+w*planes r) s t ∧ Stripe.Pool A side t d rows := by
  let y := execute (sourceStart side) s
  have mem : y.mem=s.mem := by cases side <;> rfl
  have image' : SourceImage A side y a q d f :=
    ⟨fun i => (congrFun mem _).trans (image.tags i),
     fun z => (congrFun mem _).trans (image.names z),image.low,image.mid⟩
  obtain ⟨t,go,fr,pool⟩ := image'.run links arg small big fit
  refine ⟨_,.seq (block_exec _ _) go,⟨?_,fun z hz => (fr.mem _ hz).trans (congrFun mem _)⟩,pool⟩
  intro i hi
  rw [fr.pins _ hi]
  apply PivotCache.Move.Preserves.value (block_exec _ _)
  have ne (j : Reg) (h : 93≤j.val ∧ j.val≤103) : i≠j := by
    unfold Machine.keep at hi;rintro rfl;omega
  cases side <;> simp only [sourceStart,sourcePins,ite_false,ite_true,Bool.false_eq_true,
    List.cons_append,List.nil_append,block,PivotCache.Move.Preserves]
  all_goals repeat' first | constructor | exact ne _ (by decide)

end WMI.Search.Build.Band.Clinic
