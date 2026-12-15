import WMI.SearchClinicView
import WMI.SearchCutoffPad

/-! # Fixed native projection, survey, iota and source-broadcast program -/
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

variable {G : Grid b}

def phase := Cmd.seq (block relocate) (.seq survey fill)
def phaseCost (r n count : ℕ) := 33+Machine.ticks r n +
  (30+52*count+20*(cols r n+r))+fillCost r n

def stable (i : Reg) :=
  carried i ∧ (i.val<211 ∨ i=220 ∨ i=222 ∨ i=223 ∨ 239 ≤ i.val)

theorem keep_caps (i : Reg) (hi : i=90 ∨ i=91 ∨ Trials.shield i) : stable i := by
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold stable carried Machine.keep <;> decide

set_option maxHeartbeats 1600000 in
theorem phase_exec (Y : Request A π Z ρ Bk σ τ s a maskBase fwd count G)
    (reg : Entry s a r n count maskBase (Z.data false).map (Z.data true).map
      (SlotsInit.index true r n) fwd (SlotsInit.inv false r n)) :
    ∃ t k, Exec phase s k t ∧ k≤phaseCost r n count ∧
      (∀ z : Word b, z.val<beginSlots a r n ∨ head a r n≤z.val → t.mem z=s.mem z) ∧
      (∀ i, stable i → t.reg i=s.reg i) ∧ plan t Z a count maskBase fwd ∧
      View A π Z ρ Bk t a maskBase fwd count G.cut := by
  let v := execute relocate s
  have L := assign reg
  have moved : Request A π Z ρ Bk σ τ v a maskBase fwd count G := by
    obtain ⟨r₀,r₁,r₂,r₃,r₄,r₅,r₆,r₇,r₈,r₉,r₁₀,r₁₁,r₁₂,r₁₃,r₁₄,⟨ds,pts,mode⟩,sm⟩ := Y
    exact ⟨r₀,r₁,⟨r₂.bound,r₂.fwd,r₂.inv⟩,⟨r₃.bound,r₃.fwd,r₃.inv⟩,
      r₄,⟨r₅.left,r₅.right⟩,r₆,r₇,⟨r₈.fit,r₈.inverse⟩,⟨r₉.fit,r₉.inverse⟩,
      ⟨r₁₀.atRank,r₁₀.small,r₁₀.inc⟩,r₁₁,r₁₂,r₁₃,r₁₄,
      ⟨ds,pts,⟨mode.written,mode.coverage,mode.tags,mode.small,mode.ranks,mode.modes⟩⟩,sm⟩
  obtain ⟨u,j,go,price,fr,ps,sur⟩ := project moved L
  have keep := L.keep ps
  have inv : u.reg 178=word b (SlotsInit.inv false r n) :=
    (ps _ (by unfold carried Machine.keep;decide)).trans reg.inverse
  have below := Y.room.inverse
  have room := Y.room.fit
  unfold endAt bank at room
  obtain ⟨t,run,fr',view⟩ := fill_run keep inv Y.aligned sur (by omega)
    Y.fit Y.length Y.small Y.room.big
  have up : beginSlots a r n+9*cols r n=off a r n 103 := by unfold beginSlots off;omega
  have high : off a r n 103≤head a r n := by unfold off head;omega
  refine ⟨_,_,.seq (block_exec _ _) (.seq go run),?_,?_,?_,
    keep.keep (fun i hi => fr'.pins i hi.2),view⟩
  · rw [phaseCost,show relocate.length=33 by rfl];omega
  · intro z hz
    exact (fr'.mem _ (by omega)).trans (fr _ (by omega))
  · intro i hi
    exact (fr'.pins i hi.1.2).trans ((ps i hi.1).trans (relocate_keep i hi.2))

theorem phase_bound (hr : 0<r) :
    phaseCost r n (Cuts.total r) ≤ 1024*cols r n*(planes r+1) := by
  have := Cuts.small hr
  have size : cols r n = r+(n+r) := rfl
  unfold phaseCost ticks fillCost
  nlinarith only [this,size,hr,Nat.zero_le n,Nat.zero_le (planes r),
    Nat.zero_le (n*planes r),Nat.zero_le (r*planes r),congrArg (·*planes r) size]

end WMI.Search.Build.Band.Clinic
