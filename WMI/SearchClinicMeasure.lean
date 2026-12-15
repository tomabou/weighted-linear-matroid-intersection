import WMI.SearchClinicRoster

/-! # Two stop-pointer loads give the exact cropped block, holes included -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Packed.Walk WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.PivotCache WMI.GX.Net.Lane
open WMI.Search.Gather
variable {b a p n l k q i j r d w g h o N H out start line target addr amount : ℕ}
variable {s t u v : State b} {side : Bool} {M : Meta} {B : Panel b}
variable {K : Type} [Field K] {enc : K ≃ Fin q} {C : Slots b} {T : Numeric.Warp}
variable {xs : ℕ → Stripe.Item} {charge : ℕ → ℕ → ℕ}

open WMI.PivotCache.Seed
variable {tags selectors prices active bankSrc width : ℕ}

variable {γ γ' io : ℕ} {η time : ℝ} {P : Twin.Engines enc η γ γ'}
variable {Bk : Twin.Book K r n} {perm : Bool → Equiv.Perm (Fin (cols r n))}
variable {hb : 2^H≤b}

open WMI.Search.Build.Rebase.DynamicLayout WMI.PivotCache.TwinDual
variable {E : Type} {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁}
variable {A : WMI.GX.Net.Priority.Stage c E E}
variable [DecidableEq E] [DecidableEq K]
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : E ≃ Fin (n+r)}
variable {ρ : Equiv.Perm (Fin r)} {X : BandTwin.Shape A n}
variable {G : Grid b} {lo hi : ℕ} {δ : ℝ} {keys : ℕ → ℕ}
noncomputable section

variable {idx : ℕ}
open WMI.Search.Build.Band.Machine


def Tied (X : BandTwin.Shape A n) (π : (E ⊕ Fin r) ≃ Fin (cols r n))
    (Z : TwinDual.Layout r n) (ρ : Equiv.Perm (Fin r)) :=
  X.pos false=(Band.left A π Z).pos ∧ X.pos true=(Band.right A ρ).pos

def stops (a r n : ℕ) (side : Bool) := if side then off a r n 101 else off a r n 99

theorem first_small (X : BandTwin.Shape A n) (side : Bool) (k : ℕ) :
    BandTwin.first X side k ≤ cols r n := by
  apply Nat.le_trans (Band.first_le (side:=side) (w:=BandTwin.width r n side))
  unfold BandTwin.width
  split <;> unfold WMI.PivotCache.Seed.cols <;> omega

theorem measure_exec (R : Roster P Bk perm s a H g)
    (V : View A π (VBank.Z P r n H perm) ρ Bk s a (P.cell n+5)
      (ReverseMirror.Place.map P n) (Cuts.total r) keys)
    (T : Tied X π (VBank.Z P r n H perm) ρ)
    (idx : s.reg 35=word b i) (low : s.reg 40=word b j) (ord : j≤ i)
    (limit : i<Cuts.total r) (mono : Monotone keys) (fit : cols r n<2^b) (side : Bool) :
    let t := execute (measure side) s
    t.reg 50=word b (BandTwin.first X side (keys i)) ∧
      t.reg 51=word b (BandTwin.first X side (keys j)-BandTwin.first X side (keys i)) := by
  have endpoint (l : ℕ) (hl : l<Cuts.total r) :
      s.mem (word b (stops a r n side+l))=word b (BandTwin.first X side (keys l)) := by
    unfold BandTwin.first
    cases side
    · rw [T.1]
      exact V.survey.left l hl
    · rw [T.2]
      exact V.survey.right l hl
  have reg : s.reg (if side then 233 else 232)=word b (stops a r n side) := by
    cases side
    · exact R.mapped.seek.l
    · exact R.mapped.seek.r
  let t := execute (measure side) s
  have base : t.reg 50=s.mem (Bin.eval .add (s.reg (if side then 233 else 232)) (s.reg 35)) := by
    cases side <;> rfl
  have val : t.reg 51=Bin.eval .sub
      (s.mem (Bin.eval .add (s.reg (if side then 233 else 232)) (s.reg 40))) (t.reg 50) := by
    cases side <;> rfl
  rw [reg,idx,wAdd,endpoint i limit] at base
  refine ⟨base,?_⟩
  rw [val,reg,low,wAdd,endpoint j (by omega),base,
    wSub ((first_small X side _).trans_lt fit) (BandTwin.first_anti X side (mono ord))]

theorem window_inputs (R : Roster P Bk perm s a H g)
    (V : View A π (VBank.Z P r n H perm) ρ Bk s a (P.cell n+5)
      (ReverseMirror.Place.map P n) (Cuts.total r) keys)
    (fit : off a r n 99<2^b) (X : BandTwin.Shape A n) (side : Bool) (lo hi : ℕ) :
    let x := BandTwin.first X side hi
    let y := BandTwin.first X side lo-x
    ∃ tags selectors prices active, Ports s side tags selectors prices active (srcBase a r n side) ∧
      Stripe.Tape s (tags+x) (selectors+x) prices active (off a r n 99) (planes r) y
        (offsetItems A π (VBank.Z P r n H perm) ρ side x) := by
  intro x y
  have L := R.mapped
  have E := L.ports
  have bounds : BandTwin.first X side lo ≤ BandTwin.width r n side := Band.first_le
  cases side
  · exact ⟨_,_,_,_,⟨E.ltags,E.sel,L.namesL,E.bitbuf,L.rowsL⟩,
      Band.window V.survey.material.left fit le_rfl (fun _ _ => rfl) bounds⟩
  · have mask : Bin.eval .add (s.reg 214) (s.reg 212)=word b (P.cell n+5+(n+r)) := by
      rw [E.mask,E.free,wAdd]
    exact ⟨_,_,_,_,⟨E.rtags,E.perm,L.namesR,mask,L.rowsR⟩,
      Band.window V.survey.material.right fit le_rfl (fun _ _ => rfl) bounds⟩

end
end WMI.Search.Build.Band.Clinic
