import WMI.SearchClinicMaterial

/-! # A pair of raw cut-to-position maps, without per-node zero scans -/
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

open WMI.Search.LeafCursor
variable {G : Grid b} {ds : List ℕ} {pts : List Native.Point}

structure Surveys (A : Priority.Stage c F₀ F₁) (π : (E ⊕ Fin r) ≃ Fin (cols r n))
    (Z : TwinDual.Layout r n) (ρ : Equiv.Perm (Fin r)) (s : State b)
    (a maskBase fwd count : ℕ) (keys : ℕ → ℕ) : Prop where
  material : Material A π Z ρ s a maskBase fwd
  left : Seek.Endpoints (Band.left A π Z) s (off a r n 99) count keys
  right : Seek.Endpoints (Band.right A ρ) s (off a r n 101) count keys

theorem Surveys.keep (Y : Surveys A π Z ρ s a maskBase fwd count keys)
    (fit : off a r n 103<2^b) (length : count≤2*cols r n)
    (tags : ∀ z, A.p.tag z<cols r n)
    (fr : ∀ z : Word b, z.val<off a r n 103 → t.mem z=s.mem z) :
    Surveys A π Z ρ t a maskBase fwd count keys := by
  have lo : off a r n 99≤off a r n 103 := by unfold off;omega
  exact ⟨Y.material.keep (by omega) tags (fun z hz => fr _ (by omega)),
    Y.left.keep fit.le (by unfold off;omega) fr,Y.right.keep fit.le (by unfold off;omega) fr⟩

structure Request (A : Priority.Stage c F₀ F₁) (π : (E ⊕ Fin r) ≃ Fin (cols r n))
    (Z : TwinDual.Layout r n) (ρ : Equiv.Perm (Fin r))
    (Bk : Twin.Book K r n) (σ : F₀ ≃ Fin (n+r)) (τ : F₁ ≃ Fin (n+r))
    (s : State b) (a maskBase fwd count : ℕ) (G : Grid b) : Prop where
  room : Space b (beginSlots a r n) r n maskBase (Z.data false).map (Z.data true).map
      (SlotsInit.index true r n) fwd (SlotsInit.inv false r n)
  aligned : Twin.Aligned π σ τ Bk A
  lab₀ : WMI.PivotCache.Labels.Image s (SlotsInit.index false r n)
    (SlotsInit.inv false r n) (Bk.layout false).labels
  lab₁ : WMI.PivotCache.Labels.Image s (SlotsInit.index true r n)
    (SlotsInit.inv true r n) (Bk.layout true).labels
  perm : Position.Forward s fwd ρ
  mask : Marks A σ s maskBase
  priceL : Serials A s false (off a r n 26)
  priceR : Serials A s true (off a r n 27)
  mapL : Position.Image s (Z.data false).map (Z.data false).perm
  mapR : Position.Image s (Z.data true).map (Z.data true).perm
  input : Seek.Input s a count G.cut
  length : count≤2*cols r n
  fit : head a r n<2^b
  active : ActiveOrder A
    (fun e => ((Z.data false).perm.symm (π (.inl e))).val) (fun j => (ρ.symm j).val)
  top : G.ranks=off a r n 62
  mode : ∃ ds pts, ModeImage G s (beginSlots a r n) A ds pts
  small : planes r≤b

abbrev plan (s : State b) (Z : TwinDual.Layout r n) (a count active fwd : ℕ) :=
  Layout s a r n count active (Z.data false).map (Z.data true).map
    (SlotsInit.index true r n) fwd (SlotsInit.inv false r n)

def survey := Cmd.seq Machine.scan Seek.pair

set_option maxHeartbeats 1100000 in
theorem project (Y : Request A π Z ρ Bk σ τ s a maskBase fwd count G)
    (reg : plan s Z a count maskBase fwd) :
    ∃ t k, Exec survey s k t ∧
      k≤Machine.ticks r n+(30+52*count+20*(cols r n+r)) ∧
      Parser.Frame s t (beginSlots a r n) (9*cols r n) ∧
      (∀ i, carried i → t.reg i=s.reg i) ∧
      Surveys A π Z ρ t a maskBase fwd count G.cut := by
  obtain ⟨v,go,raw⟩ := scan_exec reg.ports Y.room Y.mapL Y.mapR Y.perm
  have mat := material raw Y.room Y.aligned Y.lab₀ Y.lab₁ Y.perm Y.mask Y.priceL Y.priceR
  have pass := fun z hz => raw.frame.mem z (.inl hz)
  have rank : r≤cols r n := by unfold WMI.PivotCache.Seed.cols;omega
  have length := Y.length
  have hi := Y.fit
  have mid : endAt (beginSlots a r n) r n≤off a r n 99 := by
    unfold endAt bank beginSlots off;omega
  have fit : off a r n 103<2^b := by unfold head at hi;unfold off;omega
  have low : beginSlots a r n≤off a r n 99 := by unfold beginSlots off;omega
  have next : off a r n 99+count≤off a r n 101 ∧ off a r n 101+count≤off a r n 103 := by
    unfold off;omega
  obtain ⟨ds,pts,mode⟩ := Y.mode
  have mode' := Seek.transfer mode (by omega) low pass
  have rg := reg.keep (t:=v) (fun i hi => raw.frame.pins i hi.2)
  have l := Seek.ready (X:=Band.left A π Z) mode' mat.left
    (by unfold endAt bank at mid;omega) (by unfold endAt bank at mid;unfold bank;omega)
  have right := Seek.ready (X:=Band.right A ρ) mode' mat.right
    (by unfold endAt bank at mid;unfold bank;omega) (Y.room.basis.trans low)
  rw [Y.top] at l right
  have in' := Y.input.keep (by omega) (by unfold beginSlots off;omega) pass
  obtain ⟨t,j,run,price,fr,pins,left,right⟩ := Seek.both rg.ports rg.seek l right
    (active_left (left_index A π Z) Y.active) (active_right (right_index A ρ) Y.active)
    in' (by unfold off;omega) le_rfl next.1 (by omega)
    (lt_of_le_of_lt Y.room.big.le (Nat.lt_two_pow_self))
  refine ⟨_,_,.seq go run,by omega,?_,fun i hs => (pins _ hs.1).trans (raw.frame.pins _ hs.2),
    mat.keep (by omega) (fun z => (Y.aligned.tags z).trans_lt (π z).isLt)
      (fun z hz => fr _ (.inl hz)),left,right⟩
  intro z hz
  have last : beginSlots a r n+9*cols r n=off a r n 103 := by unfold beginSlots off;omega
  rw [fr _ (by omega),raw.frame.mem _ (by omega)]

end WMI.Search.Build.Band.Clinic
