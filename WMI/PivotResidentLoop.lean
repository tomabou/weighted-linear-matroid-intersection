import WMI.PivotResidentWin

/-! One instruction-level cycle with both transposed slabs persistent.
The occupation of each slab equals the same residual count carried by
the amortization, including across the last probe before a forced flush. -/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.PivotCache.Twin.OuterPins WMI.Search.Cut Finset
variable [DecidableEq F] {orig : State b} {C : Calls} {K R : ℝ} {G : Directory P m b H}
  {perm : Shift r n} {xs : List (Solver.Phase m × ℕ × List Event)} {τ : List Cost.Entry}


namespace Resident
set_option maxHeartbeats 1600000

variable {seed : State b}

def Circuit (G : Directory P m b H) (orig seed : State b) (hb : 2^H≤b)
    (y j : ℕ) (u : Solver.Phase m) (k : ℕ) (s : State b) : Prop :=
  ∃ B perm, Live G orig (VBank.Z P r n H perm) hb y j u B s ∧
    VBank.Live P B s H hb perm ∧ (∀ x, liveCount B x=k) ∧
    ∀ x : Word b, x.val<keybase r n → s.mem x=seed.mem x

def Final (P : Engines e η g h) (orig seed : State b) (hb : 2^H≤b)
    (u : Solver.Phase m) (s : State b) : Prop :=
  ∃ B perm, Exit P orig (VBank.Z P r n H perm) hb u B s ∧
    ∀ x : Word b, x.val<keybase r n → s.mem x=seed.mem x

noncomputable def admin (P : Engines e η g h) (r n y j : ℕ) :=
  (overhead P.reserve 8 y j r n:ℝ)+2

theorem tariff_eq (L : Live G orig Z hb y j u B s) (K : ℝ) :
    ScaleLoop.tariff (n+r) (admin P r n y j) K u s=weight P y j K u (s.reg 141).val+2 := by
  unfold ScaleLoop.tariff admin weight power
  rw [L.ready.phase.labels,Solver.length]
  ring

theorem Clients.terminal (D : Clients G C hb y j K R)
    (V : Circuit G orig seed hb y j z k t) :
    ∃ v l, Exec (TwinDual.boundary P 8) t l v ∧ Final P orig seed hb z v ∧
      ((l+2:ℕ):ℝ) ≤ fixedFee P r n H y j R := by
  obtain ⟨T,perm,S,_,_,low⟩ := V
  have span : (TwinDual.boundary P 8).span < 2^b := by
    have tx := D.text
    simp only [program,ScaleLoop.program,Cmd.span] at tx
    omega
  obtain ⟨v,l,apply,_,fee,I,clear,fr,_⟩ :=
    boundary_exec S.ready.packed D.width S.ready.slack S.keys span
  have pre : Seed.limit r n≤start g h n false :=
    (Nat.le_add_right _ _).trans (I.room.old.low false)
  have gap := S.gap
  have hi := S.ready.position.fit
  have fit := S.ready.position.array
  have pins := S.pins.move (v:=v) (fun x lo h => fr x (.inr (by omega))) (by omega)
  have eq (x : Word b) (h : x.val<Seed.limit r n) := fr x (.inl (h.trans_le pre))
  obtain ⟨f,keys⟩ := S.ready.initial
  have ww := S.ready.position.low I
  have K₀ := keep_initial S.ready.phase keys ww eq
  have h₀ := tape_low r n
  have VV := data_keep (t:=v) S.data ww (fun x h => eq x (by omega))
  have out : Exit P orig (VBank.Z P r n H perm) hb z T.clear v :=
    ⟨I,S.ready.aligned.clear,clear,pins,S.ready.phase,⟨VV,
      Marks.of_initial D.input S.ready.aligned.clear S.ready.phase K₀⟩,S.gap,S.keys⟩
  refine ⟨v,l,apply,⟨T.clear,perm,out,fun x h => (eq x (by omega)).trans (low x h)⟩,?_⟩
  have hp:=D.reload
  unfold fixedFee
  push_cast at fee ⊢
  linarith
theorem Clients.local_service (D : Clients G C hb y j K R) (orig seed : State b) :
    ScaleLoop.Service (n+r) (pass C P y j) (TwinDual.boundary P 8)
      (Circuit G orig seed hb y j) (Final P orig seed hb)
      (admin P r n y j) K (unitFee P r n H) (fullFee P r n H) (fixedFee P r n H y j R) := by
  refine ⟨D.input.1,Nat.le_add_left _ _,D.nonneg,
    add_nonneg (dues_nn _ _ _ _ _) (dues_nn _ _ _ _ _),?_,?_,?_,?_⟩
  · rintro u i s ⟨B,perm,L,_,_,_⟩
    exact ⟨L.ready.live.count,L.ready.live.cursor, by rw [L.ready.phase.labels,Solver.length],
      L.ready.phase.clock.2.1⟩
  · rintro u k s z cap es ⟨B,perm,L,I,count,old⟩ hit m'
    obtain ⟨T,v,a,run,W,J,ct,dec,kept,bill⟩ := D.advanced L I count hit
    refine ⟨v,a,run,⟨T,perm,W,J,ct,fun x h => (kept x h).trans (old x h)⟩,dec,?_⟩
    rw [tariff_eq L]
    exact bill
  · rintro u k s z cap es ⟨B,perm,L,I,count,old⟩ step pos
    obtain ⟨T,out,v,a,run,fee,empty,W,kept⟩ := D.depleted L I step pos
    refine ⟨v,a,run,⟨T,out,W,VBank.initial W.ready.packed empty,empty,
      fun x h => (kept x h).trans (old x h)⟩,?_⟩
    rw [tariff_eq L]
    linarith only [fee]
  · intro u k s L _
    exact D.terminal L

end Resident
end WMI.PivotCache.Rebase.Register
