import WMI.PivotRegisterDark
import WMI.CostReceipts

/-!
# Charging trials at their true cursor

Each successful epoch contributes its own effective live entry, not
an arbitrarily chosen semantic cursor. The inventory accounts for the
terminal failure separately; no dense refresh is charged per epoch.
-/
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

noncomputable def roots (r n : ℕ) (τ : List Cost.Entry) :=
  (τ.map fun e => Real.sqrt (e.accepted r (n+r) : ℝ)).sum

theorem roots_range (r n : ℕ) (τ : List Cost.Entry) (alt : Cost.Entry) :
    (∑ i ∈ range τ.length, Real.sqrt ((τ.getD i alt).accepted r (n+r):ℝ)) = roots r n τ := by
  induction τ with
  | nil => simp [roots]
  | cons e τ ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [List.getD_cons_zero,List.getD_cons_succ,ih]
    simp [roots,add_comm]

theorem roots_le {d : ℕ} (τ : List Cost.Entry) (alt : Cost.Entry) (hr : 0<r)
    (k : ℕ) (len : τ.length≤k+1) (rank : k≤r)
    (l : Stage.mass false τ ≤ r) (h : Stage.mass true τ ≤ n+r) :
    roots r n τ ≤ (d+1:ℝ)*(k+1:ℝ)+6*r*(1/(d+1:ℝ)) := by
  let V : Cost.Replay r (n+r) k :=
    ⟨τ.length,(fun i => τ.getD i alt),len,by rw [Stage.mass_range];exact l,
      by rw [Stage.mass_range];exact h⟩
  rw [← roots_range r n τ alt]
  exact (V.epochs hr).mass_le hr (by omega) rank d

theorem Services.burst (D : Services G C hb y j K R) (L : Live G orig Z hb y j u B s)
    (seq : Stage.Burst u xs z) :
    ∃ T v ticks clock τ,
      Twin.Loop.Prefix (lap C P y j) s ticks v ∧
      Live G orig Z hb y j z T v ∧
      Chunks P finSumFinEquiv finSumFinEquiv Z H 8 B T
        (xs.flatMap Stage.Receipt.left) (xs.flatMap Stage.Receipt.right) clock xs.length ∧
      (ticks:ℝ) ≤ clock+(xs.length:ℝ)*overhead P.reserve 8 y j r n + K*roots r n τ ∧
      List.Forall₂ Stage.Effective xs τ ∧
      (∀ x, Stage.mass x τ + z.potential (v.reg 141).val x ≤ u.potential (s.reg 141).val x) ∧
      ∀ x : Word b, x.val<keybase r n → v.mem x=s.mem x := by
  induction seq generalizing s B with
  | nil => exact ⟨_,s,0,0,[],.nil _,L,.nil B,by simp [roots],.nil,
      fun _ => by simp [Stage.mass],fun _ _ => rfl⟩
  | @cons a b c cap es tail hit rest ih =>
    obtain ⟨T,t,p,nm,go,fee,rec,S,spend,low⟩ := D.win L hit
    obtain ⟨U,v,ticks,k,τ,run,V,probes,paid,trace,debt,bottom⟩ := ih S
    let e := a.liveEntry (s.reg 141).val
    refine ⟨U,v,_,nm+k,e::τ,.step (L.pos (by have := hit.same_delta;omega)) go run,V,
      .cons ⟨_,_,_,rec⟩ probes,?_,.cons ⟨_,L.ready.live.cursor,hit.1,rfl⟩ trace,?_,
      fun x h => (bottom x h).trans (low x h)⟩
    · unfold weight power at fee
      rw [L.ready.phase.labels,Solver.length] at fee
      simp only [e,roots,List.map_cons,List.sum_cons,List.length_cons] at paid ⊢
      push_cast at fee ⊢
      linarith only [fee,paid]
    · intro x
      rw [Stage.mass_cons]
      have w := spend x
      have l := debt x
      dsimp only [e];omega

end WMI.PivotCache.Rebase.Register
