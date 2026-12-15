import WMI.GXBulkCost

/-!
# Instantiating the fixed packet program on a recorded restart

The matrices and labels are the *actual* two physical permutations of
the stage. Both scalar slack arithmetic and clipped labels are safe
at the width of the signed digit proof. This is a postcondition from a
prepared workspace; it does not charge for constructing that workspace.
-/
namespace WMI.GX.Net.Priority.Stage
open WMI.RAM WMI.GX.Bits WMI.GX.Dist WMI.Search WMI.GX.Net.Lane.Stream Physical
open Physical.Book.Dispatch

variable {E K : Type} [Field K] {r b cap : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u z : Stage c E E} {es : List Event}

def book (u : Stage c E E) (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b) :
    Book E K r b :=
  ⟨u.q.labels,u.q.hl,nd,u.q.v₀,u.q.v₁,space⟩

variable [DecidableEq E] [DecidableEq K]

def bankCost (b : ℕ) (entry : Receipt c E E) :=
  frontCost (Rate.withMate r b) b entry + maskedOne b entry

theorem added (b : ℕ) (tape : List (Receipt c E E)) :
    (tape.map (bankCost b)).sum =
      frontSum (Rate.withMate r b) b tape + maskedMeter b tape := by
  unfold bankCost frontSum maskedMeter
  exact List.sum_map_add

variable [Fintype E]

theorem Restart.executePacked (miss : u.Restart z cap es) (hr : 0 < r)
    (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b) (s : State b) :
    let g := book u nd space
    let X := u.p.editedLeft u.state es u.x
    let Y := u.p.editedRight u.state es u.y
    (∀ e m, 5*r+1+(Mate.distance c X Y e m).toNat < 2^b) →
    Prepared g u.state X Y s →
    ∃ k t, Exec packed s k t ∧ k ≤ 40*bankCost b (u,cap,es) ∧ Result g u.state X Y s t := by
  intro g X Y room setup
  have net : Book.Desc.Network g u.state X Y u.delta :=
    ⟨u.q.priced hr (u.exact.mp miss.1),u.q.grid.left,u.q.grid.right,u.q.grid.mat₀,
      u.q.grid.mat₁,room⟩
  have no : es.any (fun e => cost e == .win) = false := by simpa using miss.2.1
  have eq : bankCost b (u,cap,es) = reservation g u.state X Y := by
    simp only [bankCost,frontCost,maskedOne,no,Bool.false_eq_true,ite_false]
    rfl
  rw [eq]
  exact clocked net setup

end WMI.GX.Net.Priority.Stage

namespace WMI.GX.Solver
open WMI.Contract WMI.Cost.Trace WMI.GX.Net WMI.GX.Net.Priority WMI.RAM WMI.Search
open WMI.GX.Net.Physical.Book.Dispatch

variable {F : Type} [Field F] [DecidableEq F] {r n d i b cap k : ℕ}
    {a : Problem F r n} {m : Match a d (i+1)}

theorem fuel_fits (P : Program) (Q : ℕ) (hk : d+7 ≤ k) (hr : r ≤ n) :
    29*r+5 < 2^wordBits (Cold.factor P Q d k) n := by
  have h : 8*(n+2) ≤ (n+2)^k := by
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 3)).trans
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have fit : Signed.Fits (wordBits (Cold.factor P Q d k) n) ((29*r+5:ℕ):ℤ) :=
    Signed.fits_scratch (by rw [Int.natAbs_natCast];omega)
  rw [Signed.Fits,Int.natAbs_natCast] at fit
  omega

theorem SafeTape.packed {u z : Phase m} {es : List Event}
    {tape : List (Phase m × ℕ × List Event)} (safe : SafeTape b m tape)
    (hr : 0 < r) (mem : (u,cap,es) ∈ tape) (miss : u.Restart z cap es)
    (nd : u.q.labels.Nodup) (space : Physical.Space u.q.labels.length r b) (s : State b) :
    let g := Stage.book u nd space
    let X := u.p.editedLeft u.state es u.x
    let Y := u.p.editedRight u.state es u.y
    Prepared g u.state X Y s →
    ∃ k t, Exec Physical.Book.Dispatch.packed s k t ∧ k ≤ 40*Stage.bankCost b (u,cap,es) ∧
      Result g u.state X Y s t :=
  by
    intro g X Y setup
    exact miss.executePacked hr nd space s (fun e bit => safe (u,cap,es) mem e bit) setup

end WMI.GX.Solver
