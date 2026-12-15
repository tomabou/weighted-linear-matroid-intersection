import WMI.GXCompactLap

/-! # Compact miss branch and bounded reordering lease -/
namespace WMI.PivotCache.Rebase.Register.Generic
open WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V E r → Bool} {M : ℕ} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.Search.Cut
variable {ℓ N : ℕ} {reorder : Cmd} {Γ K A : ℝ} {hb₀ : 2^0≤b}
set_option maxHeartbeats 2600000


noncomputable def reload (P : Engines e η g h) (r n b y j : ℕ) (A : ℝ) :=
  boundaryFee P r n 0 8 +
    ((fixed q (e 0).val P.reserve * (logUnit r+b) * (n*r) +
       Register.cost P.reserve y j .miss + ResetMask.length r (n+r) + 3 : ℕ) : ℝ) + A

/-- A public interface of the physical Step encoder. Only the repriced
machine image is available to it. It supplies the new permutation,
not the search paths or the result of any subsequent call. -/
def Arrange (P : Engines e η g h) (hb : 2^0≤b)
    (π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)) (σ : E ≃ Fin (n+r))
    (perm : Shift r n) (z : Stage c E E) (B : Twin.Book F r n)
    (reorder : Cmd) (A : ℝ) (Guard : Shift r n → Twin.Book F r n → State b → Prop) : Prop :=
  ∀ w, Repriced P (VBank.Z P r n 0 perm) 0 hb π σ z B w →
    ∃ ord T v k, Exec reorder w k v ∧ (k:ℝ)≤A ∧
      Present P (VBank.Z P r n 0 ord) T v 0 hb ∧ T.Empty ∧ Twin.Aligned π σ σ T z ∧
      Fence P n r w v ∧ Edit.Initial z v (keybase r n) (fun _ => false) ∧
      v.mem (word b (P.cell n+4))=w.mem (word b (P.cell n+4)) ∧ Guard ord T v

variable [DecidableEq E] [DecidableEq F] [Fintype E]
  {Guard : Shift r n → Twin.Book F r n → State b → Prop}

theorem onMiss (U : Page P 0 hb₀ π σ perm ℓ y j f u B s)
    (D : Delivery (n:=n) P probe s u)
    (S : TwinDual.Generic.Reserved D (PlaceFixed.layout P r n 0 perm) 0)
    (fits : P.Fits n b)
    (R : Range r N d b) (L : ℓ+1≤lengthBits r N d)
    (width : ptr (P.tier (q+25)) n < 2^b)
    (text : (VBank.period P probe).span<2^b)
    (weights : ∀ i, (c.w i).natAbs ≤ First.top r N d)
    (step : u.Restart z cap es) (paid : TraceCost D y j Γ K)
    (order : Arrange P hb₀ π σ perm z B.clear reorder A Guard)
    (hold : ∀ {ord T w v}, Guard ord T w →
      (∀ a : Word b, a.val<P.cell n+4 ∨ P.cell n+5+(n+r+r)≤a.val → v.mem a=w.mem a) → Guard ord T v) :
    ∃ ord T v a, Exec (lap P probe reorder y j) s a v ∧
      Page P 0 hb₀ π σ ord ℓ y j (fun _ => false) z T v ∧ Fence P n r s v ∧
      Guard ord T v ∧ liveCount T false=0 ∧ (v.reg 141).val=0 ∧
      ((a+2:ℕ):ℝ) ≤ ScaleLoop.tariff (n+r) Γ K u s + reload P r n b y j A := by
  have sp := U.live.axes.room.old
  have hr := sp.pos
  have M := U.stamp
  have lanes : 2^0≤n+2 := by omega
  obtain ⟨t,cpu,k,w,period,flag,go,charged,bill,X,_,W⟩ :=
    miss U.live fits U.slack U.aligned D S U.mark M.labels M.aligned U.keys U.wages
      (M.clean R L hr) step M.enclosed (M.paid hr) (R.headroom L)
      (M.safe hr sp.rank width step.1) (M.room R L hr weights) width lanes text
  have fit : P.cell n+5+(n+r+r)<2^b :=
    S.marks.trans_lt (D.bounds.1.trans_lt ((Nat.le_add_right _ _).trans_lt D.bounds.2))
  obtain ⟨ord,T,o,h,run,fee,Y,empty,aligned,keep,keys,defic,guard⟩ := order _ X
  have W' : Fence P n r s o := by
    refine Fence.trans (t:=w) ?_ keep
    intro x hx
    apply W
    unfold VBank.top PlaceFixed.slabBase at *
    omega
  have old : o.mem (word b (P.cell n+4))=word b u.state.deficit := by
    rw [defic,W _ (.inr (.inr (.inr (word_exact (by omega)))))]
    exact U.output.image
  have weights' : Wages z n o := by
    intro j
    have A := M.aligned.normal.1 j
    have L := M.length
    have hx : (First.layout r n).wt+u.p.tag (.inl j) < keybase r n := by
      unfold keybase First.layout;dsimp;omega
    have lim := tape_low r n
    have cap : Seed.limit r n ≤ P.cell n :=
      (Nat.le_add_right _ _).trans (U.live.axes.room.slots_low.trans S.below)
    rw [aligned.tags,←U.aligned.tags,W' _ (.inl (by rw [word_exact (by omega)];exact hx))]
    exact U.wages j
  have stamp := M.dark step
  have debit := invoice (q:=q) (a:=(e 0).val) (j:=P.reserve) step M.labels hr sp.rank
    (show 0<b from hb₀)
  obtain ⟨_,_,_,_,_,_,_,same,_,_,_,_,_,_,hl,_,_,_,time,_,_,mask⟩ := step
  have input : StateIn o r n z.state.deficit 0 z.q.top (P.cell n) .miss :=
    ⟨Y.rows,Y.cols,by rw [same];exact old,rfl,by rw [time,M.length]⟩
  obtain ⟨v,activate,V,initial,frame⟩ := setupPage (y:=y) (j:=j) Y empty aligned stamp weights' keys
    input (by rw [mask,hl]) lanes fit
  have nz : t.reg 170≠word b 0 := by
    rw [flag]
    exact wNonzero (by omega) (by decide)
  have lim : keybase r n≤P.cell n := (Nat.le_add_right _ _).trans
    ((tape_low r n).trans ((Nat.le_add_right _ _).trans (U.live.axes.room.slots_low.trans S.below)))
  have fr : Fence P n r s v := W'.trans (fun _ _ => frame _ (.inl (by omega)))
  refine ⟨ord,T,v,_,.seq period (.yes nz (.seq go (.seq run activate))),V,fr,
    hold guard frame,empty false,initial,?_⟩
  have h := Nat.cast_le (α:=ℝ) |>.mpr bill
  have hd := Nat.cast_le (α:=ℝ) |>.mpr debit
  have bound := paid.2
  unfold sessionFee at bound
  unfold reload
  push_cast at charged h hd bound ⊢
  have h₀ : 0≤(Register.cost P.reserve y j .win : ℝ) := Nat.cast_nonneg _
  have h₁ : 0≤((answer (u.liveEntry D.lo).tape).length : ℝ) := Nat.cast_nonneg _
  linarith only [charged,h,hd,bound,fee,h₀,h₁]

end WMI.PivotCache.Rebase.Register.Generic
