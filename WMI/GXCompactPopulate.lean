import WMI.GXCompactArrange

/-! # Step-directory interface over the compact physical sort -/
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


variable [DecidableEq E] [DecidableEq F] [Fintype E]
  {Guard : Shift r n → Twin.Book F r n → State b → Prop} {code : Cmd}

/-- The optional search directory is populated *after* the verified
physical Step permutation. Its source is a pair of flushed, transposed
banks, together with the actual signed and priority records. No new
permutation, no search trace, no successor Stage is supplied. -/
def Populate (P : Engines e η g h) (hb : 2^0≤b)
    (π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)) (σ : E ≃ Fin (n+r))
    (ℓ : ℕ) (z : Stage c E E) (code : Cmd) (A : ℝ)
    (Guard : Shift r n → Twin.Book F r n → State b → Prop) : Prop :=
  ∀ {ord T s}, Present P (VBank.Z P r n 0 ord) T s 0 hb → T.Empty →
    Twin.Aligned π σ σ T z → Stamp σ ℓ z →
    Edit.Initial z s (keybase r n) (fun _=>false) →
    z.q.mask=z.p.freshMask z.q.labels →
    (z.q.top=1 ∨ z.q.top=2*Seed.cols r n) →
    Ordered z ord T s →
    ∃ v k, Exec code s k v ∧ (k:ℝ)≤A ∧
      (∀ x : Word b, x.val<VBank.top P n ∨
        (PlaceFixed.slabBase P n 5≤x.val ∧ x.val≤P.cell n+4) → v.mem x=s.mem x) ∧
      Guard ord T v

omit [DecidableEq E] [DecidableEq F] [Fintype E] in
theorem Populate.install (pop : Populate P hb₀ π σ ℓ z code A Guard)
    (I : Present P (VBank.Z P r n 0 perm) B s 0 hb₀) (empty : B.Empty)
    (aligned : Twin.Aligned π σ σ B z) (stamp : Stamp σ ℓ z)
    (keys : Edit.Initial z s (keybase r n) (fun _=>false))
    (freshMask : z.q.mask=z.p.freshMask z.q.labels)
    (time : z.q.top=1 ∨ z.q.top=2*Seed.cols r n)
    (ordered : Ordered z perm B s) (fit : P.cell n+4<2^b) :
    ∃ v k, Exec code s k v ∧ (k:ℝ)≤A ∧
      Present P (VBank.Z P r n 0 perm) B v 0 hb₀ ∧ Fence P n r s v ∧
      Edit.Initial z v (keybase r n) (fun _=>false) ∧
      v.mem (word b (P.cell n+4))=s.mem (word b (P.cell n+4)) ∧ Guard perm B v := by
  obtain ⟨v,k,run,bill,keep,guard⟩ := pop I empty aligned stamp keys freshMask time ordered
  have axes := VBank.axes_top I.room (by omega : 2^0≤n+2)
  have gap := VBank.top_cell P I.room.old
  have lo : Seed.limit r n ≤ VBank.top P n := (Nat.le_add_right _ _).trans (I.room.slots_low.trans axes)
  have lk := tape_low r n
  have sp := PlaceFixed.slab_margin P I.room.old
  have packed := keep_below (t:=v) I (fun a h => keep _ (.inl (h.trans_le axes)))
  have tape : Edit.Initial z v (keybase r n) (fun _=>false) := by
    apply Emit.Old.keep keys
    · rw [List.length_map,Physical.Book.Link.size,stamp.length];omega
    intro x _ hx
    rw [List.length_map,Physical.Book.Link.size,stamp.length] at hx
    exact keep _ (.inl (by omega))
  exact ⟨v,k,run,bill,packed,(fun _ _=>keep _ (by omega)),tape,
    keep _ (.inr (by rw [word_exact fit];omega)),guard⟩

theorem arrangeWith (M : Stamp σ ℓ u) (step : u.Restart z cap es)
    (hi : ptr (SortedStep.slot P+3) n<2^b) (text : (Cold.code q g h 8).span<2^b)
    (pop : Populate P hb₀ π σ ℓ z code A Guard) :
    Arrange P hb₀ π σ perm z B (.seq (rearrange P) code) ((arrangeCost P r n:ℝ)+A) Guard := by
  intro s U
  obtain ⟨ord,T,v,k,run,paid,I,empty,aligned,W,keys,defic,ordered⟩ :=
    arrange M step hi text _ U
  have stamp := M.dark step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl,_,_,_,time,_,_,mask⟩ := step
  have fresh : z.q.mask = z.p.freshMask z.q.labels := by rw [mask,hl]
  have top : z.q.top=2*Seed.cols r n := by rw [time,M.length];unfold Seed.cols;omega
  have large := SortedStep.headroom P n
  have fit := SortedStep.wide P n (I.room.old.pos.trans_le I.room.old.rank) hi
  obtain ⟨t,l,go,bill,J,fr,tape,defic',guard⟩ :=
    pop.install I empty aligned stamp keys fresh (.inr top) ordered (by omega)
  exact ⟨ord,T,t,_,.seq run go,by rw [Nat.cast_add];exact add_le_add paid bill,
    J,empty,aligned,W.trans fr,tape,defic'.trans defic,guard⟩

def initialPrep (P : Engines e η g h) (code : Cmd) (y j : ℕ) :=
  Cmd.seq code (fresh P.reserve y j .boot)

omit [DecidableEq F] [Fintype E] in
/-- On a cold reset both priority keys are constant functions of
the tag. Consequently identity order already realizes the tie-break.
Only the search directory and the controller registers are initialized. -/
theorem arrangeFirst {labels : List E} {hl : ∀ e, e∈labels} {cut : ℕ}
    (U : Page P 0 hb₀ π σ (fun _=>Equiv.refl _) ℓ y j (fun _=>false)
      (Priority.boot c hl cut) B s)
    (empty : B.Empty)
    (pop : Populate P hb₀ π σ ℓ (Priority.boot c hl cut) code A Guard)
    (fit : P.cell n+5+(n+r+r)<2^b)
    (hold : ∀ {ord T w v}, Guard ord T w →
      (∀ a : Word b, a.val<P.cell n+4 ∨ P.cell n+5+(n+r+r)≤a.val → v.mem a=w.mem a) → Guard ord T v) :
    ∃ v k, Exec (initialPrep P code y j) s k v ∧
      (k:ℝ)≤A+((Register.cost P.reserve y j .boot+ResetMask.length r (n+r):ℕ):ℝ) ∧
      Page P 0 hb₀ π σ (fun _=>Equiv.refl _) ℓ y j (fun _=>false)
        (Priority.boot c hl cut) B v ∧ Fence P n r s v ∧
      Guard (fun _ => Equiv.refl _) B v ∧ liveCount B false=0 := by
  have ordered : Ordered (Priority.boot c hl cut) (fun _=>Equiv.refl _) B s :=
    fun _ _ _ h => .inr ⟨rfl,h⟩
  obtain ⟨t,k,run,bill,I,keep,keys,_,guard⟩ :=
    pop.install U.live.axes empty U.aligned U.stamp U.keys rfl (.inl rfl) ordered (by omega)
  have gap := VBank.top_cell P I.room.old
  have lim : keybase r n≤P.cell n := (Nat.le_add_right _ _).trans
    ((tape_low r n).trans ((Nat.le_add_right _ _).trans (I.room.slots_low.trans
      ((VBank.axes_top I.room (by omega : 2^0≤n+2)).trans (by omega)))))
  have wages : Wages (Priority.boot c hl cut) n t := by
    intro j
    have A := U.stamp.aligned.normal.1 j
    have L := U.stamp.length
    have hx : (First.layout r n).wt+(Priority.boot c hl cut).p.tag (.inl j)<keybase r n := by
      unfold keybase First.layout;dsimp;omega
    rw [keep _ (.inl (by rw [word_exact (by omega)];exact hx))]
    exact U.wages j
  have input : StateIn t r n (Priority.boot c hl cut).state.deficit 0
      (Priority.boot c hl cut).q.top (P.cell n) .boot :=
    ⟨I.rows,I.cols,c.initial_deficit,rfl,rfl⟩
  obtain ⟨v,go,V,_,frame⟩ := setupPage (j:=j) (y:=y) I empty U.aligned U.stamp wages keys
    input rfl (by omega) fit
  exact ⟨v,_,.seq run go,by rw [Nat.cast_add];exact add_le_add bill (le_refl _),
    V,keep.trans (fun _ _=>frame _ (.inl (by omega))),hold guard frame,empty false⟩

end WMI.PivotCache.Rebase.Register.Generic
