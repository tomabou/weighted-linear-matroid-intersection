import WMI.GXCompactHit

/-! # Resetting the compact search after a failed period -/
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
variable {ℓ N : ℕ} [DecidableEq E] [DecidableEq F] [Fintype E]
set_option maxHeartbeats 2600000


/-- Installation itself is independent of the physical permutation.
In particular, a search backend may refresh its bounded order between
the rank sweep and this command, provided the low key image, deficit and
reserved spill interval are left intact. -/
theorem install_after {perm' : Shift r n}
    (U : Page P H hb π σ perm ℓ y j f u B s)
    (step : u.Restart z cap es)
    (I : Present P (PlaceFixed.layout P r n H perm') T t H hb)
    (empty : T.Empty) (A : Twin.Aligned π σ σ T z)
    (E : Edit.Initial z t (keybase r n) (fun _ => false))
    (W : Remains P n r s t)
    (lanes : 2^H≤n+2) (fit : P.cell n+5+(n+r+r)<2^b) :
    ∃ v, Exec (fresh P.reserve y j .miss) t
        (Register.cost P.reserve y j .miss+ResetMask.length r (n+r)) v ∧
      Page P H hb π σ perm' ℓ y j (fun _ => false) z T v ∧ Wall P n r s v ∧
      (v.reg 141).val=0 ∧
      (∀ a : Word b, a.val<P.cell n+4 ∨ P.cell n+5+(n+r+r)≤a.val → v.mem a=t.mem a) := by
  have stamp := U.stamp.dark step
  have l₀ := U.stamp.length
  have l₁ := stamp.length
  have tags : z.p.tag=u.p.tag := funext (fun t => (A.tags t).trans (U.aligned.tags t).symm)
  have defic : t.mem (word b (P.cell n+4))=word b u.state.deficit := by
    rw [W _ (.inr (.inr (.inr (word_exact (by omega)))))]
    exact U.output.image
  obtain ⟨_,_,_,_,_,_,_,same,_,_,_,_,_,_,hl,_,_,_,time,_,_,mask⟩ := step
  have input : StateIn t r n z.state.deficit 0 z.q.top (P.cell n) .miss :=
    ⟨I.rows,I.cols,by rw [same];exact defic,rfl,by rw [time,l₀]⟩
  have gap := VBank.top_cell P I.room.old
  have bottom := (VBank.axes_top I.room lanes)
  obtain ⟨v,exec,output,fresh,marks,actual,cursor,frame⟩ :=
    install (j:=j) (y:=y) I empty A input (by rw [mask,hl]) stamp.aligned.normal l₁
      (bottom.trans (by omega)) fit
  have low : keybase r n+8*(n+r+r)≤P.cell n := (tape_low r n).trans
    ((Nat.le_add_right _ _).trans (I.room.slots_low.trans (bottom.trans (by omega))))
  have low' : Seed.limit r n≤P.cell n :=
    (Nat.le_add_right _ _).trans (I.room.slots_low.trans (bottom.trans (by omega)))
  have wall : Wall P n r s v := by
    intro x hx
    exact (frame _ (.inl (by omega))).trans (W x (by omega))
  have zero : (v.reg 141).val=0 := by rw [output.args.low,word_val,Nat.zero_mod]
  have sync : liveCount T false=liveCount T true := (empty false).trans (empty true).symm
  have keys : Edit.Initial z v (keybase r n) (fun _ => false) := by
    apply Emit.Old.keep E
    · rw [List.length_map,Physical.Book.Link.size,l₁];omega
    intro x _ hi
    rw [List.length_map,Physical.Book.Link.size,l₁] at hi
    exact frame x (.inl (by omega))
  have page : Page P H hb π σ perm' ℓ y j (fun _ => false) z T v :=
    ⟨fresh,Twin.Book.clean empty,sync,A,stamp,by rw [zero];exact output,cursor,
      by omega,actual,marks,keys,U.wages.transfer wall U.stamp tags (by omega)⟩
  exact ⟨v,exec,page,wall,zero,frame⟩

theorem miss_install (U : Page P H hb π σ perm ℓ y j f u B s)
    (D : Delivery (n:=n) P probe s u)
    (S : TwinDual.Generic.Reserved D (PlaceFixed.layout P r n H perm) H)
    (fits : P.Fits n b)
    (R : Range r N d b) (L : ℓ+1≤lengthBits r N d)
    (width : ptr (P.tier (q+25)) n < 2^b) (lanes : 2^H≤n+2)
    (text : (VBank.period P probe).span<2^b)
    (weights : ∀ i, (c.w i).natAbs ≤ First.top r N d) (step : u.Restart z cap es) :
    let live := answer (u.liveEntry D.lo).tape
    ∃ t cpu k w v, Exec (VBank.period P probe) s cpu t ∧ t.reg 170=word b 1 ∧
      Exec (.seq (Resume.code P.reserve) (resume P)) t k w ∧
      Exec (fresh P.reserve y j .miss) w
        (Register.cost P.reserve y j .miss+ResetMask.length r (n+r)) v ∧
      ((cpu+1:ℕ):ℝ)≤TwinDual.Generic.parserFee D+boundaryFee P r n H 8+2 ∧
      k ≤ P.reserve+49+28*live.length + (P.reserve+50+fee q (e 0).val b H n u cap es) ∧
      Repriced P (PlaceFixed.layout P r n H perm) H hb π σ z B.clear w ∧
      Page P H hb π σ perm ℓ y j (fun _ => false) z B.clear v ∧ Wall P n r s v ∧
      (v.reg 141).val=0 ∧
      (∀ a : Word b, a.val<P.cell n+4 ∨ P.cell n+5+(n+r+r)≤a.val → v.mem a=w.mem a) := by
  intro live
  have sp := U.live.axes.room.old
  have hr := sp.pos
  have M := U.stamp
  obtain ⟨t,cpu,k,w,period,flag,go,charged,bill,X,_,W⟩ :=
    miss U.live fits U.slack U.aligned D S U.mark M.labels M.aligned U.keys U.wages
      (M.clean R L hr) step M.enclosed (M.paid hr) (R.headroom L)
      (M.safe hr sp.rank width step.1) (M.room R L hr weights) width lanes text
  have fit : P.cell n+5+(n+r+r)<2^b :=
    S.marks.trans_lt (D.bounds.1.trans_lt ((Nat.le_add_right _ _).trans_lt D.bounds.2))
  obtain ⟨v,activate,Y,fr,initial,keep⟩ :=
    install_after U step X.packed X.empty X.aligned X.keys W lanes fit
  exact ⟨t,cpu,k,w,v,period,flag,go,activate,charged,bill,X,Y,fr,initial,keep⟩

end WMI.PivotCache.Rebase.Register.Generic
