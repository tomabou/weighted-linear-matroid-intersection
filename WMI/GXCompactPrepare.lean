import WMI.GXCompactActivation

/-! # Arbitrary-label endpoint tapes for the shared restart instruction sequence -/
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

variable [DecidableEq E]

abbrev Resident (P : Engines e η g h) (n : ℕ) (u : Stage c E E) (es : List Event)
    (f : V E r → Bool) (s : State b) :=
  Form.Setup u es (keybase r n) (space P r n) (First.layout r n).wt f (Atlas.sources r n) s

theorem copyResident (W : Resident P n u es f s)
    (hold : ∀ x : Word b, x.val < space P r n → t.mem x=s.mem x)
    (pins : Form.Start t r u.q.labels.length (space P r n) (keybase r n)
       (First.layout r n).wt (Atlas.sources r n) (u.q.top+es.length)) :
    Resident P n u es f t := by
  refine ⟨pins,W.base.keep hold,W.low,?_⟩
  intro a
  have lim := W.base.limit
  have lo := W.low
  have hh := W.base.align.normal.1 a
  rw [hold _ (by rw [word_exact (by omega)];omega)]
  exact W.wages a

theorem retain (W : Resident P n u es f s) (R : Safe P Z b H)
    (frame : Export.Frame P r n false s t) (regs : Preserve s t) :
    Resident P n u es f t := by
  apply copyResident W (frame.small R)
  exact ⟨(regs.controls _ (by decide)).trans W.pins.rows,
    (regs _ (.inr (.inl rfl))).trans W.pins.cols,
    (regs _ (.inr (.inr (by decide)))).trans W.pins.high,
    (regs _ (.inr (.inr (by decide)))).trans W.pins.dest,
    (regs _ (.inr (.inr (by decide)))).trans W.pins.price,
    (regs _ (.inr (.inr (by decide)))).trans W.pins.left,
    (regs _ (.inr (.inr (by decide)))).trans W.pins.right,
    (regs _ (.inr (.inr (by decide)))).trans W.pins.weight⟩

omit [DecidableEq E] in
theorem fitsHere (R : Safe P Z b H) (labels : u.q.labels = List.ofFn σ.symm) :
    ∃ (nd : u.q.labels.Nodup) (S : Physical.Space u.q.labels.length r b),
      Form.Fits (u.book nd S) q (space P r n) (e 0).val ∧
      Radix.baseBits (2*(u.q.labels.length+r))*8 ≤ b := by
  have len : u.q.labels.length=n+r := by rw [labels,List.length_ofFn]
  have nd : u.q.labels.Nodup := by rw [labels];exact List.nodup_ofFn.mpr σ.symm.injective
  have high : (plan P r n b).stop < 2^b :=
    (Rack.before_tier P R.room.old ((Nat.two_pow_pos H).trans_le R.room.hB)).trans R.width'
  have arena : (plan P r n b).base+4*Physical.width u.q.labels.length r b < 2^b := by
    rw [len]
    change (plan P r n b).time < _
    unfold Rack.Layout.stop Rack.Layout.limit at high
    omega
  let S : Physical.Space u.q.labels.length r b :=
    ⟨(plan P r n b).base,(Nat.two_pow_pos H).trans_le R.room.hB,arena⟩
  have Eq : Form.rack (u.book nd S) q (space P r n) = plan P r n b := by
    change Rack.Layout.mk u.q.labels.length r b q (space P r n) = _
    rw [len];rfl
  obtain ⟨width,digits⟩ := form_width R.room.old R.width'
  refine ⟨nd,S,⟨width,?_,(e 0).isLt,by rw [Eq];rfl,by rw [Eq];exact high⟩,?_⟩
  · change r ≤ u.q.labels.length;omega
  · rw [len];exact digits

theorem preload (W : Resident P n u es f s)
    (I : Present P Z B s H hb) (R : Safe P Z b H) (labels : u.q.labels = List.ofFn σ.symm) :
    ∃ t k, Exec (Export.prepare q) s k t ∧ k≤prepFee q b r n ∧ t.mem=s.mem ∧ Controls s t ∧
      Pins P r n H t ∧ Resident P n u es f t := by
  obtain ⟨nd,S,h,digits⟩ := fitsHere R labels
  have len : u.q.labels.length=n+r := by rw [labels,List.length_ofFn]
  obtain ⟨v,k,ex,bound,hd,mem,ctl⟩:= Form.openHeader h W.pins
  change Form.Header v r u.q.labels.length _ _ _ _ _ at hd
  change k ≤ 42*b+5*u.q.labels.length+5*r+49 at bound
  rw [len] at hd bound
  obtain ⟨t,run,res,hd'⟩ := Form.setup hd (script q)
  have iv := keep_below (t:=v) I (fun j _ => congrFun mem j)
  have pins := gather_ready iv R.key hd' res
  let w := execute Export.setup t
  have same : w.mem=s.mem:=res.mem.trans mem
  have control : Controls s w := by
    have ex₂ : Exec (block Export.setup) t Export.setup.length w:=block_exec _ _
    have hold := Rank.frame ex₂ (show Rank.check (fun j => decide (j.val<81)) (block Export.setup)=true by decide)
    intro j hj
    refine (hold _ ?_).trans ((res.stable.controls _ hj).trans (ctl _ hj))
    simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨w,_,.seq ex (.seq run (block_exec Export.setup t)),Nat.add_le_add_right bound _,
    same,control,pins,copyResident W (fun j _ => congrFun same j) ?_⟩
  rw [len]
  exact ⟨pins.rank,pins.count,hd'.high,hd'.args .coord,hd'.args .key,hd'.args .left,
    hd'.args .right,hd'.args .weight⟩

end WMI.PivotCache.Rebase.Register.Generic
