import WMI.GXCompactRepair
import WMI.GXCompactJump

/-! # Complete native post-edit reprice on the retained ground -/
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

variable [DecidableEq E] [DecidableEq F] [Fintype E]

def resume (P : Engines e η g h) :=
  Cmd.seq (Register.jump P.reserve) (Register.repair q (e 0).val)

theorem resume_exec (I : Present P (PlaceFixed.layout P r n H perm) B s H hb)
    (labels : u.q.labels = List.ofFn σ.symm)
    (empty : B.Empty) (before : Twin.Aligned π σ σ B u) (after : Twin.Aligned π σ σ B z)
    (time : s.reg 226=word b (u.q.top+es.length))
    (price : s.reg 230=word b (keybase r n)) (flag : s.reg 170=word b 1)
    (base : Plate.Base u s (keybase r n) (space P r n) es f (Atlas.sources r n))
    (wages : ∀ j, s.mem (word b ((First.layout r n).wt+u.p.tag (.inl j)))=Signed.enc b (c.w j))
    (miss : u.Restart z cap es) (clock : u.ClockEnvelope u.q.labels.length)
    (small : u.Small M) (fit : 2*(M+1+5*r) < 2^b)
    (room : ∀ v m, 5*r+1+(Mate.distance c (Plate.costAt u es false)
      (Plate.costAt u es true) v m).toNat < 2^b)
    (width : ptr (P.tier (q+25)) n < 2^b) (lanes : 2^H≤n+2) :
    ∃ k t, Exec (resume P) s k t ∧
      k ≤ P.reserve+50+fee q (e 0).val b H n u cap es ∧
      Repriced P (PlaceFixed.layout P r n H perm) H hb π σ z B t ∧
      VBank.Live P B t H hb perm ∧ outside P r n s t := by
  have len : u.q.labels.length=n+r := by rw [labels,List.length_ofFn]
  let Z := PlaceFixed.layout P r n H perm
  have gap : stop Z q H+4 ≤ P.cell n :=
    PlaceFixed.stops_before_spill P I.room.old lanes perm
  have safe : Safe P Z b H := ⟨I.room,by omega,width,PlaceFixed.key_slot P perm⟩
  obtain ⟨v,start,mem,cur,still,W⟩ := ready I len time price base wages
  have T := keep_below (t:=v) I (fun j _ => congrFun mem j)
  obtain ⟨k,t,go,limit,_,frame,result⟩ :=
    repair W T safe labels empty before after cur (still.trans flag) miss clock small fit room
  exact ⟨_,t,.seq start go,Nat.add_le_add_left limit _,result,VBank.initial result.packed empty,
    fun j x h => (frame _ x h).trans (congrFun mem j)⟩

end WMI.PivotCache.Rebase.Register.Generic
