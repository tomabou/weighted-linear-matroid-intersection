import WMI.StepBasisPublish
import WMI.PivotReverseMirrorRoom

/-! Cold and hot Step right-basis order. Changes are entirely inside
the priority-mirror slab. In particular the old real GX labels and
dictionary are untouched. -/
namespace WMI.StepTranspose.BasisInstall.Boot
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Contract WMI.Cost
open WMI.PivotCache WMI.PivotCache.TwinDual WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines Book)
open WMI.GX WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link
open WMI.Cost.Radix
open WMI.PivotCache.Rebase (Official Stamp official keybase)
set_option maxRecDepth 4096
set_option maxHeartbeats 2100000
variable {F : Type} [Field F] {b q r n H g h d i : ℕ}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {s : State b}
  {B : Book F r n} {π : Bool→Fin (cols r n) ≃ Fin (cols r n)} {hb : 2^H≤b}

def fixed (P : Engines e η g h) :=
  Cmd.seq (code P) (.seq BasisInstall.command publish)

def fixedFee (P : Engines e η g h) (H r n : ℕ) :=
  fee P r+BasisInstall.fee r+publishFee H r n

def Below (P : Engines e η g h) (n : ℕ) (a : Word b) : Prop :=
  a.val<ReverseMirror.Place.start P n ∨ PlaceFixed.slabBase P n 4≤a.val

structure Geometry (P : Engines e η g h) (b r n H : ℕ) (tag tier : Fin r→ℕ) : Prop where
  boot : Rank.Bounds b (rankBase (keybase r n) true) (temp P n) r
  sort : BasisInstall.Room b (SlotsInit.index true r n) (rankBase (keybase r n) true) (temp P n)
    (2*cols r n+1) (baseBits r) r (temp P n+r) (temp P n+2*r) tag tier
  publication : Space P b r n H
  noWrite (a : Word b) : Below P n a →
    (a.val<temp P n ∨ temp P n+r≤a.val) ∧
    (a.val<temp P n+r ∨ temp P n+r+r≤a.val) ∧
    (a.val<temp P n+2*r ∨ temp P n+2*r+r≤a.val) ∧
    (a.val<ReverseMirror.Place.map P n ∨
      ReverseMirror.Place.map P n+(2*r+Rows.parts (cols r n) (2^H))≤a.val)

private theorem tape_low (r n : ℕ) : keybase r n+8*(n+r+r)≤Seed.limit r n := by
  unfold keybase First.layout Seed.limit Seed.second Seed.first Slots.base;dsimp;omega

theorem geometry {tag tier : Fin r→ℕ}
    (R : TwinDual.Room P (PlaceFixed.layout P r n H π) H b)
    (hl : 2^H≤n+2) (upper : Bank.ptr (Recode.Place.exponent P+3) n<2^b)
    (tags : ∀ j, tag j<cols r n) (tiers : ∀ j, tier j≤2*cols r n) :
    Geometry P b r n H tag tier := by
  let A := n+2
  let Z := PlaceFixed.layout P r n H π
  let lo := ReverseMirror.Place.start P n
  let s₁ := ReverseMirror.Place.limit P n
  let W := base r
  have hN := R.old.rank
  have hr := R.old.pos
  have hn : 0<n := hr.trans_le hN
  have a₀ : 3≤A := by dsimp [A];omega
  have low : P.cell n≤Bank.ptr (Recode.Place.exponent P+3) n := by
    unfold Engines.cell Engines.reserve Recode.Place.exponent Engines.tier Bank.ptr
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have stopFit : P.cell n<2^b := low.trans_lt upper
  have sz : lo+2*r+Rows.parts (cols r n) (2^H)≤temp P n := by
    have h := (ReverseMirror.Place.sizes (H:=H) R.old hl (R.planes true).qPos).2.2.2.2
    change lo+2*r+Rows.parts (cols r n) (2^H)≤lo+1*ReverseMirror.Place.unit q n
    omega
  have unit3 : 5*r≤ReverseMirror.Place.unit q n := by
    have a₁ : 5≤A^2 := (by decide : 5≤3^2).trans (Nat.pow_le_pow_left a₀ _)
    have a₂ := Nat.mul_le_mul_right r a₁
    have a₃ := Nat.mul_le_mul_left (A^2) (show r≤A by unfold A;omega)
    have k : A^2*A≤A^(q+5) := by rw [←pow_succ];exact Nat.pow_le_pow_right (by omega) (by omega)
    change 5*r≤A^(q+5)
    omega
  have htmp : temp P n+5*r≤s₁ := by
    change lo+1*ReverseMirror.Place.unit q n+5*r≤lo+5*ReverseMirror.Place.unit q n
    omega
  have high : s₁≤PlaceFixed.slabBase P n 4 := ReverseMirror.Place.limit_slab P hn
  have finite : s₁<2^b := (Nat.le_add_right _ 2).trans_lt
    ((ReverseMirror.Place.limit_cell P R.old).trans_lt stopFit)
  have below0 : SlotsInit.stop r n≤lo := by
    exact (R.old.low false).trans ((R.bankOrder false).trans
      ((R.bankStop false).trans (ReverseMirror.Place.reverse_before R hl)))
  have bk : keybase r n+8*(n+r+r)≤lo :=
    (tape_low r n).trans ((Nat.le_add_right _ _).trans below0)
  have Ltag : ∀ j, rankBase (keybase r n) true+8*tag j<temp P n := by
    intro j
    have l := tags j
    unfold rankBase
    change keybase r n+1+4*1+8*tag j<lo+1*ReverseMirror.Place.unit q n
    unfold Seed.cols at l
    omega
  have labels : SlotsInit.index true r n+r≤temp P n := by
    have ll := (SlotsInit.bounds true r n).2
    have h := R.old.rank
    change SlotsInit.index true r n+r≤lo+1*ReverseMirror.Place.unit q n
    unfold Seed.cols at ll
    omega
  have WM : W≤2*r := base_le hr
  have hBase : W≤A^2 := by
    have a : 2*r≤A^2 := by unfold A; nlinarith
    exact WM.trans a
  have RBase : 2*Seed.cols r n+1≤A^3 := by
    have ax : 2*Seed.cols r n+1≤7*A := by unfold Seed.cols A;omega
    have ay : 7≤A^2 := (by decide : 7≤3^2).trans (Nat.pow_le_pow_left a₀ _)
    have az := Nat.mul_le_mul_right A ay
    exact ax.trans (az.trans (by rw [←pow_succ]))
  have expo (k : ℕ) (h : k≤16) : A^k<2^b := by
    have ex : 16≤Recode.Place.exponent P+3 := by unfold Recode.Place.exponent Engines.tier;omega
    exact (Nat.pow_le_pow_right (by omega) (h.trans ex)).trans_lt upper
  have bits : baseBits r*8≤b := by
    have WW := Nat.pow_le_pow_left hBase 8
    have en : W^8=2^(baseBits r*8) := by
      unfold W base
      rw [pow_mul]
    rw [en,←pow_mul] at WW
    have v : 2^(baseBits r*8)<2^b := WW.trans_lt (expo 16 le_rfl)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp v |>.le
  have trip := Nat.mul_le_mul (Nat.mul_le_mul hBase RBase) RBase
  rw [←pow_add,←pow_add] at trip
  refine ⟨⟨?_,?_,bits⟩,⟨?_,?_,?_,?_,hBase.trans_lt (expo 2 (by decide)),
    (lt_of_le_of_lt (le_trans (Nat.two_pow_pos H) R.hB) Nat.lt_two_pow_self)⟩,
    ?_,?_⟩
  · unfold rankBase
    change keybase r n+1+4*1+4*r≤lo+1*ReverseMirror.Place.unit q n
    omega
  · change temp P n+r+r+W+r<2^b
    omega
  · exact ⟨labels,Ltag,by omega,RBase.trans_lt (expo 3 (by decide)),
      (base_gt r).le,Nat.two_pow_pos _,trip.trans (expo 8 (by decide)).le,
      fun j => by have := tags j;omega,fun j => by have := tiers j;omega⟩
  · exact le_rfl
  · omega
  · omega
  · refine ⟨?_,by omega,(R.planes true).xyy,R.hB,?_⟩
    · change lo+2*r≤lo+1*ReverseMirror.Place.unit q n+r
      omega
    · change lo+2*r+Rows.parts (cols r n) (2^H)≤2^b
      have t1 : lo+1*ReverseMirror.Place.unit q n≤s₁ := by
        change lo+1*ReverseMirror.Place.unit q n≤lo+5*ReverseMirror.Place.unit q n
        omega
      omega
  · intro a h
    have le : lo≤temp P n := by
      change lo≤lo+1*ReverseMirror.Place.unit q n
      omega
    change a.val<lo ∨ PlaceFixed.slabBase P n 4≤a.val at h
    change (a.val<temp P n ∨ temp P n+r≤a.val) ∧
      (a.val<temp P n+r ∨ temp P n+r+r≤a.val) ∧
      (a.val<temp P n+2*r ∨ temp P n+2*r+r≤a.val) ∧
      (a.val<lo ∨ lo+(2*r+Rows.parts (cols r n) (2^H))≤a.val)
    omega

theorem fixed_exec {tag tier : Fin r→ℕ}
    (hr : s.mem (word b 0)=word b r) (hn : Bank.Header s n)
    (HD : s.reg 246=word b H) (HL : s.reg 247=word b (2^H))
    (R : Geometry P b r n H tag tier)
    (Data : BasisOrder.Input s (SlotsInit.index true r n) (rankBase (keybase r n) true) tag tier)
    (inj : Function.Injective tag) :
    ∃ (t : State b) (k : ℕ) (ρ : Fin r ≃ Fin r), Exec (fixed P) s k t ∧
      k≤fixedFee P H r n ∧ Publication P r n H t ρ ∧
      (∀ j z : Fin r, j<z → tier (ρ z)<tier (ρ j) ∨ tier (ρ j)=tier (ρ z) ∧ tag (ρ j)<tag (ρ z)) ∧
      t.reg 246=word b H ∧ t.reg 247=word b (2^H) ∧
      ∀ a : Word b, Below P n a → t.mem a=s.mem a := by
  obtain ⟨u,boot,A,mem⟩ := exec hr hn HD HL R.boot
  have data : BasisOrder.Input u (SlotsInit.index true r n) (rankBase (keybase r n) true) tag tier :=
    ⟨fun j => (congrFun mem _).trans (Data.tags j),fun j => (congrFun mem _).trans (Data.ranks j)⟩
  obtain ⟨v,k,ρ,sort,kc,fw,iv,asc,frame⟩ := BasisInstall.exec A.sort data R.sort inj
  have safe (z : Reg) (h : z=92 ∨ 99<z.val∧z≠208∧z≠209∧z≠210) :=
    Rows.saved sort z (BasisInstall.saves z h)
  have Pins : Pins v P r n H :=
    ⟨(safe 129 (by decide)).trans A.map,(safe 126 (by decide)).trans A.forward,
      (safe 127 (by decide)).trans A.rows,(safe 128 (by decide)).trans A.cols,
      (safe 246 (by decide)).trans A.depth,(safe 247 (by decide)).trans A.lanes⟩
  obtain ⟨t,code,installed,d,l,fr⟩ := publish_exec Pins R.publication fw iv
  refine ⟨t,fee P r+(k+publishFee H r n),ρ,.seq boot (.seq sort code),by unfold fixedFee;omega,
    installed,asc,d.trans Pins.depth,l.trans Pins.lanes,?_⟩
  intro a hs
  obtain ⟨ha,hb,hc,hd⟩ := R.noWrite a hs
  exact (fr a hd).trans ((frame a ha hb hc).trans (congrFun mem a))

end WMI.StepTranspose.BasisInstall.Boot
