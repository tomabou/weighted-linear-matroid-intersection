import WMI.PivotReverseMirrorStep

/-! The same priority mirror is physically built at a Step boundary,
when the accepted chronological queue is empty and both primal
dictionaries are materialized. Only geometry and previously generated
frozen order tapes are ingredients; no preexisting mirror values. -/
namespace WMI.PivotCache.ReverseMirror.Place
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose WMI.Cost
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines Book)
open WMI.PivotCache.TwinDual
set_option maxRecDepth 4096
set_option maxHeartbeats 2300000
variable {F : Type} [Field F] {q r n H g h b : ℕ} {e : F ≃ Fin q} {η : ℝ}
  {P : Engines e η g h} {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)}
  {B : Book F r n} {s t : State b} {hb : 2^H≤b} {ρ : Equiv.Perm (Fin r)}

def boot (P : Engines e η g h) := Cmd.seq (setup P) (refresh q h)

def bootFee (P : Engines e η g h) (r n H : ℕ) := setupFee P+h+53+
  PriorityRows.ticks q H r (cols r n)+CrossBlock.refreshCharge q r (cols r n) H

theorem boot_exec (A : VBank.Live P B s H hb perm) (empty : B.Empty)
    (F : Maps P s r n H ρ) (hL : 2^H≤n+2) (fit : P.cell n≤2^b) (text : (boot P).span<2^b) :
    ∃ t k, Exec (boot P) s k t ∧ RAM.run (compile (boot P)) (k+1) (word b 0) s=some t ∧
      k≤bootFee P r n H ∧ Live P B t H hb perm ρ ∧ Bank.Controls s t ∧
      (∀ z : Word b, z.val<u P n ∨ PlaceFixed.slabBase P n 4≤z.val → t.mem z=s.mem z) := by
  let R := A.axes.room
  have txt := text
  simp only [boot,Cmd.span] at txt
  obtain ⟨v,E,vm,S,_,control⟩ := setup_exec A.axes
  have rs : RebasePorts v (stage P n) (baseline P n) (tile P n) H (map P n) (packets P r n) :=
    ⟨S.temp,S.target,S.scratch,S.depth,S.map,S.packets⟩
  have CV : Bank.Suspended e (numerical B perm) v (Nat.two_pow_pos H) hb h n :=
    (A.axes.one true).packed.frame (fun a _ _=>congrFun vm a)
  have FF := map_frame F R hL fit (fun a _ _=>congrFun vm a)
  have top := bank_before R hL
  have en : (numerical B perm).history.length=0 := by
    simpa only [numerical,CrossBlock.permute_length,Twin.Book.used] using empty true
  have sl : B.slack := by
    intro x
    have z : (B.cache x).history.length=0 := empty x
    unfold blockSize
    omega
  have O₁ := ordered R hL
  have O₂ := end_aligned R hL
  obtain ⟨t,k,GO,_,bill,fr,_,out⟩ := refresh_exec (baseU:=u P n) rs (rect R hL fit)
    (can_transpose R hL fit) CV ((congrFun vm _).trans A.axes.cols) FF.forward FF.identity
    (top.trans (Nat.le_add_right _ _)) (top.trans (Nat.le_add_right _ _))
    (top.trans (Nat.le_add_right _ _)) en (by omega)
  have E' : Exec (boot P) s (setupFee P+(h+53+PriorityRows.ticks q H r (cols r n)+k)) t :=
    .seq E GO
  have lows (z : Word b) (a : z.val<u P n) : t.mem z=s.mem z := by
    have z₀ : u P n≤stage P n := (Nat.le_add_right _ _).trans O₁.2.1
    have z₁ : u P n≤baseline P n := z₀.trans ((Nat.le_add_right _ _).trans O₁.2.2.1)
    have z₂ : u P n≤tile P n := z₁.trans ((Nat.le_add_right _ _).trans O₁.2.2.2.1)
    exact (fr z (Or.inl (a.trans_le z₀)) (Or.inl (a.trans_le z₁))
      (Or.inl (a.trans_le z₂))).trans (congrFun vm z)
  have under : start P n≤u P n := Nat.le_add_right _ _
  refine ⟨t,_,E',E'.run_compile text,by unfold bootFee;omega,
    ⟨low_primal A sl fit (fun z hz=>lows z (hz.trans_le under)) hL,
      map_frame F R hL fit (fun z _ hz=>lows z hz),out⟩,?_,?_⟩
  · intro z h
    exact (refresh_controls CV ((congrFun vm _).trans A.axes.cols) GO z h).trans (control z h)
  · intro z hz
    rcases hz with lo|hi
    · exact lows z lo
    · have h : limit P n≤z.val := (limit_slab P (R.old.pos.trans_le R.old.rank)).trans hi
      have t' := O₁.2.2.2.2.trans h
      have t₀ : tile P n≤z.val := (Nat.le_add_right _ _).trans t'
      exact (fr z (Or.inr (O₁.2.2.1.trans ((Nat.le_add_right _ _).trans (O₁.2.2.2.1.trans t₀))))
        (Or.inr (O₂.trans t₀)) (Or.inr t')).trans (congrFun vm z)

theorem normal_rate (P : Engines e η g h) (hr : 0<r) :
    syncFee P r≤(setupFee P+2*h+83+12+7*q)*r := by
  unfold syncFee regular appendTicks
  have b := Nat.le_mul_of_pos_right (setupFee P+2*h+83) hr
  rw [show (setupFee P+2*h+83+12+7*q)*r=(setupFee P+2*h+83)*r+(12+7*q)*r by ring]
  omega

theorem reset_rate (_P : Engines e η g h) (hr : 0<r)
    (hL : 2^H≤n) (hrL : 2^H≤r) (hR : r≤n) :
    rebuildFee q h r (cols r n) H*2^H≤
      3*(2*h+121+14*q+420*q)*n*r*(H+1) := by
  let L := (2:ℕ)^H
  let c := cols r n
  have x : L≤c := by unfold c cols;omega
  have z : L≤1*r := by simpa using hrL
  have rate := copy_rate (q:=q) hr x z
  have n' : L≤c*r := x.trans (Nat.le_mul_of_pos_right _ hr)
  have y := Nat.mul_le_mul_left (2*h+80) n'
  change rebuildFee q h r c H*L≤_
  rw [show rebuildFee q h r c H*L=(2*h+80)*L+
    (PriorityRows.ticks q H r c+8+CrossBlock.refreshCharge q r c H)*L by unfold rebuildFee;ring]
  have I := Nat.add_le_add y rate
  have J : (2*h+80)*(c*r)+((41+14*q)*c*r+105*q*(2+2*1)*c*r*(H+1))≤
      (2*h+121+14*q+420*q)*c*r*(H+1) := by
    have z := Nat.le_mul_of_pos_right ((2*h+121+14*q)*c*r) (Nat.succ_pos H)
    rw [show (2*h+80)*(c*r)+((41+14*q)*c*r+105*q*(2+2*1)*c*r*(H+1)) =
      (2*h+121+14*q)*c*r+420*q*c*r*(H+1) by ring,
      show (2*h+121+14*q+420*q)*c*r*(H+1) =
      (2*h+121+14*q)*c*r*(H+1)+420*q*c*r*(H+1) by ring]
    exact Nat.add_le_add_right z _
  have K : c≤3*n := by unfold c cols;omega
  have T := Nat.mul_le_mul_right (H+1) (Nat.mul_le_mul_right r (Nat.mul_le_mul_left (2*h+121+14*q+420*q) K))
  exact I.trans (J.trans (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using T))

end WMI.PivotCache.ReverseMirror.Place
