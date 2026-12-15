import WMI.PackedTileSchedule
import WMI.PackedTileSpill

/-! Real instruction bounds for the native thin-tile count.
A total product includes both the rectangular field work and an
unavoidable linear write into each physical packet. -/
namespace WMI.Packed.Tile
open WMI.PivotCache
noncomputable section
variable {p k w q a d c u : ℕ} {η time : ℝ}

def rectangle (p w : ℕ) := (max p w:ℝ)*Real.sqrt (cap p w)
def work (p k w : ℕ) (η : ℝ) :=
  ((p:ℝ)*w+(k:ℝ)*rectangle p w) * (cap p w:ℝ)^η

theorem product_rate (hp : 0<p) (hw : 0<w) :
    (count p k w:ℝ) * (cap p w:ℝ)^(2+η) ≤ 4*work p k w η := by
  let u : ℕ := cap p w
  let d : ℕ := depth u
  have hu : 0<u := (capacity_pos hp hw).1
  have hd : 0<d := (capacity_pos hp hw).2
  have hur : (0:ℝ)<u := by exact_mod_cast hu
  have hdr : (0:ℝ)<d := by exact_mod_cast hd
  have hS : (0:ℝ)<Real.sqrt u := Real.sqrt_pos.2 hur
  have huW : (max p w:ℝ)*u=(p:ℝ)*w := by
    rcases le_total p w with h|h
    · have nc : (p:ℝ)≤w := by exact_mod_cast h
      rw [max_eq_right nc,show u=p from min_eq_left h,mul_comm]
    · have nc : (w:ℝ)≤p := by exact_mod_cast h
      rw [max_eq_left nc,show u=w from min_eq_right h]
  have eu : Real.sqrt (u:ℝ)^2=(u:ℝ) := Real.sq_sqrt hur.le
  have hs : Real.sqrt (u:ℝ)≤2*(d:ℝ) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    have small : (u:ℝ) < 4*(d:ℝ)^2 := by exact_mod_cast depth_square hu
    nlinarith
  have area : (p:ℝ)*w/Real.sqrt u=rectangle p w := by
    unfold rectangle
    apply (div_eq_iff hS.ne').2
    change (p:ℝ)*w=max (p:ℝ) (w:ℝ)*Real.sqrt u*Real.sqrt u
    calc
      (p:ℝ)*w = max (p:ℝ) (w:ℝ)*u := huW.symm
      _ = max (p:ℝ) (w:ℝ)*Real.sqrt u^2 := congrArg (max (p:ℝ) (w:ℝ)*·) eu.symm
      _ = _ := by ring
  have castBill : (count p k w:ℝ)*(u:ℝ)^2*(d:ℝ)≤2*(p:ℝ)*w*((k:ℝ)+d) := by
    exact_mod_cast count_bill hp hw
  have H : (count p k w:ℝ)*(u:ℝ)^2≤2*(p:ℝ)*w+2*((p:ℝ)*w)*k/d := by
    have divBound := (le_div_iff₀ hdr).2 castBill
    refine divBound.trans_eq ?_
    field_simp
    ring
  have inv : 1/(d:ℝ)≤2/Real.sqrt u := by
    apply (div_le_div_iff₀ hdr hS).2
    simpa only [one_mul] using hs
  have H' : (count p k w:ℝ)*(u:ℝ)^2≤4*((p:ℝ)*w+(k:ℝ)*rectangle p w) := by
    have hb := mul_le_mul_of_nonneg_left inv (by positivity : 0≤2*((p:ℝ)*w)*k)
    rw [show 2*((p:ℝ)*w)*k*(1/(d:ℝ))=2*((p:ℝ)*w)*k/d by ring] at hb
    have eq : 2*((p:ℝ)*w)*k*(2/Real.sqrt u)=4*(k:ℝ)*rectangle p w := by
      rw [←area]
      ring
    rw [eq] at hb
    linarith [show (0:ℝ)≤(p:ℝ)*w by positivity]
  have H'' := mul_le_mul_of_nonneg_right H' (Real.rpow_nonneg hur.le η)
  unfold work
  rw [Real.rpow_add hur,Real.rpow_two]
  change (count p k w:ℝ)*((u:ℝ)^2*(u:ℝ)^η) ≤ _
  calc
    _ = (count p k w:ℝ)*(u:ℝ)^2*(u:ℝ)^η := by ring
    _ ≤ _ := by simpa only [mul_assoc] using H''

/-! The full tiled clock includes the actual native zero fill, finite
register save/restore, runtime dimension/depth setup and branch/halt. -/

def nativeExtra (q p w : ℕ) :=
  56+4*Spill.regs.length+6*depth (cap p w)+(2*q+3)*(p*w)

def tileConstant (q : ℕ) (time : ℝ) := time+(96+25*q+12*q*q:ℕ)

def quota (q u : ℕ) (η time : ℝ) :=
  ⌈tileConstant q time*(u:ℝ)^(2+η)⌉₊

def nativeBudget (q p k w : ℕ) (η time : ℝ) :=
  nativeExtra q p w+(if 0<p ∧ 0<k ∧ 0<w then
    totalFee p k w (cap p w) (depth (cap p w)) (quota q (cap p w) η time)
    else 0)

def multiplier (q : ℕ) (time : ℝ) :=
  (57+4*Spill.regs.length+2*q+9:ℕ)+4*(tileConstant q time+32)

theorem tile_fee (hp : a≤u) (hk : d≤u) (hw : c≤u) (hu : 0<u) (hη : 0≤η) {k₀ : ℕ}
    (ticks : ((k₀+1:ℕ):ℝ)≤time*(u:ℝ)^(2+η)+
      (28+inputTicks q a d c+2+PlaneRect.rectCost q a c:ℕ)) :
    k₀+1≤quota q u η time := by
  have s := final_fee (q:=q) (p:=a) (k:=d) (w:=c) (time:=time) (α:=2+η) (by linarith) hu hp hk hw
  have P : 1≤(u:ℝ)^(2+η) := Real.one_le_rpow (by exact_mod_cast hu) (by positivity)
  have eq : ((28+inputTicks q a d c+2+PlaneRect.rectCost q a c:ℕ):ℝ)=
      28+((inputTicks q a d c+2+PlaneRect.rectCost q a c:ℕ):ℝ) := by push_cast;ring
  have b : ((k₀+1:ℕ):ℝ)≤tileConstant q time*(u:ℝ)^(2+η) := by
    have r := mul_le_mul_of_nonneg_left P (show (0:ℝ)≤28 by norm_num)
    rw [eq] at ticks
    unfold tileConstant
    push_cast at s ticks ⊢
    linarith only [s,ticks,r]
  exact_mod_cast (b.trans (Nat.le_ceil (tileConstant q time*(u:ℝ)^(2+η))))

theorem area_work (hη : 0≤η) (hp : 0<p) (hw : 0<w) :
    (p:ℝ)*w≤work p k w η := by
  have hu : 1≤(cap p w:ℝ) := by exact_mod_cast (capacity_pos hp hw).1
  have wbase : (p:ℝ)*w≤(p:ℝ)*w+(k:ℝ)*rectangle p w := by
    exact le_add_of_nonneg_right (by unfold rectangle;positivity)
  exact wbase.trans (le_mul_of_one_le_right (by unfold rectangle;positivity) (Real.one_le_rpow hu hη))

theorem startup_rate (hη : 0≤η) (q : ℕ) :
    (nativeExtra q p w:ℝ) ≤ (56+4*Spill.regs.length:ℕ)+(2*q+9:ℕ)*work p k w η := by
  have W : 0≤work p k w η := by unfold work rectangle;positivity
  by_cases hp' : 0<p
  · by_cases hw' : 0<w
    · have h := area_work (p:=p) (w:=w) (k:=k) hη hp' hw'
      have d₀ : depth (cap p w)≤p*w := by
        have a : cap p w≤p := min_le_left _ _
        exact (Nat.sqrt_le_self _).trans (a.trans (Nat.le_mul_of_pos_right _ hw'))
      have d₁ : (depth (cap p w):ℝ)≤(p:ℝ)*w := by exact_mod_cast d₀
      have r := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (2*q+9))
      unfold nativeExtra
      push_cast at r ⊢
      linarith only [r,d₁]
    · have z : w=0 := by omega
      subst w
      have : depth (cap p 0)=0 := by simp [depth,cap]
      simp only [nativeExtra,this,Nat.mul_zero,Nat.add_zero]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) W)
  · have z : p=0 := by omega
    subst p
    have : depth (cap 0 w)=0 := by simp [depth,cap]
    simp only [nativeExtra,this,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) W)

theorem schedule_rate (hq : 0≤time) (hη : 0≤η) (hp : 0<p) (hk : 0<k) (hw : 0<w) :
    (totalFee p k w (cap p w) (depth (cap p w)) (quota q (cap p w) η time):ℝ)
      ≤ 1+4*(tileConstant q time+32)*work p k w η := by
  let u := cap p w
  have U : 1≤(u:ℝ) := by exact_mod_cast (capacity_pos hp hw).1
  have up : 1≤(u:ℝ)^(2+η) := Real.one_le_rpow U (by positivity)
  have nz : 0≤tileConstant q time := by unfold tileConstant;positivity
  have CL : ((quota q u η time:ℕ):ℝ)<tileConstant q time*(u:ℝ)^(2+η)+1 := by
    exact Nat.ceil_lt_add_one (mul_nonneg nz (by positivity))
  have H : (quota q u η time:ℝ)+31≤(tileConstant q time+32)*(u:ℝ)^(2+η) := by
    rw [add_mul]
    linarith only [CL,mul_le_mul_of_nonneg_left up (show (0:ℝ)≤32 by norm_num)]
  have B : (totalFee p k w u (depth u) (quota q u η time):ℝ)≤
      ((quota q u η time:ℝ)+31)*(count p k w:ℝ)+1 := by
    exact_mod_cast (stack_fee (fee:=quota q u η time) hp hw hk)
  have G := product_rate (k:=k) (η:=η) hp hw
  calc
    _ ≤ _ := B
    _ ≤ ((tileConstant q time+32)*(u:ℝ)^(2+η))*(count p k w:ℝ)+1 :=
      add_le_add (mul_le_mul_of_nonneg_right H (by positivity)) le_rfl
    _ = 1+(tileConstant q time+32)*((count p k w:ℝ)*(u:ℝ)^(2+η)) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left G (by positivity : 0≤tileConstant q time+32)
      linarith only [h]

theorem native_rate (hq : 0≤time) (hη : 0≤η) :
    (nativeBudget q p k w η time:ℝ)≤multiplier q time*(1+work p k w η) := by
  have X := startup_rate (p:=p) (w:=w) (k:=k) hη q
  have nz : 0≤work p k w η := by unfold work rectangle;positivity
  have C : 0≤tileConstant q time := by unfold tileConstant; positivity
  have x0 : 0≤(4:ℝ)*(tileConstant q time+32) := by positivity
  have w0 := mul_nonneg x0 nz
  unfold nativeBudget multiplier
  push_cast
  split
  · rename_i h
    have sc := schedule_rate (q:=q) (p:=p) (k:=k) (w:=w) hq hη h.1 h.2.1 h.2.2
    push_cast at X
    nlinarith only [sc,X,nz,w0,x0,mul_nonneg (show (0:ℝ)≤57+4*(Spill.regs.length:ℝ) by positivity) nz]
  · push_cast at X
    nlinarith only [X,nz,w0,x0,mul_nonneg (show (0:ℝ)≤57+4*(Spill.regs.length:ℝ) by positivity) nz]
end
end WMI.Packed.Tile
