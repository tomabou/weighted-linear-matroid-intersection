import WMI.SearchPriceAmbientActual
import WMI.SearchPriceSortWidth
import WMI.SearchPriceModeSetup
import WMI.GXPreflightRun

/-! Physical preparation charge. Sorting the small quotient tapes takes
one pass per ambient word bit (not per rank bit). The resulting r*b
term is paid by the original input width, via `rank_word_width`. -/
namespace WMI.Search.Build.TrialRate
open WMI.RAM WMI.Contract WMI.Cost WMI.PivotCache.Rebase.Register
open WMI.Search WMI.GX.Net.Physical.Book.Link
noncomputable section
variable {r n N b cw nav extra : ℕ} {ρ : ℝ}

def chamberFee (r n b : ℕ) :=
  Preflight.fee r n b + ((37+36*WMI.PivotCache.Seed.cols r n) +
      (ModeInput.setup.length+1+76*(2*WMI.PivotCache.Seed.cols r n)+9*Cuts.total r))+8

def preflightFactor (cw nav : ℕ) : ℝ := 7000+1000*(cw:ℝ)+60*(nav:ℝ)

private theorem bitfee (hr : 0<r) :
    Preflight.Binary.bill (2*r) b≤102*(r*b)+1 := by
  unfold Preflight.Binary.bill Radix.clocks
  apply Nat.add_le_add_right
  calc
    (15+12*2+28*(2*r)+7)*b≤(102*r)*b := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

private theorem pairfee (hr : 0<r) :
    Preflight.Pairs.fee r b≤128*r+102*(r*b) := by
  have g := bitfee (b:=b) hr
  have l := Nat.log2_le_self (5*r+1)
  have z : Preflight.Pairs.init.length=16 := by decide
  unfold Preflight.Pairs.fee Preflight.Pairs.gatherFee
    WMI.GX.Net.Physical.Book.Link.Build.setupFee
  rw [z]
  omega

private theorem chamber_modes (hr : 0<r) (hn : r≤n) :
    (37+36*WMI.PivotCache.Seed.cols r n) +
      (ModeInput.setup.length+1+76*(2*WMI.PivotCache.Seed.cols r n)+9*Cuts.total r)+8≤800*n := by
  have t := Cuts.small hr
  have init : ModeInput.setup.length≤40 := by decide
  simp only [WMI.PivotCache.Seed.cols]
  omega

private theorem cuts_cost (hr : 0<r) (hn : r≤n) :
    Preflight.callFee r (WMI.PivotCache.Seed.cols r n)≤4000*n+4*Cuts.height r := by
  have t := Cuts.small hr
  have w : Cuts.count r≤4*r := (Nat.sub_le _ _).trans t
  have v : Rank.cutTicks (2*WMI.PivotCache.Seed.cols r n)≤480*(2*WMI.PivotCache.Seed.cols r n+1) := by
    exact (show Rank.cutTicks _≤Rank.clocksUsed _ by unfold Rank.cutTicks Rank.clocksUsed;omega).trans
      (Rank.ticks_le _)
  have init : Preflight.setup.length≤100 := by decide
  unfold Preflight.callFee Cuts.work
  simp only [WMI.PivotCache.Seed.cols] at v ⊢
  omega

private theorem table_cost (hr : 0<r) (hn : r≤n) :
    Preflight.Lookup.bill r (WMI.PivotCache.Seed.cols r n)≤
      65*n+42*(Cuts.height r*n) := by
  have e : WMI.GX.Net.Physical.Book.Link.Build.queryFee r=14*Cuts.height r+11 := by
    unfold WMI.GX.Net.Physical.Book.Link.Build.queryFee Cuts.height
    rw [Nat.mul_comm 2 r]
  unfold Preflight.Lookup.bill
  rw [e]
  calc
    _ ≤ (14*Cuts.height r+11+10)*(3*n)+1 := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by unfold WMI.PivotCache.Seed.cols;omega)) _
    _ ≤ _ := by nlinarith

theorem chamber_fee_bound (hr : 0<r) (hn : r≤n) :
    chamberFee r n b≤6000*n+100*(Cuts.height r*n)+204*(r*b) := by
  have mode := chamber_modes hr hn
  have cut := cuts_cost hr hn
  have pair := pairfee (b:=b) hr
  have tab := table_cost hr hn
  have hN : 1≤n := hr.trans_le hn
  have d : Cuts.height r≤Cuts.height r*n := by
    exact Nat.le_mul_of_pos_right _ hN
  unfold chamberFee Preflight.fee Preflight.costOne
  dsimp only
  omega

theorem preflight_rank_clock (hr : 0<r) (hn : r≤n) (bits : b≤wordBits cw n)
    (additional : extra≤(14*Cuts.height r+8)*nav*r) :
    ((chamberFee r n b+extra:ℕ):ℝ)≤preflightFactor cw nav*L r*(n:ℝ) := by
  have ℓ := L_ge r
  have ℓ0 := L_pos r
  have ht : (Cuts.height r:ℝ)≤3*L r := by
    have q := height_rank (r:=r) rfl
    linarith only [q]
  have u : ((r+2).log2:ℝ)+4≤4*L r := by
    unfold L logUnit
    push_cast
    have z : (0:ℝ)≤(r+2).log2 := by positivity
    linarith only [z]
  have wb := rank_word_width hr hn bits
  have w : (r:ℝ)*b≤(cw:ℝ)*((n:ℝ)*(((r+2).log2:ℝ)+4)) := by exact_mod_cast wb
  have v : (r:ℝ)*b≤4*(cw:ℝ)*L r*n := by
    refine w.trans ?_
    have x := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) n))
      (Nat.cast_nonneg (α:=ℝ) cw)
    convert x using 1;ring
  have navB : (extra:ℝ)≤50*(nav:ℝ)*L r*n := by
    refine (show (extra:ℝ)≤(14*(Cuts.height r:ℝ)+8)*nav*r by exact_mod_cast additional).trans ?_
    have a : 14*(Cuts.height r:ℝ)+8≤50*L r := by linarith only [ht,ℓ]
    have B := mul_le_mul (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) nav))
      (show (r:ℝ)≤n by exact_mod_cast hn)
      (Nat.cast_nonneg (α:=ℝ) r) (by positivity : 0≤50*L r*nav)
    convert B using 1;ring
  have core : (chamberFee r n b:ℝ)≤6000*(n:ℝ)+100*((Cuts.height r:ℝ)*n)+204*((r:ℝ)*b) := by
    exact_mod_cast chamber_fee_bound (b:=b) hr hn
  have hScale := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) n)
  have s : (n:ℝ)≤L r*n := le_mul_of_one_le_left (Nat.cast_nonneg _) ℓ
  have C : 0≤((cw:ℝ)*L r*n) := by positivity
  have D : 0≤((nav:ℝ)*L r*n) := by positivity
  unfold preflightFactor
  push_cast
  linarith only [core,navB,v,hScale,s,C,D]

theorem preflight_light (hr : 0<r) (hn : r≤n) (bits : b≤wordBits cw n)
    (hρ : 0≤ρ) (additional : extra≤(14*Cuts.height r+8)*nav*r) :
    ((chamberFee r n b+extra:ℕ):ℝ)≤preflightFactor cw nav*L r^3*light r n ρ := by
  have ℓ := L_ge r
  have ℓ0 := L_pos r
  have b : L r≤L r^3 := by
    rw [show L r^3=L r*(L r)^2 by ring]
    exact le_mul_of_one_le_right ℓ0.le (one_le_pow₀ ℓ)
  have z : (n:ℝ)≤light r n ρ := by unfold light;exact le_add_of_nonneg_right (by positivity)
  refine (preflight_rank_clock hr hn bits additional).trans ?_
  have F : 0≤preflightFactor cw nav := by unfold preflightFactor;positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left b F) z (Nat.cast_nonneg _) (by positivity)

/-- The actual measured preflight can use any smaller clock; the native
navigation allowance accounts for at most four times the rank many
internal frames, including skipped/padded separators. -/
theorem preflight_native {ticks nodes perNode : ℕ} (hr : 0<r) (hn : r≤n)
    (bits : b≤wordBits cw n) (hρ : 0≤ρ)
    (tn : ticks≤chamberFee r n b+(14*Cuts.height r+8+perNode)*nodes)
    (count : nodes≤4*r) :
    (ticks:ℝ)≤preflightFactor cw (4*(perNode+1))*L r^3*light r n ρ := by
  have a : 14*Cuts.height r+8+perNode≤(14*Cuts.height r+8)*(perNode+1) := by nlinarith
  have B := Nat.mul_le_mul a count
  rw [show (14*Cuts.height r+8)*(perNode+1)*(4*r)=
    (14*Cuts.height r+8)*(4*(perNode+1))*r by ring] at B
  exact (show (ticks:ℝ)≤((chamberFee r n b+(14*Cuts.height r+8+perNode)*nodes:ℕ):ℝ)
    by exact_mod_cast tn).trans (preflight_light hr hn bits hρ B)

end
end WMI.Search.Build.TrialRate
