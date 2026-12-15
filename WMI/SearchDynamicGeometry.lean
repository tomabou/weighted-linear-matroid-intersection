import WMI.SearchDynamicLaunch
import WMI.SearchPanelLease
import WMI.SearchCanonicalCuts

/-! Static shape of one genuinely dynamic trial slab. The whole
ranks/atom directory and numerical work area are relocated by the
current cap; no cut or price record is read from an old slab. -/
namespace WMI.Search.Build.Rebase.DynamicLayout
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.Recursive
open WMI.GX.Net.Lane WMI.PivotCache.Seed
variable {b r n N g base queue U h : ℕ}

def headerDelta (r C : ℕ) := 110*C+(C+r)*planes r
def headerStride (r C b : ℕ) := 105+2*(2*(C+b)+C*(planes r+1))
def count (r C b : ℕ) := headerDelta r C+headerStride r C b*Cuts.total r+200
def dist (r : ℕ) := 8*Build.span (Cuts.height r)+16
def mass (r C : ℕ) := (32*C+1)*Cuts.total r
def offset (N g : ℕ) := 2*PanelLease.extent N g
def step (r C b N g : ℕ) := 12*mass r C+8*C+4*C*b+offset N g+2
def extent (r C b N g : ℕ) :=
  count r C b+dist r+(Build.span (Cuts.height r)+1)*step r C b N g
def stride (r C b N g : ℕ) := extent r C b N g+2*mass r C+8

def directory (keys : ℕ→ℕ) (twins : ℕ→ℕ→Dual.Twin b) (δ i : ℕ) :=
  if i%2=0 then keys (i/2) else (twins δ (i/2)).addr

def atlas (r C b N g base : ℕ) : Atlas :=
  ⟨step r C b N g,offset N g,C,base+30*C,base+62*C,
    Cuts.height r,stride r C b N g,0,count r C b,dist r⟩

def physical (r C N g base : ℕ) (keys : ℕ→ℕ) (twins : ℕ→ℕ→Dual.Twin b) : Map b :=
  ⟨atlas r C b N g base,keys,twins,directory keys twins⟩

theorem extent_eq (r C N g base : ℕ) (keys : ℕ→ℕ) (twins : ℕ→ℕ→Dual.Twin b) :
    (physical r C N g base keys twins).extent=extent r C b N g := by
  unfold physical atlas Map.extent extent
  dsimp
  ring

theorem header_in (r C b base h i : ℕ) (room : i<Cuts.total r) :
    base+h+headerDelta r C+i*headerStride r C b+headerStride r C b+200≤base+h+count r C b := by
  unfold count
  have a := Nat.mul_le_mul_left (headerStride r C b) (Nat.succ_le_of_lt room)
  rw [Nat.mul_succ] at a
  nlinarith only [a]

theorem fits (keys : ℕ→ℕ) (twins : ℕ→ℕ→Dual.Twin b) {C : ℕ} {J : Trials.Job}
    (bits : 1<b)
    (order : ∀ h, J.beginAt h=J.base+stride r C b N g*h)
    (last : J.base+stride r C b N g*(J.r+1)≤J.queue)
    (width : J.queue<2^b) :
    Fits (physical r C N g base keys twins) J (mass r C) := by
  have hs : 105≤headerStride r C b := by unfold headerStride;omega
  have a : 6*Cuts.total r≤count r C b := by
    have h := Nat.mul_le_mul_right (Cuts.total r) (show 6≤headerStride r C b by omega)
    unfold count at *
    omega
  have c : count r C b≤stride r C b N g := by unfold stride extent;omega
  have d : stride r C b N g≤J.queue :=
    (Nat.le_mul_of_pos_right _ (by omega : 0<J.r+1)).trans
      ((Nat.le_add_left _ _).trans last)
  refine ⟨bits,a.trans_lt (c.trans_lt (d.trans_lt width)),?_,?_,?_,?_,width,order,last,?_⟩
  · change 8*Build.span (Cuts.height r)+2≤dist r
    unfold dist
    omega
  · change 2*Cuts.total r≤count r C b
    omega
  · rw [extent_eq]
    change extent r C b N g+2*mass r C≤stride r C b N g
    unfold stride
    omega
  · change 12*mass r C+8*C+offset N g+2≤step r C b N g
    unfold step
    omega
  · intro δ i _
    have ii : (2*i)/2=i := by omega
    have ij : (2*i+1)/2=i := by omega
    have h₀ : (2*i)%2=0 := by omega
    have h₁ : (2*i+1)%2≠0 := by omega
    exact ⟨by simp [physical,directory,h₀,ii],
      by simp [physical,directory,ij]⟩

theorem mobile_addr (keys : ℕ→ℕ) (twins : ℕ→ℕ→Dual.Twin b) {C i : ℕ}
    (adr : ∀ δ j, (twins δ j).addr=base+δ+headerDelta r C+j*headerStride r C b) :
    (((physical r C N g base keys twins).mobile base h).twin i).addr =
      base+stride r C b N g*h+headerDelta r C+i*headerStride r C b := adr _ _

theorem mobile_start (keys : ℕ→ℕ) (twins : ℕ→ℕ→Dual.Twin b) {C : ℕ} :
    (physical r C N g base keys twins).start base h =
      base+stride r C b N g*h+count r C b+dist r := rfl

theorem mobile_pc (keys : ℕ→ℕ) (twins : ℕ→ℕ→Dual.Twin b) {C : ℕ} :
    (physical r C N g base keys twins).pc base h=base+stride r C b N g*h+count r C b := rfl

theorem mobile_atoms (keys : ℕ→ℕ) (twins : ℕ→ℕ→Dual.Twin b) {C : ℕ} :
    ((physical r C N g base keys twins).mobile base h).atoms=base+stride r C b N g*h+30*C := by
  unfold physical atlas Rebase.Map.mobile Rebase.Map.grid
  dsimp
  omega

theorem mobile_ranks (keys : ℕ→ℕ) (twins : ℕ→ℕ→Dual.Twin b) {C : ℕ} :
    ((physical r C N g base keys twins).mobile base h).ranks=base+stride r C b N g*h+62*C := by
  unfold physical atlas Rebase.Map.mobile Rebase.Map.grid
  dsimp
  omega

end WMI.Search.Build.Rebase.DynamicLayout

