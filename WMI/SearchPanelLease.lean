import WMI.SearchTreeLoader
import WMI.SearchNumericTiledKernel
import WMI.SearchTallTiled

/-! One static disjoint lease for each side of a recursive crossing.
The surviving selector table and target/price metadata remain below the
fixed frontier; operand, transpose, result and Boolean scans have distinct
slabs. The same descriptor works for every legal chronological row list. -/
namespace WMI.Search.Build.PanelLease
open WMI.RAM WMI.Packed WMI.Search.Splice WMI.GX.Net.Lane
open WMI.Search.Nested.Dispatch WMI.Search.Gather WMI.Search.Gather.Numeric
open WMI.PivotCache.Seed
variable {b q r n N g line iota sources targets records a w H : ℕ}
variable {K : Type} [Field K] {enc : K ≃ Fin q}

def slab (N g : ℕ) := (N+2)^g
def extent (N g : ℕ) := (N+2)^(g+3)
def pos (line N g j : ℕ) := line+j*slab N g
def finish (line N g : ℕ) := line+extent N g

def metadata (line N g sources targets : ℕ) : Meta :=
  ⟨line,0,pos line N g 1,sources,targets⟩

def site (line N g iota start L : ℕ) : Site :=
  ⟨start%L,pos line N g 4,pos line N g 3,pos line N g 2,1,iota,pos line N g 7,pos line N g 5⟩

def panel (enc : K ≃ Fin q) (slots : Slots b) (line N g r records : ℕ)
    (loadCost : ℕ→ℕ→ℕ) : Panel b :=
  ⟨0,0,slots,pos line N g 9,pos line N g 10,records,(b-1).log2,
    pos line N g 7+(enc 0).val,q,pos line N g 8,planes r,loadCost⟩

theorem pos_separate (h : 0<N) : pos line N g 12≤finish line N g := by
  unfold pos finish slab extent
  rw [pow_add]
  have Q : 12≤(N+2)^3 := (by decide : 12≤3^3).trans (Nat.pow_le_pow_left (by omega) _)
  exact Nat.add_le_add_left (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right ((N+2)^g) Q) _

theorem scale (h : 1<b) : WMI.Search.Cross.Scale b (b-1).log2 := by
  have lo := Nat.log2_self_le (by omega : b-1≠0)
  have hi := Nat.lt_log2_self (n:=b-1)
  rw [pow_succ] at hi
  exact ⟨h, by omega, by omega⟩

/-- These arithmetic obligations follow from a single polynomial box;
none describes a future list of row indices or a future numeric result. -/
structure Sizes (b q N g : ℕ) : Prop where
  body : 32*(q+1)*(N+2)^3≤slab N g
  width : b≤N
  field : 0<q
  nontriv : 1<b

theorem Sizes.of (f : 0<q) (width : b≤N) (nontriv : 1<b) (gOk : q+8≤g) :
    Sizes b q N g := by
  have q' : q+1≤(N+2)^q := (Nat.lt_two_pow_self (n:=q)).trans_le (Nat.pow_le_pow_left (by omega : 2≤N+2) _)
  have a' : 32≤(N+2)^5 := (by decide : 32≤2^5).trans (Nat.pow_le_pow_left (by omega) _)
  refine ⟨?_,width,f,nontriv⟩
  calc
    _ ≤ (N+2)^5*(N+2)^q*(N+2)^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul a' q')
    _ = (N+2)^(q+8) := by rw [←pow_add,←pow_add]; congr 1;omega
    _ ≤ slab N g := Nat.pow_le_pow_right (by omega) gOk

theorem Sizes.nonempty (S : Sizes b q N g) : 0<N := by have := S.nontriv;have := S.width;omega

theorem Sizes.block (S : Sizes b q N g) {k i j : ℕ}
    (hk : k≤32*(q+1)) (hi : i≤N+2) (hj : j≤N+2) :
    k*i*j≤slab N g := by
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul hk hi) hj)
  have H := Nat.mul_le_mul_left (32*(q+1)) (show (N+2)*(N+2)≤(N+2)^3 by
    rw [show 3=2+1 by decide,pow_succ,pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega))
  rw [Nat.mul_assoc] at H ⊢
  simpa only [Nat.mul_assoc] using H.trans S.body

theorem Sizes.small (S : Sizes b q N g) : N+q+16≤slab N g := by
  have h₀ : N+2≤slab N g := by
    have h := S.block (k:=1) (i:=N+2) (j:=1) (by omega) le_rfl (by omega)
    simpa using h
  have h₁ : 32*(q+1)≤slab N g := by
    have h := S.block (k:=32*(q+1)) (i:=1) (j:=1) le_rfl (by omega) (by omega)
    simpa using h
  have h₂ : 32*(q+1)*(N+2)≤slab N g := by
    have h := S.block (k:=32*(q+1)) (i:=N+2) (j:=1) le_rfl le_rfl (by omega)
    simpa using h
  have H := Nat.mul_le_mul (show 2≤32*(q+1) by omega) (show N+2≤N+2 by rfl)
  have I := Nat.mul_le_mul (show 32*(q+1)≤32*(q+1) by rfl) (show 2≤N+2 by omega)
  rw [Nat.mul_comm _ 2] at I
  omega

theorem le_planes (r : ℕ) : planes r≤10*r+6 := by
  unfold planes
  
  
  have t : (5*r+1).log2≤5*r+1 := Nat.log2_le_self _
  omega

variable {slots : Slots b} {cost : ℕ→ℕ→ℕ}

theorem limits (S : Sizes b q N g) (hr : r≤N) (ha : a≤N) (hw : slots.k≤N)
    (hi : finish line N g<2^b) :
    Limits (panel enc slots line N g r records cost) a (finish line N g) := by
  have sp := pos_separate (line:=line) (g:=g) S.nonempty
  have sb := S.small
  have ap : a*slots.k≤slab N g := by
    simpa only [Nat.one_mul] using S.block (k:=1) (i:=a) (j:=slots.k) (by omega) (by omega) (by omega)
  have ap' : slots.k*a≤slab N g := by rwa [Nat.mul_comm]
  have bpack : a*slots.k+slots.k*b≤2*slab N g := by
    have e := S.block (k:=1) (i:=slots.k) (j:=b) (by omega) (by omega) (by have := S.width;omega)
    simp only [Nat.one_mul] at e
    omega
  have total : (slots.k*a)*q+q≤slab N g := by
    have D := S.block (k:=q) (i:=slots.k+1) (j:=a+1) (by omega) (by omega) (by omega)
    rw [show q*(slots.k+1)*(a+1)=(slots.k*a)*q+q+q*slots.k+q*a by ring] at D
    omega
  have fancy : (slots.k*a)*(1+2*planes r)≤slab N g := by
    -- The filter uses at most O(r) planes; the same polynomial upper
    -- estimate is safe even at b >> r and arbitrary dirty scratch.
    have pl := le_planes r
    have h := S.body
    let W := N+2
    have ex : slots.k*a*(1+2*planes r)≤W*W*(32*(q+1)*W) := by
      apply Nat.mul_le_mul (Nat.mul_le_mul (by unfold W;omega) (by unfold W;omega))
      have J := Nat.mul_le_mul_right W (show (32:ℕ)≤32*(q+1) by omega)
      unfold W at *
      omega
    refine ex.trans ?_
    convert h using 1
    unfold W
    ring
  have pp := le_planes r
  have bound : planes r≤slab N g := by
    have D := S.block (k:=32) (i:=N+2) (j:=1) (by omega) le_rfl (by omega)
    simp only [Nat.mul_one] at D
    omega
  have Q := (enc 0).isLt
  have Sw := scale S.nontriv
  refine ⟨?_,?_,hi,Sw,?_,?_,?_,?_,?_⟩
  all_goals dsimp [panel,pos,slab] at *
  all_goals omega

variable {E F₀ F₁ : Type} [DecidableEq E] [DecidableEq K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁} {A : WMI.GX.Net.Priority.Stage c F₀ F₁}
variable {lo k cap addr h before amount : ℕ} {side : Bool}

theorem allocation (S : Sizes b q N g) (hr : r≤N) (hc : cap≤N) (hw : slots.k≤N)
    (order : slots.cols=Build.targets A side lo k)
    (ds : sources+Numeric.degree r n side*planes r≤h)
    (dt : targets+slots.k*(1+planes r)≤h) (rr : records+2*(slots.k*slots.L)≤h)
    (hdr : addr+beginAt side+48≤h) (low : h≤line) (hi : finish line N g<2^b) :
    Allocation A enc (metadata line N g sources targets) (panel enc slots line N g r records cost)
      side lo k (pos line N g 7) addr h (finish line N g) n cap := by
  have U := S.small
  have F := pos_separate (line:=line) (g:=g) S.nonempty
  have sq := S.block (k:=q) (i:=slots.k) (j:=cap) (by omega) (by omega) (by omega)
  rw [Nat.mul_assoc q slots.k cap,Nat.mul_comm q (slots.k*cap),
    show slots.k*cap*q=slots.k*(cap*q) by ring] at sq
  refine ⟨order,rfl,rfl,rfl,limits S hr hc hw hi,⟨hdr,low,?_,?_,?_⟩,?_,ds,dt,rr⟩
  all_goals dsimp [metadata,panel,pos,slab] at *
  all_goals omega

end WMI.Search.Build.PanelLease
