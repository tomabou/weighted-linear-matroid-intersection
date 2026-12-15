import WMI.SearchRebaseRun
import WMI.SearchTreeResident

/-!
# Uniform workspace sizing and actual retry tariff

A grid changes with the current cap only by affine relocation. The
charge recursively follows exactly the two clipped projections used
by the program. This mathematical function is never read by the RAM.
-/
namespace WMI.Search.Build.Rebase
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m z x y : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {ss : List Seed} {J : Trials.Job} {origin : State b}
variable {R : ℕ → ℕ → ℕ}

structure Map (b : ℕ) extends Atlas where
  cut : ℕ → ℕ
  twin : ℕ → ℕ → Dual.Twin b
  docs : ℕ → ℕ → ℕ

variable {D : Map b}

def Map.grid (D : Map b) (base h : ℕ) : Grid b :=
  ⟨D.height,D.step,D.offset,D.n,D.atoms,D.ranks,base+D.stride*h,D.cut,D.twin (D.stride*h)⟩
def Map.pc (D : Map b) (base h : ℕ) := base+D.stride*h+D.count
def Map.start (D : Map b) (base h : ℕ) := D.pc base h+D.dist
def Map.extent (D : Map b) := D.count+D.dist+span D.height*D.step+D.step

def Map.tariff (D : Map b) (base r n : ℕ) (g : Frozen) (ss : List Seed)
    (left right : Cmd) (h : ℕ) :=
  let X := D.grid base h
  48+11*D.count+X.fee+charge (Dual.bus b left right Trials.shield)
    (X.tree (D.start base h)) g ss (normal r n h)

def Map.job (D : Map b) (addr base queue r n top : ℕ) (g : Frozen) (ss : List Seed)
    (left right : Cmd) : Trials.Job :=
  ⟨r,n,top,addr,base,queue,fun h => base+D.stride*h,
    fun h => base+D.stride*h+D.extent,D.tariff base r n g ss left right⟩

structure Fits (D : Map b) (J : Trials.Job) (U : ℕ) : Prop where
  bits : 1<b
  span : 6*2^D.height<2^b
  depth : 8*Build.span D.height+2≤D.dist
  pad : 2*2^D.height≤D.count
  stride : D.extent+2*U≤D.stride
  gap : 12*U+8*D.n+D.offset+2 ≤ D.step
  lease : J.queue<2^b
  order : ∀ h, J.beginAt h=J.base+D.stride*h
  last : J.base+D.stride*(J.r+1)≤J.queue
  image : ∀ δ, ∀ i < 2^D.height, D.docs δ (2*i)=D.cut i ∧
    D.docs δ (2*i+1)=(D.twin δ i).addr

variable {U addr base top : ℕ}

theorem out (D : Map b) (base h : ℕ) :
    (D.grid base h).out (D.start base h)=base+D.stride*h+D.extent := by
  unfold Grid.out atEnd Map.grid Map.start Map.pc Map.extent
  simp only
  omega

theorem Fits.high (size : Fits D J U) (le : h≤J.r) :
    J.beginAt h+D.extent+2*U≤J.queue := by
  apply LE.le.trans _ size.last
  rw [size.order]
  have low := Nat.mul_le_mul_left D.stride le
  have up := size.stride
  rw [Nat.mul_succ]
  omega

theorem Fits.apart (size : Fits D J U) (le : h<J.r) (pos : 0<h) :
    J.beginAt h+D.extent+2*U≤boundary J h := by
  unfold boundary
  rw [size.order,size.order]
  have low := Nat.mul_le_mul_left D.stride (show h+1≤min (2*h) J.r by omega)
  have up := size.stride
  rw [Nat.mul_succ] at low
  omega

theorem aims (fit : Fits D J U) (le : h≤J.r)
    (pins : Pins t D.toAtlas p ss.length (J.beginAt h))
    (wrote : Written t (J.beginAt h) D.count (D.stride*h) D.docs) :
    Source (D.grid J.base h) t (D.start J.base h) (D.pc J.base h) := by
  have lim := (fit.high le).trans_lt fit.lease
  have gap := fit.gap
  have cnt := fit.pad
  have tall := fit.depth
  rw [fit.order] at lim pins wrote
  refine ⟨pins.step,pins.offset,pins.marks,pins.atoms,pins.ranks,pins.geometry,
    pins.total,pins.pos,pins.out,fit.bits,fit.span,by exact show 8*D.n≤D.step by omega,
    ?_,?_,?_,?_⟩
  · exact Nat.add_le_add_left cnt _
  · intro i hi
    change i < 2^D.height at hi
    obtain ⟨e₁,e₂⟩ := fit.image (D.stride*h) i hi
    refine ⟨(wrote _ (show 2*i<D.count by omega)).trans (congrArg _ e₁),?_⟩
    change t.mem (word b (J.base+D.stride*h+2*i+1))=_
    rw [Nat.add_assoc (J.base+D.stride*h)]
    exact (wrote _ (show 2*i+1<D.count by omega)).trans (congrArg _ e₂)
  · change D.pc J.base h+8*span D.height+2≤D.pc J.base h+D.dist
    omega
  · change (D.grid J.base h).out (D.start J.base h)<2^b
    rw [out]
    omega

end WMI.Search.Build.Rebase
