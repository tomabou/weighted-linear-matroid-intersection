import WMI.SearchNavSweep
import WMI.SearchStripeEmit
import WMI.PackedRows

/-! Summed cost of the exact header sweep. At each depth the physical
spans are disjoint; the endpoint functions may include arbitrary
retired slots and repeated separator cut ranks. -/
namespace WMI.Search.Build.Nav.Sweep
open WMI.Search.Stripe
variable {b : ℕ} {G : Grid b} {d h j p : ℕ}

theorem bill_append (f : ℕ→ℕ) (i k n : ℕ) :
    bill f i (k+n)=bill f i k+bill f (i+k) n := by
  induction k generalizing i with
  | zero => simp [bill]
  | succ k ih =>
    rw [show k+1+n=k+n+1 by omega,bill,bill,ih,
      show i+1+k=i+(k+1) by omega]
    omega

theorem bill_compare (f g : ℕ→ℕ) (H : ∀ i, f i≤g i) (i k : ℕ) :
    bill f i k≤bill g i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [bill]
    exact Nat.add_le_add (H i) (ih _)

theorem bill_linear (a v : ℕ) (f g : ℕ→ℕ) (i k : ℕ) :
    bill (fun x => a+v*(f x+g x)) i k=a*k+v*(bill f i k+bill g i k) := by
  induction k generalizing i with
  | zero => simp [bill]
  | succ k ih => simp only [bill,ih];ring

def extent (G : Grid b) (d : ℕ) (first : ℕ→ℕ) (i : ℕ) : ℕ :=
  match whereAt G d i with
  | none => 0
  | some A => first (G.cut A.low)-first (G.cut i)

theorem extent_at (loc : PlaceAt G d (h+1) j p) (first : ℕ→ℕ) :
    extent G d first (j+2^h)=first (G.cut j)-first (G.cut (j+2^h)) := by
  unfold extent whereAt
  rw [midpoint_at loc]

theorem bill_extent (loc : PlaceAt G d h j p) (ordered : Monotone G.cut)
    (first : ℕ→ℕ) (anti : Antitone first) :
    bill (extent G d first) (j+1) (2^h-1) ≤
      h*(first (G.cut j)-first (G.cut (j+2^h))) := by
  induction h generalizing j p with
  | zero => simp [bill]
  | succ h ih =>
    let F := extent G d first
    let mid := j+2^h
    let high := j+2^(h+1)
    have H := Nat.two_pow_pos h
    have E : 2^(h+1)-1=(2^h-1)+((2^h-1)+1) := by rw [Nat.pow_succ];omega
    have top : j+2^h+2^h=high := by unfold high;rw [Nat.pow_succ];omega
    have low : first (G.cut mid) ≤ first (G.cut j) :=
      anti (ordered (Nat.le_add_right _ _))
    have lo : mid≤high := by unfold mid high;rw [Nat.pow_succ];omega
    have hi : first (G.cut high)≤first (G.cut mid) := anti (ordered lo)
    have left := ih loc.lo
    have right := ih loc.hi
    change bill F (j+1) (2^h-1) ≤ _ at left
    change bill F (mid+1) (2^h-1) ≤ _ at right
    rw [top] at right
    have W : (first (G.cut j)-first (G.cut mid))+(first (G.cut mid)-first (G.cut high))=
        first (G.cut j)-first (G.cut high) := by omega
    have prod : h*(first (G.cut j)-first (G.cut mid))+
        h*(first (G.cut mid)-first (G.cut high))=h*(first (G.cut j)-first (G.cut high)) := by
      rw [←Nat.mul_add,W]
    have center : F mid=first (G.cut j)-first (G.cut mid) := extent_at loc first
    change bill F (j+1) (2^(h+1)-1)≤(h+1)*_
    rw [E,bill_append,show j+1+(2^h-1)=mid by unfold mid;omega,bill,center,Nat.succ_mul]
    change bill F (j+1) (2^h-1)+(first (G.cut j)-first (G.cut mid)+
      bill F (mid+1) (2^h-1)) ≤ h*(first (G.cut j)-first (G.cut high))+
      (first (G.cut j)-first (G.cut high))
    change bill F (j+1) (2^h-1) ≤ h*(first (G.cut j)-first (G.cut mid)) at left
    change bill F (mid+1) (2^h-1) ≤ h*(first (G.cut mid)-first (G.cut high)) at right
    omega

def stripeFee (G : Grid b) (d T w L : ℕ) (first : Bool → ℕ→ℕ) (i : ℕ) : ℕ :=
  let x := extent G d (first false) i
  let y := extent G d (first true) i
  T+Stripe.cost w x (WMI.Packed.Rows.parts x L)+Stripe.cost w y (WMI.Packed.Rows.parts y L)

theorem stripe_fee_bound (G : Grid b) (d T w L : ℕ) (first : Bool→ℕ→ℕ)
    (ordered : Monotone G.cut) (anti : ∀ side, Antitone (first side)) (lanes : 0<L) :
    bill (stripeFee G d T w L first) 1 (2^G.height-1) ≤
      (T+2)*(2^G.height-1) + (14*(w+1)+34)*
        (G.height*((first false (G.cut 0)-first false (G.cut (2^G.height)))+
                    (first true (G.cut 0)-first true (G.cut (2^G.height))))) := by
  let F := fun s => extent G d (first s)
  let B := 14*(w+1)+34
  have one (y : ℕ) : Stripe.cost w y (WMI.Packed.Rows.parts y L)≤B*y+1 := by
    have P := WMI.Packed.Rows.parts_le (n:=y) lanes
    unfold Stripe.cost B
    nlinarith
  have Hcap (i : ℕ) : stripeFee G d T w L first i≤T+2+B*(F false i+F true i) := by
    have A := one (F false i)
    have C := one (F true i)
    change T+Stripe.cost w (F false i) (WMI.Packed.Rows.parts (F false i) L)+
      Stripe.cost w (F true i) (WMI.Packed.Rows.parts (F true i) L)≤_
    rw [Nat.mul_add]
    omega
  have cap := bill_compare _ _ Hcap 1 (2^G.height-1)
  refine cap.trans ?_
  rw [bill_linear]
  have Lcap := bill_extent (PlaceAt.root : PlaceAt G d G.height 0 d) ordered (first false) (anti false)
  have Rcap := bill_extent (PlaceAt.root : PlaceAt G d G.height 0 d) ordered (first true) (anti true)
  simp only [Nat.zero_add] at Lcap Rcap
  have M := Nat.add_le_add Lcap Rcap
  rw [←Nat.mul_add] at M
  exact Nat.add_le_add_left (Nat.mul_le_mul_left B M) _

end WMI.Search.Build.Nav.Sweep
