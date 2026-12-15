import WMI.SearchTreePanels

/-! Find the unique internal frame of a separator by arithmetic descent
in the dyadic physical schedule. -/
namespace WMI.Search.Build.Nav
variable {b : ℕ} {G : Grid b} {d h j p i : ℕ}

structure Address where
  halves : ℕ
  low : ℕ
  start : ℕ
  deriving DecidableEq

def pick (G : Grid b) (i : ℕ) : ℕ → ℕ → ℕ → Option Address
  | 0,_,_ => none
  | h+1,j,p =>
    let mid := j+2^h
    if i=mid then some ⟨h,j,p⟩ else
      if i < mid then pick G i h j (p+delta G h+G.step+G.step+G.step)
      else pick G i h mid (p+G.step)

theorem lookup_from (loc : PlaceAt G d h j p) (low : j < i) (high : i < j+2^h) :
    pick G i G.height 0 d=pick G i h j p := by
  induction loc with
  | root => rfl
  | @hi h j p loc ih =>
    have k : i < j+2^(h+1) := by simpa only [Nat.pow_succ,Nat.mul_two,Nat.add_assoc] using high
    rw [ih (by have P := Nat.two_pow_pos h;omega) k]
    simp only [pick]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  | @lo h j p loc ih =>
    have k : i < j+2^(h+1) := by rw [Nat.pow_succ];have P := Nat.two_pow_pos h;omega
    rw [ih low k]
    simp only [pick]
    rw [ite_eq_right (by omega),ite_eq_left high]

theorem midpoint_at (loc : PlaceAt G d (h+1) j p) :
    pick G (j+2^h) G.height 0 d=some ⟨h,j,p⟩ := by
  have a : j < j+2^h := by have := Nat.two_pow_pos h;omega
  have Z : j+2^h < j+2^(h+1) := by rw [Nat.pow_succ];have P := Nat.two_pow_pos h;omega
  rw [lookup_from loc a Z]
  simp [pick]

theorem midpoint_unique {h' j' p' : ℕ} (A : PlaceAt G d (h+1) j p)
    (B : PlaceAt G d (h'+1) j' p') (same : j+2^h=j'+2^h') :
    h=h' ∧ j=j' ∧ p=p' := by
  have H := midpoint_at A
  rw [same,midpoint_at B] at H
  have E := Option.some.inj H.symm
  exact ⟨congrArg Address.halves E,congrArg Address.low E,congrArg Address.start E⟩

theorem pick_exists (loc : PlaceAt G d h j p) (low : j < i) (high : i < j+2^h) :
    ∃ H J P, PlaceAt G d (H+1) J P ∧ i=J+2^H ∧ pick G i h j p=some ⟨H,J,P⟩ := by
  induction h generalizing j p with
  | zero => simp at high;omega
  | succ h ih =>
    by_cases same : i=j+2^h
    · exact ⟨h,j,p,loc,same,by simp [pick,same]⟩
    · by_cases turn : i < j+2^h
      · obtain ⟨H,J,P,L,I,Y⟩ := ih loc.lo low turn
        exact ⟨H,J,P,L,I,by simpa [pick,same,turn] using Y⟩
      · have H : i < j+2^h+2^h := by simpa only [Nat.pow_succ,Nat.mul_two,Nat.add_assoc] using high
        obtain ⟨H,J,P,L,I,Y⟩ := ih loc.hi (by omega) H
        exact ⟨H,J,P,L,I,by simpa [pick,same,turn] using Y⟩

theorem delta_eq (G : Grid b) (h : ℕ) : delta G h=(6*2^h-4)*G.step := by
  unfold delta span
  congr 1
  have P := Nat.two_pow_pos h
  omega

theorem left_eq (G : Grid b) (p h : ℕ) :
    leftBase G p h=p+(6*2^h-2)*G.step := by
  rw [leftBase,delta_eq,show 6*2^h-2=(6*2^h-4)+2 by have := Nat.two_pow_pos h;omega,Nat.add_mul]
  omega

theorem lower_eq (G : Grid b) (p h : ℕ) :
    p+delta G h+G.step+G.step+G.step=p+(6*2^h-1)*G.step := by
  rw [delta_eq,show 6*2^h-1=(6*2^h-4)+3 by have := Nat.two_pow_pos h;omega,Nat.add_mul]
  omega

def whereAt (G : Grid b) (d i : ℕ) := pick G i G.height 0 d

def lineAt (G : Grid b) (d i : ℕ) : ℕ :=
  match whereAt G d i with
  | none => d
  | some x => leftBase G x.start x.halves

theorem lineAt_of (A : PlaceAt G d (h+1) j p) :
    lineAt G d (j+2^h)=leftBase G p h := by
  unfold lineAt whereAt
  rw [midpoint_at A]

end WMI.Search.Build.Nav
