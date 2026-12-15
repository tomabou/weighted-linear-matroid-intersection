import WMI.GXBookSpace
import WMI.PivotTwinCounter

/-! Fixed geometry for the native GX distance/search support. The tail
of the active-mask interval is the first word of this rack. All four
compact decks, both coefficient-mask lanes, both support tables, and
the four physical distance arenas have explicit disjoint intervals. -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Rack
open WMI.RAM WMI.GX.Net.Lane WMI.GX.Net.Lane.Stream
open WMI.PivotCache.Twin (Engines)
variable {F : Type} [Field F] {q b r N g h : ℕ} {e : F ≃ Fin q} {η : ℝ}

structure Layout where
  n : ℕ
  r : ℕ
  b : ℕ
  q : ℕ
  start : ℕ

namespace Layout
variable (T : Layout)

def coordinates := T.start
def dictionary := T.coordinates+8*(T.n+T.r)
def deckBase := T.dictionary+2*T.r
def deck (a : Bank) := T.deckBase+(if a.1 then 10*(T.r+T.n) else 0)+
  (if a.2 then 10*T.r else 0)
def deckEnd (a : Bank) := T.deck a+10*extent T.n T.r a
def maskBase := T.deckBase+20*(T.r+T.n)
def maskWords (x : Bool) := packets (if x then T.r else T.n) T.b * planes T.r
def mask (x : Bool) := T.maskBase + if x then T.maskWords false else 0
def maskEnd (x : Bool) := T.mask x+T.maskWords x
def supportBase := T.maskBase+T.maskWords false+T.maskWords true
def stride (x : Bool) := packets (if x then T.r else T.n) T.b*T.q
def supportWords (x : Bool) := (if x then T.n else T.r)*T.stride x+T.q+1
def support (x : Bool) := T.supportBase + if x then T.supportWords false else 0
def supportEnd (x : Bool) := T.support x+T.supportWords x
def base := T.supportBase+T.supportWords false+T.supportWords true+1
def time := T.base+4*width T.n T.r T.b
def limit := T.time+planes T.r+4*(3*(T.n+T.r)+2)
def stop := T.limit+10*(T.n+T.r)+2

theorem deck_order {a c : Bank} (ord : number a<number c) : T.deckEnd a≤T.deck c := by
  rcases a with ⟨a,i⟩
  rcases c with ⟨c,j⟩
  cases a <;> cases i <;> cases c <;> cases j <;>
    simp [number,deckEnd,deck,extent] at ord ⊢ <;> omega

theorem deck_low (a : Bank) : T.deckBase≤T.deck a := by
  unfold deck
  omega

theorem deck_high (a : Bank) : T.deckEnd a≤T.maskBase := by
  rcases a with ⟨a,i⟩
  cases a <;> cases i <;> simp [deckEnd,deck,extent,maskBase] <;> omega

theorem masks : T.maskEnd false=T.mask true := by simp [maskEnd,mask]
theorem mask_high (x : Bool) : T.maskEnd x≤T.supportBase := by
  cases x <;> simp [maskEnd,mask,supportBase]

theorem supports : T.supportEnd false=T.support true := by simp [supportEnd,support]
theorem support_high (x : Bool) : T.supportEnd x<T.base := by
  cases x <;> simp [supportEnd,support,base]

theorem mask_strict (x : Bool) : T.maskEnd x<T.base := by
  have p := mask_high T x
  unfold base
  omega

theorem later_fit (f : T.stop<2^T.b) : T.limit+10*(T.n+T.r)+2<2^T.b := f

def toSpace (T : Layout) (hb : 0<T.b) (f : T.stop<2^T.b) : Space T.n T.r T.b where
  base := T.base
  positive := hb
  capacity := by
    change T.time<2^T.b
    unfold stop limit at f
    omega

theorem Book_limit {E K : Type} (B : Book E K T.r T.b)
    (hl : B.labels.length=T.n) (eq : B.space.base=T.base) : B.limit=T.limit := by
  simp only [Book.limit,Book.time,Book.room,hl,eq,limit,time]

private theorem packets_le (x : ℕ) {b : ℕ} (hb : 0<b) : packets x b≤x :=
  Packed.Rows.parts_le hb

private theorem plane_le {A r : ℕ} (hr : r≤A) (hA : 1≤A) : planes r≤16*A := by
  have h := Nat.log2_le_self (5*r+1)
  unfold planes at *
  omega

private theorem width_le {A n r b : ℕ} (ha : 1≤A) (hn : n≤2*A) (hr : r≤A)
    (hb : 0<b) : width n r b≤300*(A*A) := by
  have t := plane_le hr ha
  have na := (packets_le n hb).trans hn
  have ra := (packets_le r hb).trans (hr.trans (show A≤2*A by omega))
  have aw : A≤A*A := by simpa using Nat.mul_le_mul_left A ha
  have w (p : ℕ) (hp : p≤2*A) : endAddr 0 p (planes r)≤300*(A*A) := by
    have m := Nat.mul_le_mul (show p+1≤3*A by omega) t
    rw [show 3*A*(16*A)=48*(A*A) by ring] at m
    unfold endAddr span
    omega
  unfold width
  exact max_le (w _ na) (w _ ra)

theorem footprint (hn : T.n≤2*(N+2)) (hr : T.r≤N+2) (hb : 0<T.b) :
    T.stop≤T.start+(2000+8*T.q)*((N+2)*(N+2)) := by
  let A := N+2
  have ha : 1≤A := by unfold A;omega
  have aa : A≤A*A := by simpa using Nat.mul_le_mul_left A ha
  have hP := plane_le hr ha
  have hW := width_le ha hn hr hb
  have hf := (packets_le T.n hb).trans hn
  have ht := (packets_le T.r hb).trans hr
  have mf := Nat.mul_le_mul hf hP
  have mt := Nat.mul_le_mul ht hP
  change packets T.n T.b * planes T.r ≤ 2*A*(16*A) at mf
  change packets T.r T.b * planes T.r ≤ A*(16*A) at mt
  rw [show 2*A*(16*A)=32*(A*A) by ring] at mf
  rw [show A*(16*A)=16*(A*A) by ring] at mt
  have lf := Nat.mul_le_mul hr (Nat.mul_le_mul_right T.q hf)
  have rf := Nat.mul_le_mul hn (Nat.mul_le_mul_right T.q ht)
  change T.r*(packets T.n T.b*T.q)≤A*(2*A*T.q) at lf
  change T.n*(packets T.r T.b*T.q)≤2*A*(A*T.q) at rf
  rw [show A*(2*A*T.q)=2*(T.q*(A*A)) by ring] at lf
  rw [show 2*A*(A*T.q)=2*(T.q*(A*A)) by ring] at rf
  have qa := Nat.mul_le_mul_left T.q (show 1≤A*A by omega)
  unfold stop limit time base supportBase maskBase deckBase dictionary coordinates
  simp only [maskWords,supportWords,stride,Bool.false_eq_true,ite_false,ite_true]
  rw [show (2000+8*T.q)*(A*A)=2000*(A*A)+8*(T.q*(A*A)) by ring]
  omega

theorem power_footprint (hn : T.n≤2*(N+2)) (hr : T.r≤N+2) (hb : 0<T.b) :
    T.stop≤T.start+(N+2)^(T.q+13) := by
  have hf := T.footprint hn hr hb
  have hq : T.q+1≤2^T.q := Nat.lt_two_pow_self
  have coef : 2000+8*T.q≤(N+2)^(T.q+11) := by
    calc
      _ ≤ 2048*(T.q+1) := by omega
      _ ≤ 2^11*2^T.q := Nat.mul_le_mul_left 2048 hq
      _ = 2^(T.q+11) := by rw [←pow_add,Nat.add_comm]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have H := Nat.mul_le_mul_right ((N+2)*(N+2)) coef
  rw [←pow_two] at H hf
  rw [←pow_add] at H
  exact hf.trans (Nat.add_le_add_left H _)

end Layout

/-- The contiguous online rack follows the real counter/journal (five
words) and active masks. It ends strictly before the fixed probe tier;
the statement is independent of the numeric value of the word width. -/
theorem before_tier (P : Engines e η g h)
    (S : WMI.PivotCache.Twin.Space q r N g h) (hb : 0<b) :
    let T : Layout := ⟨N+r,r,b,q,P.cell N+5+(N+r+r)⟩
    T.stop < WMI.PivotCache.Bank.ptr (P.tier (q+16)) N := by
  let A := N+2
  let T : Layout := ⟨N+r,r,b,q,P.cell N+5+(N+r+r)⟩
  have hr := S.pos
  have hn := S.rank
  have hP := P.region (q+16) S
  have hp : T.stop≤T.start+A^(q+13) := T.power_footprint (by dsimp [T];omega) (by dsimp [T];omega) hb
  have hu : 1+5+(N+r+r)+A^(q+13)≤A^(q+16) := by
    have hA : 3≤A := by dsimp [A];omega
    have h₀ : 1≤A^(q+13) := Nat.one_le_pow _ _ (by omega)
    have h₁ : A≤A^(q+13) := by
      simpa using Nat.pow_le_pow_right (n:=A) (by omega) (show 1≤q+13 by omega)
    have h₂ : 27≤A^3 := Nat.pow_le_pow_left hA 3
    have hL := Nat.mul_le_mul_right (A^(q+13)) h₂
    rw [show A^3*A^(q+13)=A^(q+16) by rw [←pow_add];congr 1;omega] at hL
    omega
  change T.stop < _
  change T.stop≤P.cell N+5+(N+r+r)+A^(q+13) at hp
  change P.stop r N≤P.cell N ∧ P.cell N+1+A^(q+16)≤_ at hP
  omega

end WMI.GX.Net.Physical.Book.Link.Build.Rack
