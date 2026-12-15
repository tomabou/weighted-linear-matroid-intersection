import WMI.PivotFlushBoot
import WMI.PivotPlaneBaseline

/-!
# From a scalar dictionary to an empty resident packed cache

Only the row-major encoded baseline is read. The header computes the
three row strides, all region bases and the packet count at runtime.
Space for future factors is reserved by address arithmetic, not cleared.
-/
namespace WMI.PivotCache.Start
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.FlushBoot

variable {F : Type} [Field F] {b q r n lanes src head : ℕ}
  {s t : State b} {e : F ≃ Fin q} {C : Cache F r n}

def leftStride (q r : ℕ) := (r+1)*q
def right (head q r : ℕ) := head+r*leftStride q r
def address (head q r n : ℕ) := right head q r+(r+1)*(n*q)
def scratch (head q r n lanes : ℕ) := address head q r n+(r+1)*Rows.stride n q lanes

def spare (q r : ℕ) := (3*q+3*q*q)+(r+1)*4
def offset (head q r n lanes : ℕ) := scratch head q r n lanes+spare q r

def geometry (b head q r n lanes : ℕ) : Geometry b where
  offset := word b (offset head q r n lanes)
  pL := head
  sL := leftStride q r
  pR := right head q r
  sR := Rows.stride n q lanes
  addr := address head q r n
  ds := Rows.stride n q lanes
  scratch := scratch head q r n lanes

def before (q : ℕ) : List Op :=
  [.mov 216 12,.mov 213 15,.lit 14 q,.lit 16 1,.alu .add 220 15 16,
   .alu .mul 217 220 14,.alu .mul 218 15 217,.alu .add 218 216 218,
   .alu .mul 221 13 14,.alu .mul 221 220 221,.alu .add 212 218 221,.mov 12 212]

def after (q : ℕ) : List Op :=
  [.mov 222 202,.mov 215 142,.mov 219 142,.alu .mul 214 220 142,.alu .add 214 212 214,
   .lit 221 4,.alu .mul 221 220 221,.lit 220 (3*q+3*q*q),.alu .add 221 220 221,
   .alu .add 255 214 221,.lit 85 0]

def code (q : ℕ) := Cmd.seq (block (before q)) (.seq (PlaneBaseline.code q) (block (after q)))

def ticks (q r n lanes : ℕ) := 12+((8+7*Rows.parts n lanes+Rows.ticks r n q lanes)+11)

structure Args (s : State b) (src head r n lanes : ℕ) : Prop where
  input : s.reg 11 = word b src
  first : s.reg 12 = word b head
  cols : s.reg 13 = word b n
  rows : s.reg 15 = word b r
  lanes : s.reg 17 = word b lanes

structure Computed (s : State b) (head q r n : ℕ) : Prop where
  first : s.reg 216 = word b head
  rows : s.reg 213 = word b r
  left_stride : s.reg 217 = word b (leftStride q r)
  right : s.reg 218 = word b (Start.right head q r)
  dst : s.reg 212 = word b (address head q r n)
  cap : s.reg 220 = word b (r+1)

theorem args (h : Args s src head r n lanes) (q : ℕ) :
    let v := execute (before q) s
    Rows.Ready v src (address head q r n) n r q lanes ∧ Computed v head q r n := by
  intro v
  have hk : v.reg 220 = word b (r+1) := by
    change Bin.eval .add (s.reg 15) (word b 1) = _
    rw [h.rows,wAdd]
  have hl : v.reg 217 = word b (leftStride q r) := by
    change Bin.eval .mul (v.reg 220) (word b q) = _
    rw [hk,wMul]; rfl
  have hv : v.reg 218 = word b (right head q r) := by
    change Bin.eval .add (s.reg 12) (Bin.eval .mul (s.reg 15) (v.reg 217)) = _
    rw [h.first,h.rows,hl,wMul,wAdd]; rfl
  have hd : v.reg 212 = word b (address head q r n) := by
    change Bin.eval .add (v.reg 218) (Bin.eval .mul (v.reg 220)
      (Bin.eval .mul (s.reg 13) (word b q))) = _
    rw [hv,hk,h.cols,wMul,wMul,wAdd]; rfl
  exact ⟨⟨h.input,hd,h.cols,rfl,h.rows,rfl,h.lanes⟩,h.first,h.rows,hl,hv,hd,hk⟩

theorem finish {k : ℕ} {u : State b} (h : Computed s head q r n)
    (he : Exec (PlaneBaseline.code q) s k u)
    (ht : u.reg 142 = word b (Rows.stride n q lanes))
    (hc : u.reg 202 = word b (Rows.parts n lanes)) :
    Anchors (execute (after q) u) (geometry b head q r n lanes) r (Rows.parts n lanes) := by
  let v := execute (after q) u
  have hk := (Rows.saved he 220 rfl).trans h.cap
  have hd := (Rows.saved he 212 rfl).trans h.dst
  have hs : v.reg 214 = word b (scratch head q r n lanes) := by
    change Bin.eval .add (u.reg 212) (Bin.eval .mul (u.reg 220) (u.reg 142)) = _
    rw [hd,hk,ht,wMul,wAdd]; rfl
  refine ⟨?_,(Rows.saved he 216 rfl).trans h.first,(Rows.saved he 217 rfl).trans h.left_stride,
    (Rows.saved he 218 rfl).trans h.right,ht,hd,(Rows.saved he 213 rfl).trans h.rows,hs,ht,hc⟩
  change Bin.eval .add (v.reg 214) (Bin.eval .add (word b (3*q+3*q*q))
    (Bin.eval .mul (u.reg 220) (word b 4))) = _
  rw [hs,hk,wMul,wAdd,wAdd]; rfl

theorem room (hr : 0 < r) (hL : 0 < lanes)
    (fit : offset head q r n lanes < 2^b) (hk : k ≤ r+1) :
    let G := geometry b head q r n lanes
    PanelCallback.Room q r k (Rows.parts n lanes)
      G.pL G.sL G.pR G.sR G.addr G.ds G.scratch G.offset.val := by
  dsimp only [geometry]
  rw [word_exact fit]
  refine ⟨hr,Nat.mul_le_mul_right q hk,le_rfl,le_rfl,Nat.le_add_right _ _,?_,?_,?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul hk
      (Nat.mul_le_mul_right q (Rows.parts_le hL))) _
  · unfold scratch
    rw [Nat.succ_mul]
    omega
  · unfold offset spare
    omega

theorem resident (H : Args s src head r n lanes)
    (M : ∀ i j, s.mem (word b (src+i.val*n+j.val)) = Word.enc e b (C.base i j))
    (empty : C.history.length = 0) (hsep : src+r*n ≤ head)
    (hr : 0 < r) (hn : n < 2^b) (hr' : r < 2^b)
    (hL : 0 < lanes) (hb : lanes ≤ b) (fit : offset head q r n lanes < 2^b) :
    ∃ t, Exec (code q) s (ticks q r n lanes) t ∧
      Load.Outside s t (address head q r n) (r*Rows.stride n q lanes) ∧
      Resident e C t hL hb (geometry b head q r n lanes) := by
  let v := execute (before q) s
  obtain ⟨h₀,h₁⟩ := args H q
  have hq : q < 2^b := by unfold offset spare at fit; omega
  have hsp : src+r*n ≤ address head q r n := by unfold address right; omega
  have hfit : address head q r n+r*Rows.stride n q lanes ≤ 2^b := by
    unfold offset scratch at fit
    rw [Nat.succ_mul] at fit
    omega
  obtain ⟨w,hw,hf,_,hs,hc,B⟩ := PlaneBaseline.initialize_base e C (s:=v) M h₀ hq hL hb hfit hsp hn hr'
  refine ⟨execute (after q) w,.seq (block_exec _ _) (.seq hw (block_exec _ _)),hf,
    finish h₁ hw hs hc,?_,room hr hL fit (by omega),B,?_⟩
  · rw [empty]; rfl
  · constructor
    · intro _ j; exact Fin.elim0 (Fin.cast empty j)
    · intro i; exact Fin.elim0 (Fin.cast empty i)

def degree (q g : ℕ) := 2*g+(9+9*q+3*q*q)

theorem arena {N g : ℕ} (hn : n ≤ (N+2)^g) (hr : r ≤ n) (hh : head ≤ (N+2)^g)
    (hl : 0 < lanes) (q : ℕ) :
    offset head q r n lanes ≤ (N+2)^degree q g := by
  let A := (N+2)^g
  let K := 9+9*q+3*q*q
  have ha : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have hm : A ≤ A*A := by simpa using Nat.mul_le_mul_left A ha
  have hr' : r ≤ A := hr.trans hn
  have h₁ : r+1 ≤ 2*A := by omega
  have h₂ : r*((r+1)*q) ≤ A*(2*A*q) := Nat.mul_le_mul hr' (Nat.mul_le_mul_right _ h₁)
  have h₃ : (r+1)*(n*q) ≤ 2*A*(A*q) := Nat.mul_le_mul h₁ (Nat.mul_le_mul_right _ hn)
  have h₄ : (r+1)*Rows.stride n q lanes ≤ 2*A*(A*q) :=
    Nat.mul_le_mul h₁ (Nat.mul_le_mul_right _ ((Rows.parts_le hl).trans hn))
  have h₅ : spare q r ≤ (3*q+3*q*q)*(A*A)+2*(A*A)*4 := Nat.add_le_add
    (by simpa using Nat.mul_le_mul_left (3*q+3*q*q) (ha.trans hm))
    (Nat.mul_le_mul_right 4 (by omega))
  have h₆ : offset head q r n lanes ≤ A*A*K := by
    apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (hh.trans hm) h₂) h₃) h₄) h₅).trans
    exact le_of_eq (by unfold K; ring)
  have hc : K ≤ (N+2)^K := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  refine h₆.trans ((Nat.mul_le_mul_left _ hc).trans ?_)
  unfold A
  rw [← pow_two,← pow_mul,← pow_add,Nat.mul_comm g 2]
  exact le_rfl

theorem ticks_le (q : ℕ) (hr : 0 < r) (hn : 0 < n) (hl : 0 < lanes) :
    ticks q r n lanes+1 ≤ (60+20*q)*(r*n) := by
  have hx : n ≤ r*n := by simpa using Nat.mul_le_mul_right n hr
  have hy := Rows.parts_le (n:=n) hl
  have ht := Rows.ticks_le (q:=q) (rows:=r) hl hn
  unfold ticks
  rw [show (60+20*q)*(r*n) = 40*(r*n)+r*n*(20+q*20) by ring]
  omega

/-- The matrix may use arbitrary symbol codes, including a nonzero
code for zero. No inactive factor or temporary cell is inspected. -/
theorem compiled (enc : F ≃ Fin q) (g : ℕ) :
    ∃ cw : ℕ, 0 < cw ∧ ∀ N b r n lanes src head : ℕ, ∀ C : Cache F r n,
      wordBits cw N ≤ b → 0 < r → r ≤ n → n ≤ (N+2)^g → head ≤ (N+2)^g →
      src+r*n ≤ head → C.history.length = 0 → ∀ (hL : 0 < lanes) (hb : lanes ≤ b),
      legalCode b (compile (code q)) ∧
      offset head q r n lanes ≤ (N+2)^degree q g ∧ offset head q r n lanes < 2^b ∧
      ∀ s : State b, Args s src head r n lanes →
        (∀ i j, s.mem (word b (src+i.val*n+j.val)) = Word.enc enc b (C.base i j)) →
        ∃ t, Exec (code q) s (ticks q r n lanes) t ∧
          RAM.run (compile (code q)) (ticks q r n lanes+1) (word b 0) s = some t ∧
          ticks q r n lanes+1 ≤ (60+20*q)*(r*n) ∧
          Load.Outside s t (address head q r n) (r*Rows.stride n q lanes) ∧
          Resident enc C t hL hb (geometry b head q r n lanes) := by
  let cw := RankOne.factor q (degree q g) (compile (code q))
  refine ⟨cw,by unfold cw RankOne.factor; omega,?_⟩
  intro N b r n lanes src head C hw hr hrn hn hh sep hempty hL hb
  obtain ⟨hLegal,_,hbig⟩ := RankOne.enough q (degree q g) N (compile (code q))
  have legal := DriveWidth.legal_up hw hLegal
  have fit := hbig.trans_le (Nat.pow_le_pow_right (by decide) hw)
  have h₁ := arena hn hrn hh hL q
  have h₂ := h₁.trans_lt ((Nat.pow_le_pow_right (by omega)
    (show degree q g ≤ degree q g+3+1 by omega)).trans_lt fit)
  have h₃ : n < 2^b := hn.trans_lt ((Nat.pow_le_pow_right (by omega)
    (by unfold degree; omega)).trans_lt fit)
  refine ⟨legal,h₁,h₂,?_⟩
  intro s A M
  obtain ⟨t,he,hf,B⟩ := resident A M hempty sep hr h₃ (hrn.trans_lt h₃) hL hb h₂
  have hspan := legal.1
  rw [compile_length] at hspan
  exact ⟨t,he,he.run_compile (by omega),ticks_le _ hr (hr.trans_le hrn) hL,hf,B⟩

end WMI.PivotCache.Start
