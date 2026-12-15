import WMI.PackedLeaf
import WMI.PackedCharge

/-!
# Disjoint wire banks and physical leaf code

Each depth gets one slab per operand and one for the result. Every slab
has the same stride, computed by raising the fixed rank to the runtime
height.  Equal strides permit direct indexing in both sweep directions.
-/
namespace WMI.Packed.Arena
open WMI.RAM WMI.Packed.Tape WMI.Packed.Emit WMI.Packed.Walk

variable {F : Type} {m bank q A B C scratch z0 r h pc b : ℕ} {s : State b}

structure Space (m bank q A B C scratch z0 r h : ℕ) : Prop where
  coeff : bank+q ≤ A
  zero : z0 < A
  left : A+(h+1)*r^h ≤ B
  right : B+(h+1)*r^h ≤ C
  out : C+(h+1)*r^h ≤ scratch
  heap : scratch+2*r*r^h ≤ m

structure Entry (s : State b) (bank A B C scratch z0 r h : ℕ) : Prop where
  coeff : s.reg 50 = word b bank
  left : s.reg 90 = word b A
  right : s.reg 91 = word b B
  out : s.reg 92 = word b C
  heap : s.reg 86 = word b scratch
  zero : s.reg 56 = word b z0
  stride : s.reg 93 = word b (r^h)

theorem Entry.of_regs {t : State b} (e : Entry s bank A B C scratch z0 r h)
    (hr : ∀ z : Reg, z.val = 50 ∨ z.val = 56 ∨ z.val = 86 ∨ 90 ≤ z.val → t.reg z = s.reg z) :
    Entry t bank A B C scratch z0 r h :=
  ⟨(hr 50 (by decide)).trans e.coeff,(hr 90 (by decide)).trans e.left,
    (hr 91 (by decide)).trans e.right,(hr 92 (by decide)).trans e.out,
    (hr 86 (by decide)).trans e.heap,(hr 56 (by decide)).trans e.zero,
    (hr 93 (by decide)).trans e.stride⟩

theorem leafFits (hs : Space m bank q A B C scratch z0 r h) :
    Leaf.Fits m (r^h) (A+h*r^h) (B+h*r^h) (C+h*r^h) := by
  obtain ⟨_,_,ha,hb,hc,hm⟩ := hs
  simp only [Nat.succ_mul] at ha hb hc
  exact ⟨by omega,by omega,by omega,Or.inl (by omega),Or.inl (by omega)⟩

def locate : List Op :=
  [.alu .mul 88 60 93,.alu .add 76 90 88,.alu .add 77 91 88,.alu .add 78 92 88]

def leafCode (q r : ℕ) : Cmd := .seq (block locate) (Leaf.code q r)

theorem leaf_preserves (q r : ℕ) : Preserves (leafCode q r) := ⟨rfl,rfl,rfl⟩

theorem leaf_saves (q r : ℕ) (z : Reg)
    (hz : z.val = 50 ∨ z.val = 56 ∨ z.val = 86 ∨ 90 ≤ z.val) :
    Rows.saves z (leafCode q r) = true := by
  rw [leafCode,Rows.saves,Leaf.saves _ _ _ (by omega),Bool.and_true]
  simp only [locate,block,Rows.saves,Rows.silent,Bool.and_eq_true,bne_iff_ne,ne_eq,Fin.ext_iff]
  norm_num
  repeat' apply And.intro
  all_goals omega

theorem leaf_exec (c : Codec F) (hs : Space m bank q A B C scratch z0 r h)
    (e : Entry s bank A B C scratch z0 r h) (hd : Depth s h 0) (hf : h < 2^b)
    (hp : s.reg 20 = word b pc) (fit : pc+4*r^h ≤ 2^b) :
    ∃ t, Exec (leafCode c.symbols.length r) s (4+Leaf.toll r h) t ∧
      Written c s t pc (Leaf.tape (leafFits hs)) ∧
      Entry t bank A B C scratch z0 r h ∧ Depth t h 0 := by
  let v := execute locate s
  have hx : v.reg 76 = word b (A+h*r^h) := by
    change Bin.eval .add (s.reg 90) (Bin.eval .mul (s.reg 60) (s.reg 93)) = _
    rw [e.left,hd.pre,e.stride,wMul,wAdd]
  have hy : v.reg 77 = word b (B+h*r^h) := by
    change Bin.eval .add (s.reg 91) (Bin.eval .mul (s.reg 60) (s.reg 93)) = _
    rw [e.right,hd.pre,e.stride,wMul,wAdd]
  have hz : v.reg 78 = word b (C+h*r^h) := by
    change Bin.eval .add (s.reg 92) (Bin.eval .mul (s.reg 60) (s.reg 93)) = _
    rw [e.out,hd.pre,e.stride,wMul,wAdd]
  have hv : Depth v h 0 := ⟨hd.pre,hd.post,hd.one⟩
  obtain ⟨t,ht,hw⟩ := Leaf.exec c (leafFits hs) hv hf hp hx hy hz fit
  have he : Exec (leafCode c.symbols.length r) s (4+Leaf.toll r h) t :=
    .seq (block_exec locate s) ht
  exact ⟨t,he,⟨hw.fit,hw.data,hw.frame,hw.cursor⟩,
    e.of_regs (fun z hz => Rows.saved he z (leaf_saves _ _ _ hz)),hd.frame he (leaf_preserves _ _)⟩

/-- The first field wire is `bank`. All q field literals and the zero
literal must already be available there. No assumption on old scratch. -/
def span (r h : ℕ) := (h+1)*r^h
def first (bank q : ℕ) := bank+q
def second (bank q r h : ℕ) := first bank q + span r h
def output (bank q r h : ℕ) := second bank q r h + span r h
def temp (bank q r h : ℕ) := output bank q r h + span r h
def wires (bank q r h : ℕ) := temp bank q r h + 2*r*r^h

theorem allocated (hz : z0 < bank+q) (hm : wires bank q r h ≤ m) :
    Space m bank q (first bank q) (second bank q r h) (output bank q r h) (temp bank q r h) z0 r h :=
  ⟨Nat.le_refl _,hz,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,hm⟩

def setup (q : ℕ) : List Op :=
  [.lit 88 1,.alu .add 88 61 88,.alu .mul 88 88 93,
   .lit 89 q,.alu .add 90 50 89,.alu .add 91 90 88,.alu .add 92 91 88,.alu .add 86 92 88]

def prepare (q r : ℕ) : Cmd := .seq (powInto r 61 93) (block (setup q))

theorem prepare_exec (q r : ℕ)
    (hb : s.reg 50 = word b bank) (hz : s.reg 56 = word b z0)
    (hp : s.reg 20 = word b pc) (hd : s.reg 61 = word b h) (hf : h < 2^b) :
    ∃ t, Exec (prepare q r) s (14+4*h) t ∧
      Entry t bank (first bank q) (second bank q r h) (output bank q r h) (temp bank q r h) z0 r h ∧
      t.reg 20 = word b pc ∧ t.reg 61 = word b h ∧ t.mem = s.mem := by
  obtain ⟨u,he,hs,hm⟩ := powInto_exec r h 61 93 (by decide) hd hf
  have hu : u.reg 61 = word b h := (Rows.saved he 61 rfl).trans hd
  let v := execute (setup q) u
  have hv : Exec (prepare q r) s (14+4*h) v := by
    rw [show 14+4*h = 6+4*h+(setup q).length by simp [setup]; omega]
    exact .seq he (block_exec _ _)
  have hs' : v.reg 88 = word b (span r h) := by
    change Bin.eval .mul (Bin.eval .add (u.reg 61) (word b 1)) (u.reg 93) = _
    rw [hu,hs,wAdd,wMul]; rfl
  have ha : v.reg 90 = word b (first bank q) := by
    change Bin.eval .add (u.reg 50) (word b q) = _
    rw [Rows.saved he 50 rfl,hb,wAdd]; rfl
  have hr : v.reg 91 = word b (second bank q r h) := by
    change Bin.eval .add (v.reg 90) (v.reg 88) = _
    rw [ha,hs',wAdd]; rfl
  have hc : v.reg 92 = word b (output bank q r h) := by
    change Bin.eval .add (v.reg 91) (v.reg 88) = _
    rw [hr,hs',wAdd]; rfl
  have ht : v.reg 86 = word b (temp bank q r h) := by
    change Bin.eval .add (v.reg 92) (v.reg 88) = _
    rw [hc,hs',wAdd]; rfl
  exact ⟨v,hv,⟨(Rows.saved hv 50 rfl).trans hb,ha,hr,hc,ht,(Rows.saved hv 56 rfl).trans hz,hs⟩,
    (Rows.saved hv 20 rfl).trans hp,hu,hm⟩

/-- Polynomial space, independent of any reclaimed sheets. It is not
necessary to write or clear this many cells before execution. -/
theorem space_bound (bank q i j k r h : ℕ) (hr : 2 ≤ r) :
    let w := TensorSeeds.work i j k r h
    wires bank q r h ≤ bank+q+(6+2*r)*w*w := by
  intro w
  have h₀ : r^h ≤ w := Schedule.pow_le_work i j k r h
  have h₁ : h+1 ≤ w := (show h < 2^h from Nat.lt_two_pow_self).trans_le
    ((Nat.pow_le_pow_left hr h).trans h₀)
  have h₂ : (h+1)*r^h ≤ w*w := Nat.mul_le_mul h₁ h₀
  have h₃ : r^h ≤ w*w := h₀.trans (by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right w (show 1 ≤ w by omega))
  have h₄ := Nat.mul_le_mul_left (2*r) h₃
  unfold wires temp output second first span
  rw [Nat.mul_assoc (6+2*r) w, Nat.add_mul 6 (2*r)]
  omega

theorem charge (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hr : 2 ≤ r) {dc ac : ℕ → ℕ → ℕ} {K : ℕ} (ha : Schedule.Aligned i j k r K dc ac) (h : ℕ) :
    (14+4*h)+(2+downToll dc 0 h+(4+Leaf.toll r h)+upToll ac h 0) ≤
      (3*(K+4)+719)*TensorSeeds.work i j k r h := by
  have hs := Schedule.total hi hj hk hr ha h
  have hw := (Nat.pow_le_pow_left hr h).trans (Schedule.pow_le_work i j k r h)
  have hh : h < 2^h := Nat.lt_two_pow_self
  rw [Nat.add_mul (3*(K+4)) 701] at hs
  rw [Nat.add_mul (3*(K+4)) 719]
  omega

end WMI.Packed.Arena
