import WMI.PackedLayer

/-!
# Setup of one phase of the fixed recursive matrix program

Three separate slab families are indexed by prefix depth, with common
stride S = rank^height wires. A runtime product of a level index and S
chooses the slab; no address depends on a supplied circuit tape.
-/
namespace WMI.Packed.Stage
open WMI.RAM WMI.Packed.Tape WMI.Packed.Emit WMI.Packed.Form WMI.Packed.Walk WMI.Packed.Layer

variable {F : Type} [Semiring F] {m b pc bank base scratch z0 S d e h r α β γ a f : ℕ}
variable {s : State b} {rows : List (List ℕ)}

inductive Side
  | left | right | out
  deriving DecidableEq

def Side.baseReg : Side → Reg
  | .left => 90
  | .right => 91
  | .out => 92

def Side.widthReg : Side → Reg
  | .left => 71
  | .right => 72
  | .out => 73

def Side.width (side : Side) (α β γ : ℕ) : ℕ :=
  match side with
  | .left => α
  | .right => β
  | .out => γ

def Side.source (side : Side) (base d S : ℕ) : ℕ :=
  base + (d+if side = .out then 1 else 0)*S

def Side.dest (side : Side) (base d S : ℕ) : ℕ :=
  base + (d+if side = .out then 0 else 1)*S

structure Anchor (s : State b) (side : Side) (bank base S scratch z0 : ℕ) : Prop where
  coeff : s.reg 50 = word b bank
  base : s.reg side.baseReg = word b base
  stride : s.reg 93 = word b S
  heap : s.reg 86 = word b scratch
  zeroFit : s.reg 56 = word b z0

def locate (side : Side) : List Op :=
  [.alu .mul 88 60 93,.alu .add 84 side.baseReg 88,.alu .add 85 84 93,.mov 87 side.widthReg] ++
  if side = .out then [.mov 88 84,.mov 84 85,.mov 85 88] else []

def code (q r α β γ : ℕ) (side : Side) (terms : ℕ) (rows : List (List ℕ)) : Cmd :=
  .seq (sizes r α β γ) (.seq (block (locate side)) (layer q terms rows))

def charge (r α β γ : ℕ) (side : Side) (terms outs d e : ℕ) : ℕ :=
  24+4*d+12*e + (locate side).length + toll (r^d) outs terms ((side.width α β γ)^e)

omit [Semiring F] in
private theorem located (side : Side) (A : Anchor s side bank base S scratch z0)
    (H : Geometry s r α β γ d e) (D : Depth s d e) :
    Parameters (execute (locate side) s) bank (side.source base d S) (side.dest base d S)
      scratch z0 ((side.width α β γ)^e) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · cases side <;> exact A.coeff
  · cases side <;> exact A.zeroFit
  · cases side
    · change Bin.eval .add (s.reg 90) (Bin.eval .mul (s.reg 60) (s.reg 93)) = _
      rw [show s.reg 90 = word b base from A.base,D.pre,A.stride,wMul,wAdd]
      rfl
    · change Bin.eval .add (s.reg 91) (Bin.eval .mul (s.reg 60) (s.reg 93)) = _
      rw [show s.reg 91 = word b base from A.base,D.pre,A.stride,wMul,wAdd]
      rfl
    · change Bin.eval .add (Bin.eval .add (s.reg 92) (Bin.eval .mul (s.reg 60) (s.reg 93))) (s.reg 93) = _
      rw [show s.reg 92 = word b base from A.base,D.pre,A.stride,wMul,wAdd,wAdd]
      simp [Side.source,Nat.succ_mul,Nat.add_assoc]
  · cases side
    · change Bin.eval .add (Bin.eval .add (s.reg 90) (Bin.eval .mul (s.reg 60) (s.reg 93))) (s.reg 93) = _
      rw [show s.reg 90 = word b base from A.base,D.pre,A.stride,wMul,wAdd,wAdd]
      simp [Side.dest,Nat.succ_mul,Nat.add_assoc]
    · change Bin.eval .add (Bin.eval .add (s.reg 91) (Bin.eval .mul (s.reg 60) (s.reg 93))) (s.reg 93) = _
      rw [show s.reg 91 = word b base from A.base,D.pre,A.stride,wMul,wAdd,wAdd]
      simp [Side.dest,Nat.succ_mul,Nat.add_assoc]
    · change Bin.eval .add (s.reg 92) (Bin.eval .mul (s.reg 60) (s.reg 93)) = _
      rw [show s.reg 92 = word b base from A.base,D.pre,A.stride,wMul,wAdd]
      rfl
  · cases side <;> exact A.heap
  · cases side
    · exact H.left
    · exact H.right
    · exact H.out

omit [Semiring F] in
theorem saves (q r α β γ : ℕ) (side : Side) (terms : ℕ) (rows : List (List ℕ)) (z : Reg)
    (hz : z.val = 20 ∨ z.val = 50 ∨ z.val = 56 ∨ (60 ≤ z.val ∧ z.val ≤ 62) ∨ z.val = 86 ∨ 90 ≤ z.val)
    (hc : z ≠ 20) : Rows.saves z (code q r α β γ side terms rows) = true := by
  have hn : z.val ≠ 20 := fun h => hc (Fin.ext h)
  have hs (a : ℕ) (i : Reg) (t : Reg) (ht : 70 ≤ t.val ∧ t.val ≤ 73) :=
    powInto_saves a i t z (by intro eq; rw [eq] at hz; omega)
      (by intro eq; rw [eq] at hz; omega) (by intro eq; rw [eq] at hz; omega)
      (by intro eq; rw [eq] at hz; omega) (by intro eq; rw [eq] at hz; omega)
  have hdim : Rows.saves z (sizes r α β γ) = true := by
    simp [sizes,Rows.saves,hs r 60 70 (by decide),hs α 61 71 (by decide),
      hs β 61 72 (by decide),hs γ 61 73 (by decide)]
  have hl : Rows.saves z (layer q terms rows) = true := layer_saves _ _ _ _
    (by omega)
    (by
      repeat' apply And.intro
      all_goals intro eq; rw [eq] at hz; omega)
    (by
      repeat' apply And.intro
      all_goals intro eq; rw [eq] at hz; omega)
  have ha : Rows.saves z (block (locate side)) = true := by
    have h84 : z ≠ 84 := by intro eq; rw [eq] at hz; omega
    have h85 : z ≠ 85 := by intro eq; rw [eq] at hz; omega
    have h87 : z ≠ 87 := by intro eq; rw [eq] at hz; omega
    have h88 : z ≠ 88 := by intro eq; rw [eq] at hz; omega
    cases side <;> simp [locate,block,Rows.saves,Rows.silent,h84,h85,h87,h88]
  simp [code,Rows.saves,hdim,hl,ha]

omit [Semiring F] in
private theorem setup_saves (r α β γ : ℕ) (side : Side) :
    Rows.saves 20 (.seq (sizes r α β γ) (block (locate side))) = true := by
  cases side <;> rfl

omit [Semiring F] in
theorem layout (side : Side) (hde : d+e+1 = h) (hs : S = r^h)
    (hw : side.width α β γ ≤ r) (hr : 0 < r)
    (hi : a ≤ r) (ho : rows.length ≤ r)
    (ha : ∀ row ∈ rows, row.length = a)
    (hc : ∀ row ∈ rows, ∀ c ∈ row, bank+c < base)
    (hz : z0 < base) (hf : base+(h+1)*S ≤ scratch)
    (ht : scratch+2*r*S ≤ m) :
    Layer.Layout m (r^d) ((side.width α β γ)^e) a bank (side.source base d S)
      (side.dest base d S) scratch z0 rows := by
  let w := (side.width α β γ)^e
  have hw' : w ≤ r^e := Nat.pow_le_pow_left hw e
  have slots (l : ℕ) (hl : l ≤ r) : r^d*(l*w) ≤ S := by
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul hl hw')).trans
    rw [hs,← hde]
    exact le_of_eq (by rw [Nat.pow_succ,Nat.pow_add]; ac_rfl)
  have srcCap := slots a hi
  have dstCap := slots rows.length ho
  have hws : w ≤ S := hw'.trans (by rw [hs,← hde]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have hm : a*(w+w) ≤ 2*r*S := by
    apply (Nat.mul_le_mul hi (Nat.add_le_add hws hws)).trans
    exact le_of_eq (by ring)
  have h₀ := Nat.mul_le_mul_right S (show d+2 ≤ h+1 by omega)
  have h₁ : (d+2)*S = d*S+S+S := by ring
  rw [h₁] at h₀
  cases side <;> simp only [Side.source,Side.dest,reduceCtorEq,ite_false,ite_true,Nat.add_zero,
    Nat.add_mul,Nat.one_mul] <;>
    exact ⟨ha,fun row hr c hcr => (hc row hr c hcr).trans_le (by omega),
      by change _+r^d*(a*w) ≤ _; omega,by change _+r^d*(rows.length*w) ≤ _; omega,
      by change _+r^d*(a*w) ≤ _ ∨ _+r^d*(rows.length*w) ≤ _; omega,
      by change scratch+a*(w+w) ≤ m; omega,by omega⟩

theorem exec_stage (c : Codec F) (side : Side) (A : Anchor s side bank base S scratch z0)
    (D : Depth s d e) (hp : s.reg 20 = word b pc) (hfit : d+e < 2^b) (hn : r^d < 2^b)
    (L : Layer.Layout m (r^d) ((side.width α β γ)^e) a bank (side.source base d S)
      (side.dest base d S) scratch z0 rows)
    (fit : pc+4*(r^d*Transform.mapGateCount rows.length a ((side.width α β γ)^e)) ≤ 2^b) :
    ∃ t steps gs, Exec (code c.symbols.length r α β γ side a rows) s steps t ∧
      steps ≤ charge r α β γ side a rows.length d e ∧
      gs.length = r^d*Transform.mapGateCount rows.length a ((side.width α β γ)^e) ∧ Written c s t pc gs ∧
      ∀ (v : Values F m) (coeff : ℕ → F) (X : ℕ → ℕ → Fin ((side.width α β γ)^e) → F),
        (∀ row ∈ rows, ∀ a ∈ row, At v (bank+a) (coeff a)) →
        (∀ j < r^d, ∀ k < a, ∀ i : Fin ((side.width α β γ)^e),
          At v (side.source base d S+j*(a*((side.width α β γ)^e))+k*((side.width α β γ)^e)+i.val) (X j k i)) →
        At v z0 0 → Effect v gs rows (r^d) ((side.width α β γ)^e) (side.dest base d S) scratch coeff X := by
  obtain ⟨u,he,hG,hD,hm⟩ := sizes_exec r α β γ D hfit
  have hA : Anchor u side bank base S scratch z0 :=
    ⟨(Rows.saved he 50 rfl).trans A.coeff,(Rows.saved he side.baseReg (by cases side <;> rfl)).trans A.base,
      (Rows.saved he 93 rfl).trans A.stride,(Rows.saved he 86 rfl).trans A.heap,(Rows.saved he 56 rfl).trans A.zeroFit⟩
  let w := execute (locate side) u
  have hW := located side hA hG hD
  have hc : w.reg 70 = word b (r^d) := by cases side <;> exact hG.nodes
  have hh := block_exec (locate side) u
  have hpc := (Rows.saved (.seq he hh) 20 (setup_saves r α β γ side)).trans hp
  obtain ⟨t,steps,gs,ht,hclock,hgl,hwrite,_,hq⟩ := layer_exec c L hW hpc hc hn fit
  have hmem : w.mem = u.mem := by cases side <;> rfl
  have hw : Written c s t pc gs :=
    ⟨hwrite.fit,hwrite.data,fun k hk => (hwrite.frame k hk).trans (congrFun (hmem.trans hm) k),hwrite.cursor⟩
  exact ⟨t,_,gs,.seq he (.seq hh ht),by unfold charge; omega,hgl,hw,hq⟩

end WMI.Packed.Stage

