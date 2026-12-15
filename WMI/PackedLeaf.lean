import WMI.PackedNodes
import WMI.PackedCompact

/-!
# Pointwise product at the leaves of a tensor-power traversal

r60 contains the depth; r76, r77 and r78 point to the source wire banks
and destination. The program computes the active length r^d itself. One
affine stream emits the multiplications directly into the common tape.
The two sources may alias; neither may overlap the destination.
-/

namespace WMI.Packed.Leaf

open WMI.RAM WMI.Packed.Tape WMI.Packed.Emit WMI.Packed.Affine

variable {F : Type} {m n b q pc r d x y z : ℕ} {s : State b}

structure Fits (m n x y z : ℕ) : Prop where
  left : x+n ≤ m
  right : y+n ≤ m
  out : z+n ≤ m
  lx : x+n ≤ z ∨ z+n ≤ x
  ly : y+n ≤ z ∨ z+n ≤ y

def batch (h : Fits m n x y z) : Batch m n where
  op := true
  p := ⟨x,y,z⟩
  d := ⟨1,1,1⟩
  l := fun i => ⟨x+i.val,by have := h.left; omega⟩
  r := fun i => ⟨y+i.val,by have := h.right; omega⟩
  out := fun i => ⟨z+i.val,by have := h.out; omega⟩
  left := by intros; simp
  right := by intros; simp
  dest := by intros; simp
  inj := by intro i j he; simp at he; omega
  sepL := by intro i j; simp; have := h.lx; omega
  sepR := by intro i j; simp; have := h.ly; omega

def tape (h : Fits m n x y z) := trace (batch h)

@[simp] theorem length (h : Fits m n x y z) : (tape h).length = n := trace_length _

def setup : List Op :=
  [.lit 21 1, .mov 22 76, .mov 23 77, .mov 24 78,
   .lit 28 1, .lit 29 1, .lit 30 1, .mov 31 70]

def code (q r : ℕ) : Cmd :=
  .seq (Walk.powInto r 60 70) (.seq (block setup) (stream q))

def toll (r d : ℕ) := 15+4*d+19*r^d

theorem preserves (q r : ℕ) : Walk.Preserves (code q r) := ⟨rfl,rfl,rfl⟩

theorem saves (q r : ℕ) (i : Reg)
    (h : i.val < 20 ∨ (31 < i.val ∧ i.val < 66) ∨ 70 < i.val) :
    Rows.saves i (code q r) = true := by
  rw [code,Rows.saves,Walk.powInto_saves _ _ _ _ (by simp [Fin.ext_iff]; omega)
    (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
    (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega),Bool.true_and]
  simp only [setup,stream,emit,advance,block,Rows.saves,Rows.silent,
    Bool.and_eq_true,bne_iff_ne,ne_eq,Fin.ext_iff]
  norm_num
  repeat' apply And.intro
  all_goals omega

theorem exec (c : Codec F) (h : Fits m (r^d) x y z)
    (hd : Walk.Depth s d 0) (hd' : d < 2^b)
    (hp : s.reg 20 = word b pc)
    (hx : s.reg 76 = word b x) (hy : s.reg 77 = word b y) (hz : s.reg 78 = word b z)
    (fit : pc+4*r^d ≤ 2^b) :
    ∃ t, Exec (code c.symbols.length r) s (toll r d) t ∧ Written c s t pc (tape h) := by
  obtain ⟨u,hu,hn,hm⟩ := Walk.powInto_exec r d 60 70 (by decide) hd.pre hd'
  let v := execute setup u
  let B := batch h
  have hv : Prep v pc B.op B.p B.d (trace B).length := by
    rw [trace_length]
    exact ⟨(Rows.saved hu 20 rfl).trans hp,rfl,(Rows.saved hu 76 rfl).trans hx,
      (Rows.saved hu 77 rfl).trans hy,(Rows.saved hu 78 rfl).trans hz,rfl,rfl,rfl,hn⟩
  obtain ⟨t,ht,hw⟩ := stream_exec c (pattern B) hv (by rwa [trace_length])
  rw [trace_length] at ht
  rw [show toll r d = 6+4*d+(setup.length+(1+19*r^d)) by simp [toll,setup]; omega]
  exact ⟨t,.seq hu (.seq (block_exec _ _) ht),hw.fit,hw.data,
    fun i hi => (hw.frame i hi).trans (congrFun hm i),hw.cursor⟩

theorem effect [Semiring F] (h : Fits m n x y z) {v : Values F m} {a b : Fin n → F}
    (ha : ∀ i : Fin n, Form.At v (x+i.val) (a i))
    (hb : ∀ i : Fin n, Form.At v (y+i.val) (b i)) :
    let w := Form.exec (tape h) v
    (∀ i : Fin m, i.val < z ∨ z+n ≤ i.val → w i = v i) ∧
      ∀ i : Fin n, Form.At w (z+i.val) (a i*b i) := by
  let B := batch h
  constructor
  · intro i hi
    have hh (xs : List (Fin n)) (u : Values F m) :
        Form.exec (xs.map (gate B)) u i = u i := by
      induction xs generalizing u with
      | nil => rfl
      | cons j xs ih =>
        have hne : i ≠ B.out j := Fin.ne_of_val_ne (by change i.val ≠ z+j.val; omega)
        exact (ih ((gate B j).step (· + ·) (· * ·) u)).trans (by simp [gate,Gate.step,hne])
    exact hh _ v
  · intro i j hj
    rw [show j = B.out i from Fin.ext hj]
    exact eval_trace B (· + ·) (· * ·) v a b (fun i => ha i _ rfl) (fun i => hb i _ rfl) i

end WMI.Packed.Leaf
