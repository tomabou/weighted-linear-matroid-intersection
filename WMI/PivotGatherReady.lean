import WMI.PivotGather
import WMI.PackedCall

/-!
# Staging a resident flush panel in the packed-call ABI

Ordinary loop arguments give the live cell width and selected packet start.
This prologue generates physical operand addresses from the kernel's
relative wire addresses. It also prepares the strided destination of the
subsequent patch. No scalar code array or prepacked destination is supplied.
-/
namespace WMI.PivotCache.GatherReady

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Gather
variable {b q r n pL pR dL dR sL sR X Y scale bank first dst stride scratch cols freq : Nat}
variable {s : State b} {off : Word b} {F : Type} [Field F] {e : F ≃ Fin q}
variable {C : Cache F r n}

structure Params (s : State b) (pL sL pR sR first dst stride scratch rows cols : Nat) : Prop where
  left : s.reg 180 = word b pL
  left_stride : s.reg 182 = word b sL
  right : s.reg 191 = word b pR
  right_stride : s.reg 193 = word b sR
  packet : s.reg 205 = word b first
  base : s.reg 212 = word b dst
  stride : s.reg 215 = word b stride
  scratch : s.reg 214 = word b scratch
  rows : s.reg 213 = word b rows
  cols : s.reg 208 = word b cols

def setup (q : Nat) : List Op :=
  [.lit 197 q,.lit 186 1,
   .alu .mul 181 124 197,.alu .add 181 255 181,
   .alu .mul 185 128 197,.mov 183 185,.mov 184 127,
   .alu .mul 192 125 197,.alu .add 192 255 192,
   .alu .mul 196 129 197,.mov 194 196,.mov 195 128,
   .alu .mul 198 205 197,.alu .add 191 191 198,
   .alu .add 140 212 198,.mov 142 215,.mov 144 213,.mov 145 208,.mov 146 214,.lit 147 1]

def code (q : Nat) : Cmd := .seq (block (setup q)) gather

private theorem setup_saves (z : Reg)
    (h : z.val ≤ 136 ∨ z = 255 ∨ 199 ≤ z.val) :
    Rows.saves z (block (setup q)) = true := by
  have hn (x : Reg) (hx : 139 ≤ x.val) (hy : x.val ≤ 198) : z ≠ x := by
    intro he; subst z
    rcases h with h|h|h
    · omega
    · rw [h] at hy; omega
    · omega
  simp [setup,block,Rows.saves,Rows.silent,hn 197 (by decide) (by decide),
    hn 186 (by decide) (by decide),hn 181 (by decide) (by decide),hn 185 (by decide) (by decide),
    hn 183 (by decide) (by decide),hn 184 (by decide) (by decide),hn 192 (by decide) (by decide),
    hn 196 (by decide) (by decide),hn 194 (by decide) (by decide),hn 195 (by decide) (by decide),
    hn 198 (by decide) (by decide),hn 191 (by decide) (by decide),hn 140 (by decide) (by decide),
    hn 142 (by decide) (by decide),hn 144 (by decide) (by decide),hn 145 (by decide) (by decide),
    hn 146 (by decide) (by decide),hn 147 (by decide) (by decide)]

private theorem gather_saves (z : Reg) (hz : z.val ≤ 179 ∨ 196 < z.val) :
    Rows.saves z gather = true := by
  have hn (x : Reg) (hx : 180 ≤ x.val) (hy : x.val ≤ 196) : z ≠ x := by
    intro he; subst z; omega
  simp [gather,rightSetup,copy,row,seed,next,line,body,block,Rows.saves,Rows.silent,
    hn 180 (by decide) (by decide),hn 181 (by decide) (by decide),
    hn 182 (by decide) (by decide),hn 183 (by decide) (by decide),
    hn 184 (by decide) (by decide),hn 185 (by decide) (by decide),hn 187 (by decide) (by decide),
    hn 188 (by decide) (by decide),hn 189 (by decide) (by decide),hn 190 (by decide) (by decide)]

theorem saves (q : Nat) (z : Reg) (hz : 199 ≤ z.val) :
    Rows.saves z (code q) = true := by
  exact Bool.and_eq_true _ _ |>.mpr ⟨setup_saves z (Or.inr (Or.inr hz)), gather_saves z (Or.inr (by omega))⟩

def ticks (q r k cols : Nat) := 28+9*(r+k)+7*q*(r*k+k*cols)

structure PatchArgs (s : State b) (dst stride scratch rows cols : Nat) : Prop where
  dst : s.reg 140 = word b dst
  stride : s.reg 142 = word b stride
  rows : s.reg 144 = word b rows
  width : s.reg 145 = word b cols
  scratch : s.reg 146 = word b scratch
  one : s.reg 147 = word b 1

/-- Ready for the packed call and the subsequent patch. The q-fold left
operand is taken from its resident broadcast layout, not lane-packed
from any scalar width. The right panel uses the runtime packet start. -/
theorem exec (A : Call.Args s off bank scale X Y r C.history.length cols)
    (P : Params s pL sL pR sR first dst stride scratch r cols)
    (RA : Room b pL (off.val+X*q) sL (C.history.length*q) r (C.history.length*q))
    (RB : Room b (pR+first*q) (off.val+Y*q) sR (cols*q) C.history.length (cols*q))
    (sep : Separated (off.val+X*q) (C.history.length*q) r (C.history.length*q)
      (pR+first*q) (off.val+Y*q) sR (cols*q) C.history.length (cols*q))
    (left : ∀ (i : Fin r) (k : Fin C.history.length) (l : Fin b), l.val < freq →
      Enc (Image.codec e) s (word b (pL+i.val*sL+k.val*q)) l (C.left i k))
    (right : ∀ (k : Fin C.history.length) (j : Fin cols) (l : Fin b), l.val < freq →
      Enc (Image.codec e) s (word b (pR+first*q+k.val*sR+j.val*q)) l (rightOperand C first freq cols l k j)) :
    ∃ t, Exec (code q) s (ticks q r C.history.length cols) t ∧
      Call.Args t off bank scale X Y r C.history.length cols ∧
      PatchArgs t (dst+first*q) stride scratch r cols ∧
      (∀ (l : Fin b), l.val < freq → Call.InMatrix e t off l X C.left ∧
        Call.InMatrix e t off l Y (rightOperand C first freq cols l)) ∧
      (∀ z : Reg, 199 ≤ z.val → t.reg z = s.reg z) ∧
      (∀ x : Word b, (x.val < off.val+X*q ∨ off.val+X*q+r*(C.history.length*q) ≤ x.val) →
        (x.val < off.val+Y*q ∨ off.val+Y*q+C.history.length*(cols*q) ≤ x.val) →
        t.mem x = s.mem x) := by
  let v := execute (setup q) s
  have lwidth : v.reg 185 = word b (C.history.length*q) := by
    change Bin.eval .mul (s.reg 128) (word b q) = _
    rw [A.inner,wMul]
  have rwidth : v.reg 196 = word b (cols*q) := by
    change Bin.eval .mul (s.reg 129) (word b q) = _
    rw [A.columns,wMul]
  have panel : v.reg 198 = word b (first*q) := by
    change Bin.eval .mul (s.reg 205) (word b q) = _
    rw [P.packet,wMul]
  have Al : Ready v pL (off.val+X*q) sL (C.history.length*q) r (C.history.length*q) :=
    ⟨P.left,by
        change Bin.eval .add (s.reg 255) (Bin.eval .mul (s.reg 124) (word b q)) = _
        rw [A.offset,A.left,wMul,← word_round off,wAdd,word_round],
      P.left_stride,lwidth,A.rows,lwidth,rfl⟩
  have Ar : RightArgs v (pR+first*q) (off.val+Y*q) sR (cols*q) C.history.length (cols*q) :=
    ⟨by change Bin.eval .add (s.reg 191) (v.reg 198) = _; rw [P.right,panel,wAdd],by
      change Bin.eval .add (s.reg 255) (Bin.eval .mul (s.reg 125) (word b q)) = _
      rw [A.offset,A.right,wMul,← word_round off,wAdd,word_round],
     P.right_stride,rwidth,A.inner,rwidth⟩
  obtain ⟨t,run,L,R,frame⟩ := resident e C Al Ar RA RB sep left right
  have pre : Exec (block (setup q)) s 20 v := block_exec _ _
  have restore (z : Reg) (hz : z.val ≤ 136 ∨ z = 255 ∨ 199 ≤ z.val) :
      t.reg z = s.reg z := by
    have hs : z.val ≤ 179 ∨ 196 < z.val := by rcases hz with h|h|h <;> first | omega | subst z; decide
    exact (Rows.saved run z (gather_saves z hs)).trans (Rows.saved pre z (setup_saves z hz))
  have dstPtr : v.reg 140 = word b (dst+first*q) := by
    change Bin.eval .add (s.reg 212) (v.reg 198) = _
    rw [P.base,panel,wAdd]
  have saved (z : Reg) (hz : z.val ≤ 179) : t.reg z = v.reg z :=
    Rows.saved run z (gather_saves z (Or.inl hz))
  refine ⟨t,?_,?_,?_,?_,fun z hz => restore z (Or.inr (Or.inr hz)),?_⟩
  · unfold code ticks
    rw [show 28+9*(r+C.history.length)+7*q*(r*C.history.length+C.history.length*cols) =
      20+(8+9*(r+C.history.length)+7*q*(r*C.history.length+C.history.length*cols)) by omega]
    exact .seq pre run
  · constructor
    all_goals
      rw [restore _ (by decide)]
      first | exact A.offset | exact A.alphabet | exact A.scale | exact A.left | exact A.right |
        exact A.rows | exact A.inner | exact A.columns
  · exact ⟨(saved 140 (by decide)).trans dstPtr,(saved 142 (by decide)).trans P.stride,
      (saved 144 (by decide)).trans P.rows,(saved 145 (by decide)).trans P.cols,
      (saved 146 (by decide)).trans P.scratch,(saved 147 (by decide)).trans rfl⟩
  · intro l hl
    exact ⟨fun i j => L i j l hl,fun i j => R i j l hl⟩
  · intro x hL hR
    apply frame x
    · intro i hi
      have hm := Nat.mul_le_mul_right (C.history.length*q) (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at hm
      omega
    · intro i hi
      have hm := Nat.mul_le_mul_right (cols*q) (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at hm
      omega

end WMI.PivotCache.GatherReady
