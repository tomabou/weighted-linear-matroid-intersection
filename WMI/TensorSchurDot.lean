import WMI.TensorRow
import WMI.PivotField
import WMI.PackedRows

/-! The read-only strided scalar dot kernel for skinny Schur coefficients.
Registers contain actual RAM codewords; neither dot product nor negation is
an atomic machine instruction. Only two resident field ROMs are read. -/
namespace WMI.TensorPrune.SchurDot
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
open scoped BigOperators
variable {F : Type} [Field F] {b q : ℕ} {s t : State b} {e : F ≃ Fin q}

def body : List Op :=
  [.load 137 130,.load 138 131,
   .alu .mul 139 135 137,.alu .add 139 174 139,.alu .add 139 139 138,.load 137 139,
   .alu .mul 139 135 134,.alu .add 139 175 139,.alu .add 139 139 137,.load 134 139,
   .alu .add 130 130 136,.alu .add 131 131 133,.alu .sub 132 132 136]

def loop : Cmd := .loop 132 (block body)

def negate : List Op :=
  [.alu .mul 139 135 140,.alu .add 139 175 139,.alu .add 139 139 134,.load 134 139]

structure Args (e : F ≃ Fin q) (s : State b) (p r k stride mul sub : ℕ) (a : F) : Prop where
  left : s.reg 130 = word b p
  right : s.reg 131 = word b r
  count : s.reg 132 = word b k
  stride : s.reg 133 = word b stride
  acc : s.reg 134 = enc e b a
  size : s.reg 135 = word b q
  one : s.reg 136 = word b 1
  mul : s.reg 174 = word b mul
  sub : s.reg 175 = word b sub

structure Tables (e : F ≃ Fin q) (s : State b) (mul sub : ℕ) : Prop where
  times : Table e (·*·) s mul
  minus : Table e (·-·) s sub

theorem Tables.keep {mul sub : ℕ} (T : Tables e s mul sub) (h : t.mem=s.mem) :
    Tables e t mul sub :=
  ⟨fun a c => (congrFun h _).trans (T.times a c),fun a c => (congrFun h _).trans (T.minus a c)⟩

theorem saves (z : Reg) (h : (z.val<130 ∨ 139<z.val) ∨ z=133 ∨ z=135 ∨ z=136) :
    Rows.saves z loop=true := by
  have hn (r : Reg) (w : 130≤r.val ∧ r.val≤139 ∧ r≠133 ∧ r≠135 ∧ r≠136) :
      z≠r := by
    intro hz; subst r
    rcases h with (hl|hr)|rfl|rfl|rfl
    · omega
    · omega
    · exact w.2.2.1 rfl
    · exact w.2.2.2.1 rfl
    · exact w.2.2.2.2 rfl
  simp [loop,body,block,Rows.saves,Rows.silent,hn 130 (by decide),hn 131 (by decide),
    hn 132 (by decide),hn 134 (by decide),hn 137 (by decide),hn 138 (by decide),hn 139 (by decide)]

theorem negate_saves (z : Reg) (h₁ : z≠134) (h₂ : z≠139) :
    Rows.saves z (block negate)=true := by
  simp [negate,block,Rows.saves,Rows.silent,h₁,h₂]

private theorem step {p r k d mul sub : ℕ} {a x y : F}
    (R : Args e s p r (k+1) d mul sub a) (T : Tables e s mul sub)
    (X : s.mem (word b p)=enc e b x) (Y : s.mem (word b r)=enc e b y)
    (hk : k+1<2^b) : let u := execute body s
    Args e u (p+1) (r+d) k d mul sub (a-x*y) ∧ u.mem=s.mem := by
  intro u
  let atM := Bin.eval .add (Bin.eval .add (s.reg 174)
    (Bin.eval .mul (s.reg 135) (s.mem (s.reg 130)))) (s.mem (s.reg 131))
  have hM : s.mem atM = enc e b (x*y) := by
    unfold atM
    rw [R.mul,R.size,R.left,R.right,X,Y]
    simp only [enc,wAdd,wMul]
    exact T.times x y
  refine ⟨⟨?_,?_,?_,R.stride,?_,R.size,R.one,R.mul,R.sub⟩,rfl⟩
  · change Bin.eval .add (s.reg 130) (s.reg 136)=_
    rw [R.left,R.one,wAdd]
  · change Bin.eval .add (s.reg 131) (s.reg 133)=_
    rw [R.right,R.stride,wAdd]
  · change Bin.eval .sub (s.reg 132) (s.reg 136)=_
    rw [R.count,R.one,wSub hk (by omega)]
    rfl
  · change s.mem (Bin.eval .add (Bin.eval .add (s.reg 175) (Bin.eval .mul (s.reg 135) (s.reg 134))) (s.mem atM))=_
    rw [hM,R.sub,R.size,R.acc]
    simp only [enc,wAdd,wMul]
    exact T.minus a (x*y)

theorem exec {p r k d mul sub : ℕ} {a : F} (R : Args e s p r k d mul sub a)
    (T : Tables e s mul sub) (hk : k<2^b) (X Y : Fin k → F)
    (HX : ∀ i, s.mem (word b (p+i.val))=enc e b (X i))
    (HY : ∀ i, s.mem (word b (r+i.val*d))=enc e b (Y i)) :
    ∃ t, Exec loop s (1+15*k) t ∧
      t.reg 134=enc e b (a-∑ i, X i*Y i) ∧ t.mem=s.mem := by
  induction k generalizing s a p r with
  | zero =>
    refine ⟨s,by simpa [loop] using (Exec.stop R.count : Exec (.loop 132 _) s 1 s),?_,rfl⟩
    simpa using R.acc
  | succ k ih =>
    let u := execute body s
    obtain ⟨U,hU⟩ := step R T (by simpa using HX 0) (by simpa using HY 0) hk
    change Args e u (p+1) (r+d) k d mul sub (a-X 0*Y 0) at U
    change u.mem=s.mem at hU
    have HX' (i : Fin k) : u.mem (word b (p+1+i.val))=enc e b (X i.succ) := by
      rw [hU]
      simpa only [Fin.val_succ,Nat.add_assoc,Nat.add_comm 1] using HX i.succ
    have HY' (i : Fin k) : u.mem (word b (r+d+i.val*d))=enc e b (Y i.succ) := by
      rw [hU]
      simpa only [Fin.val_succ,Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.add_comm d] using HY i.succ
    obtain ⟨t,run,val,mem⟩ := ih U (T.keep hU) (by omega) (X ∘ Fin.succ) (Y ∘ Fin.succ) HX' HY'
    refine ⟨t,?_,?_,mem.trans hU⟩
    · rw [show 1+15*(k+1)=1+13+1+(1+15*k) by omega]
      exact .more (R.count ▸ wNonzero hk (by omega)) (block_exec _ _) run
    · rw [Fin.sum_univ_succ,←sub_sub]
      exact val

theorem negate_exec {sub : ℕ} {x : F}
    (hZ : s.reg 140=enc e b 0) (hA : s.reg 134=enc e b (0-x))
    (hS : s.reg 175=word b sub) (hq : s.reg 135=word b q)
    (T : Table e (·-·) s sub) :
    let v := execute negate s
    Exec (block negate) s 4 v ∧ v.reg 134=enc e b x ∧ v.mem=s.mem := by
  intro v
  refine ⟨block_exec _ _,?_,rfl⟩
  change s.mem (Bin.eval .add (Bin.eval .add (s.reg 175) (Bin.eval .mul (s.reg 135) (s.reg 140))) (s.reg 134))=_
  rw [hS,hq,hZ,hA]
  simp only [enc,wAdd,wMul]
  simpa [address,enc] using T 0 (0-x)

end WMI.TensorPrune.SchurDot
