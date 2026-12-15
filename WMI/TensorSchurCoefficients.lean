import WMI.TensorSchurRows
import WMI.TensorGaussImage

/-! Fixed scalar multiplication of the left skinny block by the right
half of the native augmented inverse. No packed inverse or copied
minor is required. All output is dense scalar codewords. -/
namespace WMI.TensorPrune.SchurCoefficients
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
open scoped BigOperators
variable {F : Type} [Field F] {b q p a d m k mul sub : ℕ} {s t : State b} {e : F ≃ Fin q}

def setup (e : F ≃ Fin q) : List Op :=
  [.mov 125 120,.mov 126 122,.mov 127 123,.alu .add 128 121 124,.alu .add 133 124 124,
   .lit 135 q,.lit 136 1,.lit 140 (e 0).val]
def rowPrep : List Op := [.mov 141 124,.mov 142 128]
def rowEnd : List Op := [.alu .add 125 125 124,.alu .sub 127 127 136]
def row : Cmd := .seq (block rowPrep) (.seq SchurRows.line (block rowEnd))
def table : Cmd := .loop 127 row
def command (e : F ≃ Fin q) : Cmd := .branch 124 (.seq (block (setup e)) table) .skip

def loopTicks (m k : ℕ) := 1+(7+(15+15*k)*k)*m
def ticks (m k : ℕ) := if k=0 then 1 else 10+loopTicks m k

structure Entry (s : State b) (p a d m k mul sub : ℕ) : Prop where
  left : s.reg 120=word b p
  augmented : s.reg 121=word b a
  destination : s.reg 122=word b d
  height : s.reg 123=word b m
  width : s.reg 124=word b k
  mul : s.reg 174=word b mul
  sub : s.reg 175=word b sub

structure Active (e : F ≃ Fin q) (s : State b) (p a d m k mul sub : ℕ) : Prop where
  stable : SchurRows.Static e s p k (2*k) mul sub
  right : s.reg 128=word b (a+k)
  target : s.reg 126=word b d
  height : s.reg 127=word b m

structure Room (b q p a d m k mul sub : ℕ) : Prop where
  left : p+m*k≤d
  right : a+k*(2*k)≤d
  fits : d+m*k≤2^b
  rows : m<2^b
  width : k<2^b
  mul : mul+q*q≤d
  sub : sub+q*q≤d

def Image (e : F ≃ Fin q) (s : State b) (p : ℕ) (A : Matrix (Fin m) (Fin k) F) : Prop :=
  ∀ i j, s.mem (word b (p+i.val*k+j.val))=enc e b (A i j)

def Right (e : F ≃ Fin q) (s : State b) (a : ℕ) (J : Matrix (Fin k) (Fin k) F) : Prop :=
  ∀ i j, s.mem (word b (a+k+j.val+i.val*(2*k)))=enc e b (J i j)

omit [Field F] in
theorem of_augmented {A J : Matrix (Fin k) (Fin k) F}
    (H : GaussImage.Holds e s a A J) : Right e s a J := by
  intro i j
  have h := H i ((j.natAdd k).cast (by omega))
  rw [GaussImage.block_right] at h
  simpa only [Fin.val_cast,Fin.val_natAdd,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem ready (A : Entry s p a d m k mul sub) :
    let u := execute (setup e) s
    Active e u p a d m k mul sub ∧ u.mem=s.mem := by
  intro u
  have hp : u.reg 133=word b (2*k) := by
    change Bin.eval .add (s.reg 124) (s.reg 124)=_
    rw [A.width,wAdd,Nat.two_mul]
  have hJ : u.reg 128=word b (a+k) := by
    change Bin.eval .add (s.reg 121) (s.reg 124)=_
    rw [A.augmented,A.width,wAdd]
  exact ⟨⟨⟨A.left,A.width,hp,rfl,rfl,rfl,A.mul,A.sub⟩,hJ,A.destination,A.height⟩,rfl⟩

private theorem line_mem {n : ℕ} (R : Room b q p a d (n+1) k mul sub) :
    SchurRows.Room b q p k (2*k) mul sub (a+k) d k := by
  obtain ⟨hl,hr,hf,_,hk,hm,hs⟩ := R
  rw [Nat.succ_mul] at hl hf
  refine ⟨by omega,?_,by omega,hk,hk,hm,hs⟩
  intro i hi j hj
  have ha := Nat.mul_le_mul_right (2*k) (show i+1≤k by omega)
  rw [Nat.succ_mul] at ha
  omega

theorem row_saves (z : Reg) (hz : z.val<125 ∨ 142<z.val) : Rows.saves z row=true := by
  have hn (r : Reg) (hr : 125≤r.val∧r.val≤142) : z≠r := by
    intro h; subst r;omega
  have H : SchurRows.Preserved z := ⟨.inl (by omega),hn 126 (by decide),hn 141 (by decide),hn 142 (by decide)⟩
  simp [row,rowPrep,rowEnd,block,Rows.saves,Rows.silent,SchurRows.line_saves z H,
    hn 125 (by decide),hn 127 (by decide),hn 141 (by decide),hn 142 (by decide)]

theorem saves (e : F ≃ Fin q) (z : Reg) (hz : z.val<125 ∨ 142<z.val) :
    Rows.saves z (command e)=true := by
  have hn (r : Reg) (hr : 125≤r.val∧r.val≤142) : z≠r := by
    intro h; subst r;omega
  simp [command,table,setup,Rows.saves,Rows.silent,block,row_saves z hz,
    hn 125 (by decide),hn 126 (by decide),hn 127 (by decide),hn 128 (by decide),
    hn 133 (by decide),hn 135 (by decide),hn 136 (by decide),hn 140 (by decide)]

theorem one_row {n : ℕ} (A : Active e s p a d (n+1) k mul sub)
    (R : Room b q p a d (n+1) k mul sub) (T : SchurDot.Tables e s mul sub)
    (X : Fin k → F) (J : Matrix (Fin k) (Fin k) F)
    (HX : ∀ j, s.mem (word b (p+j.val))=enc e b (X j))
    (HJ : Right e s a J) :
    ∃ t, Exec row s (5+(15+15*k)*k) t ∧ Active e t (p+k) a (d+k) n k mul sub ∧
      Row.Frame s t d k ∧
      ∀ j, t.mem (word b (d+j.val))=enc e b (∑ i, X i*J i j) := by
  let u := execute rowPrep s
  have Au : SchurRows.Args e u p k (2*k) mul sub (a+k) d k :=
    ⟨⟨A.stable.left,A.stable.width,A.stable.stride,A.stable.one,A.stable.size,A.stable.zero,A.stable.mul,A.stable.sub⟩,A.right,A.target,A.stable.width⟩
  have um : u.mem=s.mem := rfl
  obtain ⟨v,hv,Bv,fr,img⟩ := SchurRows.exec Au (T.keep um) (line_mem R) X J
    (fun i => (congrFun um _).trans (HX i)) (fun i j => (congrFun um _).trans (HJ i j))
  have h127 : v.reg 127=word b (n+1) :=
    (Rows.saved hv 127 (SchurRows.line_saves 127 (by unfold SchurRows.Preserved; decide))).trans A.height
  have h128 : v.reg 128=word b (a+k) :=
    (Rows.saved hv 128 (SchurRows.line_saves 128 (by unfold SchurRows.Preserved; decide))).trans A.right
  let t := execute rowEnd v
  have hmem : t.mem=v.mem := rfl
  refine ⟨t,?_,⟨⟨?_,Bv.saved.width,Bv.saved.stride,Bv.saved.one,Bv.saved.size,
    Bv.saved.zero,Bv.saved.mul,Bv.saved.sub⟩,h128,Bv.out,?_⟩,?_,?_⟩
  · rw [show 5+(15+15*k)*k=2+(SchurRows.bill k k+2) by unfold SchurRows.bill;omega]
    exact .seq (block_exec _ _) (.seq hv (block_exec _ _))
  · change Bin.eval .add (v.reg 125) (v.reg 124)=_
    rw [Bv.saved.left,Bv.saved.width,wAdd]
  · change Bin.eval .sub (v.reg 127) (v.reg 136)=_
    rw [h127,Bv.saved.one,wSub R.rows (by omega)]
    rfl
  · intro z hz
    exact (congrFun hmem _).trans (fr z hz)
  · intro j
    exact (congrFun hmem _).trans (img j)

theorem exec_table (A : Active e s p a d m k mul sub) (R : Room b q p a d m k mul sub)
    (T : SchurDot.Tables e s mul sub)
    (X : Matrix (Fin m) (Fin k) F) (J : Matrix (Fin k) (Fin k) F)
    (HX : Image e s p X) (HJ : Right e s a J) :
    ∃ t, Exec table s (loopTicks m k) t ∧ Row.Frame s t d (m*k) ∧ Image e t d (X*J) := by
  induction m generalizing s p d with
  | zero => exact ⟨s,by simpa [table,loopTicks] using (Exec.stop A.height : Exec (.loop 127 _) s 1 s),
      fun _ _ => rfl,fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨u,hu,Au,uf,ui⟩ := one_row A R T (X 0) J (fun j => by simpa using HX 0 j) HJ
    have hL := R.left
    have hR := R.right
    have hF := R.fits
    rw [Nat.succ_mul] at hL hF
    have Ru : Room b q (p+k) a (d+k) m k mul sub :=
      ⟨by omega,by omega,by omega,by have := R.rows;omega,R.width,
       by have := R.mul;omega,by have := R.sub;omega⟩
    have Tu := SchurRows.tables_before (by omega) R.mul R.sub uf T
    let X' : Matrix (Fin m) (Fin k) F := fun i j => X i.succ j
    have Xu : Image e u (p+k) X' := by
      intro i j
      have hb := Nat.mul_le_mul_right k (show i.val+1≤m by have := i.isLt;omega)
      rw [Nat.succ_mul] at hb
      have hj := j.isLt
      have he : p+k+i.val*k+j.val=p+i.succ.val*k+j.val := by rw [Fin.val_succ,Nat.succ_mul];omega
      rw [SchurRows.read_before (by omega) (by omega) uf,he]
      exact HX i.succ j
    have Ju : Right e u a J := by
      intro i j
      have hb := Nat.mul_le_mul_right (2*k) (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at hb
      rw [SchurRows.read_before (by omega) (by have := j.isLt;omega) uf]
      exact HJ i j
    obtain ⟨t,ht,tf,ti⟩ := ih Au Ru Tu X' Xu Ju
    have ht' : Exec table s (loopTicks (m+1) k) t := by
      rw [show loopTicks (m+1) k=1+(5+(15+15*k)*k)+1+loopTicks m k by unfold loopTicks;ring]
      exact .more (A.height ▸ wNonzero R.rows (by omega)) hu ht
    refine ⟨t,ht',?_,?_⟩
    · intro z hz
      rw [Nat.succ_mul] at hz
      exact (tf z (by omega)).trans (uf z (by omega))
    · intro i j
      refine Fin.cases ?_ (fun v => ?_) i
      · simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero]
        rw [tf _ (.inl (by rw [word_exact (by have := j.isLt;omega)];have := j.isLt;omega))]
        simpa only [Matrix.mul_apply] using ui j
      · have he : d+v.succ.val*k+j.val=d+k+v.val*k+j.val := by rw [Fin.val_succ,Nat.succ_mul];omega
        rw [he]
        have h := ti v j
        change t.mem (word b (d+k+v.val*k+j.val))=enc e b ((X'*J) v j) at h
        rw [Matrix.mul_apply] at h ⊢
        exact h

theorem exec (e : F ≃ Fin q) (A : Entry s p a d m k mul sub) (R : Room b q p a d m k mul sub)
    (T : SchurDot.Tables e s mul sub)
    (X : Matrix (Fin m) (Fin k) F) (J : Matrix (Fin k) (Fin k) F)
    (HX : Image e s p X) (HJ : Right e s a J) :
    ∃ t, Exec (command e) s (ticks m k) t ∧ Row.Frame s t d (m*k) ∧ Image e t d (X*J) := by
  by_cases h : k=0
  · subst k
    refine ⟨s,?_,fun _ _ => rfl,fun i j=>j.elim0⟩
    simpa [ticks,command] using (Exec.no A.width Exec.skip : Exec (.branch 124 _ .skip) s 1 s)
  · let u := execute (setup e) s
    obtain ⟨A',hm⟩ := ready (e:=e) A
    change Active e u p a d m k mul sub at A'
    change u.mem=s.mem at hm
    obtain ⟨t,ht,fr,img⟩ := exec_table A' R (T.keep hm) X J
      (fun i j => (congrFun hm _).trans (HX i j)) (fun i j => (congrFun hm _).trans (HJ i j))
    refine ⟨t,?_,fun z hz => (fr z hz).trans (congrFun hm _),img⟩
    rw [show ticks m k=1+(8+loopTicks m k)+1 by simp only [ticks,ite_eq_right h];omega]
    exact .yes (A.width ▸ wNonzero R.width (Nat.pos_of_ne_zero h)) (.seq (block_exec _ _) ht)

theorem bound (m k : ℕ) : ticks m k ≤ 11+37*m*k*k := by
  unfold ticks loopTicks
  split
  · omega
  · rename_i hn
    have h1 : 1≤k := Nat.pos_of_ne_zero hn
    have h2 : k≤k*k := Nat.le_mul_of_pos_left k h1
    have h3 : 1≤k*k := h1.trans h2
    have h4 : 7+(15+15*k)*k ≤ 37*(k*k) := by
      rw [Nat.add_mul,Nat.mul_assoc]
      omega
    have hh := Nat.mul_le_mul_right m h4
    rw [show 37*(k*k)*m=37*m*k*k by ring] at hh
    omega

theorem compiled (e : F ≃ Fin q) (A : Entry s p a d m k mul sub) (R : Room b q p a d m k mul sub)
    (T : SchurDot.Tables e s mul sub) (X : Matrix (Fin m) (Fin k) F)
    (J : Matrix (Fin k) (Fin k) F) (HX : Image e s p X) (HJ : Right e s a J)
    (pc : (command e).span<2^b) :
    ∃ t, RAM.run (compile (command e)) (ticks m k+1) (word b 0) s=some t ∧
      Row.Frame s t d (m*k) ∧ Image e t d (X*J) ∧
      (∀ z : Reg, (z.val<125 ∨ 142<z.val) → t.reg z=s.reg z) := by
  obtain ⟨t,h,fr,img⟩ := exec e A R T X J HX HJ
  exact ⟨t,h.run_compile pc,fr,img,fun z hz => Rows.saved h z (saves e z hz)⟩

end WMI.TensorPrune.SchurCoefficients
