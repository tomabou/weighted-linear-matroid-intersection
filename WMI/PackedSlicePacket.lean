import WMI.PackedSliceBits

/-! # Actual aligned field planes for a shifted packet -/
namespace WMI.Packed.Slice
open WMI.RAM WMI.Packed.Walk WMI.PivotCache
variable {b q x y d off L : ℕ} {s t : State b}

def maskOps : List Op := [.alu .shl 182 186 184,.alu .sub 182 182 186]

def planeOps : List Op :=
  [.load 190 187,.load 192 191,.alu .shr 190 190 183,.alu .band 190 190 182,
   .alu .shl 192 192 184,.alu .bor 190 190 192,.store 188 190,
   .alu .add 187 187 186,.alu .add 191 191 186,.alu .add 188 188 186,.alu .sub 185 185 186]

def loop : Cmd := .loop 185 (block planeOps)

def packet : Cmd := .seq (block maskOps) loop

structure Args (s : State b) (q x y d off L : ℕ) : Prop where
  first : s.reg 187=word b x
  second : s.reg 191=word b y
  dest : s.reg 188=word b d
  left : s.reg 185=word b q
  one : s.reg 186=word b 1
  shift1 : s.reg 183=word b off
  shift2 : s.reg 184=word b (L-off)

structure Room (b q x y d off L : ℕ) : Prop where
  firstLow : x+q≤d
  secondLow : y+q≤d
  endFit : d+q≤2^b
  planesFit : q<2^b
  width : L≤b
  offset : off<L

private theorem next (A : Args s (q+1) x y d off L) (fit : q+1<2^b) :
    Args (execute planeOps s) q (x+1) (y+1) (d+1) off L := by
  constructor
  · change Bin.eval .add (s.reg 187) (s.reg 186)=_
    rw [A.first,A.one,wAdd]
  · change Bin.eval .add (s.reg 191) (s.reg 186)=_
    rw [A.second,A.one,wAdd]
  · change Bin.eval .add (s.reg 188) (s.reg 186)=_
    rw [A.dest,A.one,wAdd]
  · change Bin.eval .sub (s.reg 185) (s.reg 186)=_
    rw [A.left,A.one,wSub fit (by omega)]
    rfl
  · exact A.one
  · exact A.shift1
  · exact A.shift2

private theorem step_mem (A : Args s q x y d off L) (h : s.reg 182=low b (L-off)) :
    (execute planeOps s).mem =
      (s.write (word b d) (blend (s.mem (word b x)) (s.mem (word b y)) off L)).mem := by
  change (s.write (s.reg 188)
    (Bin.eval .bor (Bin.eval .band (Bin.eval .shr (s.mem (s.reg 187)) (s.reg 183)) (s.reg 182))
      (Bin.eval .shl (s.mem (s.reg 191)) (s.reg 184)))).mem=_
  rw [A.dest,A.first,A.second,A.shift1,A.shift2,h]
  rfl

theorem loop_exec (A : Args s q x y d off L) (h : s.reg 182=low b (L-off))
    (R : Room b q x y d off L) :
    ∃ t, Exec loop s (1+13*q) t ∧ Args t 0 (x+q) (y+q) (d+q) off L ∧
      PivotCache.Gather.Outside s t d q ∧
      ∀ j<q, t.mem (word b (d+j)) =
        blend (s.mem (word b (x+j))) (s.mem (word b (y+j))) off L := by
  induction q generalizing s x y d with
  | zero =>
    exact ⟨s,.stop A.left,by simpa using A,fun _ _ => rfl,
      fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ q ih =>
    let u := execute planeOps s
    have hx := R.firstLow
    have hy := R.secondLow
    have hf := R.endFit
    have hq := R.planesFit
    have mem := step_mem A h
    have wd := word_exact (b:=b) (show d<2^b by omega)
    have outside (a : Word b) (ha : a.val≠d) : u.mem a=s.mem a := by
      rw [mem]
      apply State.write_ne _ _
      intro he
      rw [he,wd] at ha
      exact ha rfl
    obtain ⟨t,hr,A',fr,data⟩ := ih (next A hq) h
      ⟨by omega,by omega,by omega,by omega,R.width,R.offset⟩
    have run : Exec loop s (1+13*(q+1)) t := by
      rw [show 1+13*(q+1)=1+planeOps.length+1+(1+13*q) by simp [planeOps];omega]
      exact .more (A.left ▸ wNonzero hq q.succ_pos) (block_exec _ _) hr
    refine ⟨t,run,?_,?_,?_⟩
    · rw [show x+(q+1)=x+1+q by omega,show y+(q+1)=y+1+q by omega,
        show d+(q+1)=d+1+q by omega]
      exact A'
    · intro a ha
      exact (fr a (by omega)).trans (outside a (by omega))
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        rw [fr _ (Or.inl (by rw [wd];omega)),mem,State.write_eq]
      | succ j =>
        rw [show d+(j+1)=d+1+j by omega,data _ (by omega),
          show x+1+j=x+(j+1) by omega,show y+1+j=y+(j+1) by omega]
        rw [outside _ (by rw [word_exact (by omega)];omega),
          outside _ (by rw [word_exact (by omega)];omega)]

theorem packet_exec (A : Args s q x y d off L) (R : Room b q x y d off L) :
    ∃ t, Exec packet s (3+13*q) t ∧ Args t 0 (x+q) (y+q) (d+q) off L ∧
      PivotCache.Gather.Outside s t d q ∧
      ∀ j<q, t.mem (word b (d+j)) =
        blend (s.mem (word b (x+j))) (s.mem (word b (y+j))) off L := by
  let u := execute maskOps s
  have hm : u.reg 182=low b (L-off) := by
    change Bin.eval .sub (Bin.eval .shl (s.reg 186) (s.reg 184)) (s.reg 186)=_
    rw [A.one,A.shift2,makeLow (by have := R.offset; have := R.width;omega) (by
      have := R.width;omega)]
  obtain ⟨t,hr,A',fr,data⟩ := loop_exec
    (show Args u q x y d off L from ⟨A.first,A.second,A.dest,A.left,A.one,A.shift1,A.shift2⟩) hm R
  refine ⟨t,?_,A',fr,data⟩
  rw [show 3+13*q=maskOps.length+(1+13*q) by simp [maskOps];omega]
  exact .seq (block_exec _ _) hr

theorem packet_saves (z : Reg) (h : z.val<182 ∨ 192<z.val) :
    Rows.saves z packet=true := by
  have ne (x : Reg) (hx : 182≤x.val ∧ x.val≤192) : z≠x := by intro eq;subst x;omega
  simp [packet,maskOps,loop,planeOps,block,Rows.saves,Rows.silent,
    ne 182 (by decide),ne 185 (by decide),ne 187 (by decide),ne 188 (by decide),
    ne 190 (by decide),ne 191 (by decide),ne 192 (by decide)]

variable {F : Type} {e : F ≃ Fin q}

theorem encoded {fx fy : Fin b → F} (i : Fin b) (hi : i.val<L)
    (R : Room b q x y d off L)
    (data : ∀ j<q, t.mem (word b (d+j)) =
      blend (s.mem (word b (x+j))) (s.mem (word b (y+j))) off L)
    (left : ∀ j : Fin b, j.val<L → Enc (Image.codec e) s (word b x) j (fx j))
    (right : ∀ j : Fin b, j.val<L → Enc (Image.codec e) s (word b y) j (fy j)) :
    Enc (Image.codec e) t (word b d) i
      (if h : i.val<L-off then fx ⟨off+i.val,by have := R.width;omega⟩
       else fy ⟨i.val-(L-off),by omega⟩) := by
  intro a
  change (t.mem (Bin.eval .add (word b d) (word b (e a).val))).val.testBit i.val=true ↔ _
  rw [wAdd,data _ (e a).isLt,blend_bit _ _ i R.offset R.width]
  by_cases hi' : i.val<L-off
  · rw [ite_eq_left hi',dite_eq_left hi']
    let j : Fin b := ⟨off+i.val,by have := R.width;omega⟩
    have hk : j.val<L := by change off+i.val<L;omega
    have h := left j hk a
    change (s.mem (Bin.eval .add (word b x) (word b (e a).val))).val.testBit j.val=true ↔ a=fx j at h
    rwa [wAdd] at h
  · rw [ite_eq_right hi',dite_eq_right hi']
    let j : Fin b := ⟨i.val-(L-off),by omega⟩
    have hk : j.val<L := by change i.val-(L-off)<L;omega
    have h := right j hk a
    change (s.mem (Bin.eval .add (word b y) (word b (e a).val))).val.testBit j.val=true ↔ a=fy j at h
    rwa [wAdd] at h

end WMI.Packed.Slice

