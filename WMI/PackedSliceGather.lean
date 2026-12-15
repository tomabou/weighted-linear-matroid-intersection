import WMI.PackedSliceRow

/-! # A packed target interval for an arbitrary chronological source list -/
namespace WMI.Packed.Slice
open WMI.RAM WMI.Packed.Walk WMI.PivotCache
variable {b q src select ss dst off L h p : ℕ}
  {s t : State b} {ids : ℕ → ℕ}

def sourceStart : List Op :=
  [.load 198 200,.alu .mul 187 198 201,.alu .add 187 199 187,
   .alu .add 191 187 193,.mov 188 205,.mov 194 203]

def sourceBump : List Op := [.mov 205 188,.alu .add 200 200 186,.alu .sub 202 202 186]
def source : Cmd := .seq (block sourceStart) (.seq row (block sourceBump))
def gather : Cmd := .loop 202 source
def gatherCost (q h p : ℕ) := 1+h*(11+rowCost q p)

structure GatherArgs (s : State b) (q src select ss dst off L h p : ℕ) : Prop where
  first : s.reg 199=word b src
  table : s.reg 200=word b select
  stride : s.reg 201=word b ss
  left : s.reg 202=word b h
  packets : s.reg 203=word b p
  dest : s.reg 205=word b dst
  qword : s.reg 193=word b q
  one : s.reg 186=word b 1
  shift1 : s.reg 183=word b off
  shift2 : s.reg 184=word b (L-off)

structure GatherRoom (b q src select ss dst off L h p : ℕ) (ids : ℕ → ℕ) : Prop where
  qFit : q<2^b
  rowsFit : h<2^b
  packetsFit : p<2^b
  bound : dst+h*(p*q)≤2^b
  indicesLow : select+h≤dst
  sourceLow : ∀ i<h, src+ids i*ss+(p+1)*q≤dst
  lanes : L≤b
  off : off<L

theorem gather_saves (z : Reg) (hz : z.val<182 ∨ 205<z.val) :
    Rows.saves z gather=true := by
  have ne (x : Reg) (hx : 187≤x.val ∧ x.val≤205) : z≠x := by
    intro eq;subst x;omega
  have hs := row_saves z (by
    rcases hz with h|h
    · exact Or.inl h
    · exact Or.inr ⟨by omega,ne 194 (by decide)⟩)
  simp [gather,source,sourceStart,sourceBump,block,Rows.saves,Rows.silent,hs,
    ne 187 (by decide),ne 188 (by decide),ne 191 (by decide),ne 194 (by decide),
    ne 198 (by decide),ne 200 (by decide),ne 202 (by decide),ne 205 (by decide)]

theorem gather_exec (A : GatherArgs s q src select ss dst off L h p)
    (R : GatherRoom b q src select ss dst off L h p ids)
    (I : IndexCopy.Index s select h ids) :
    ∃ t, Exec gather s (gatherCost q h p) t ∧
      GatherArgs t q src (select+h) ss (dst+h*(p*q)) off L 0 p ∧
      Gather.Outside s t dst (h*(p*q)) ∧
      ∀ i<h, ∀ j<p, ∀ z<q, t.mem (word b (dst+i*(p*q)+j*q+z)) =
        blend (s.mem (word b (src+ids i*ss+j*q+z))) (s.mem (word b (src+ids i*ss+(j+1)*q+z))) off L := by
  induction h generalizing s select dst ids with
  | zero =>
    exact ⟨s,by simpa [gather,gatherCost] using (.stop A.left : Exec (.loop 202 _) s 1 s),
      by simpa using A,fun _ _ => rfl,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ h ih =>
    let v := execute sourceStart s
    let x := src+ids 0*ss
    have hSrc : v.reg 187=word b x := by
      change Bin.eval .add (s.reg 199) (Bin.eval .mul (s.mem (s.reg 200)) (s.reg 201))=_
      have h₁ : s.mem (word b select)=word b (ids 0) := by simpa using I 0 h.succ_pos
      rw [A.first,A.table,A.stride,h₁,wMul,wAdd]
    have hy : v.reg 191=word b (x+q) := by
      change Bin.eval .add (v.reg 187) (s.reg 193)=_
      rw [hSrc,A.qword,wAdd]
    have Rv : RowArgs v q x (x+q) dst off L p :=
      ⟨hSrc,hy,A.dest,A.qword,A.packets,A.one,A.shift1,A.shift2⟩
    have hf := R.bound
    have hp := R.sourceLow 0 h.succ_pos
    have hw := R.rowsFit
    have hI := R.indicesLow
    rw [Nat.succ_mul] at hf hp
    obtain ⟨w,he,W,fr,dat⟩ := row_exec Rv
      ⟨by unfold x;omega,by unfold x;omega,by omega,R.qFit,R.packetsFit,R.lanes,R.off⟩
    let u := execute sourceBump w
    have saved (r : Reg) (hr : 194<r.val) : w.reg r=v.reg r :=
      Rows.saved he _ (row_saves _ (Or.inr ⟨by omega,by intro eq;subst r;omega⟩))
    have newA : GatherArgs u q src (select+1) ss (dst+p*q) off L h p := by
      refine ⟨(saved _ (by decide)).trans A.first,?_,(saved _ (by decide)).trans A.stride,?_,
        (saved _ (by decide)).trans A.packets,W.dest,W.qword,W.one,W.shift1,W.shift2⟩
      · change Bin.eval .add (w.reg 200) (w.reg 186)=_
        rw [saved _ (by decide),W.one]
        change Bin.eval .add (s.reg 200) (word b 1)=_
        rw [A.table,wAdd]
      · change Bin.eval .sub (w.reg 202) (w.reg 186)=_
        rw [saved _ (by decide),W.one]
        change Bin.eval .sub (s.reg 202) (word b 1)=_
        rw [A.left,wSub hw (by omega)]
        rfl
    have newR : GatherRoom b q src (select+1) ss (dst+p*q) off L h p (IndexCopy.skipIds ids 1) :=
      ⟨R.qFit,by omega,R.packetsFit,by omega,by omega,fun i hi =>
        (R.sourceLow (1+i) (by omega)).trans (Nat.le_add_right _ _),R.lanes,R.off⟩
    have newI : IndexCopy.Index u (select+1) h (IndexCopy.skipIds ids 1) := by
      intro i hi
      change w.mem (word b (select+1+i))=_
      rw [fr _ (Or.inl (by rw [word_exact (by omega)];omega))]
      change s.mem (word b (select+1+i))=_
      simpa only [IndexCopy.skipIds,Nat.add_assoc] using I (1+i) (by omega)
    obtain ⟨t,he',T,fr',dat'⟩ := ih newA newR newI
    have run : Exec gather s (gatherCost q (h+1) p) t := by
      rw [show gatherCost q (h+1) p=1+(sourceStart.length+(rowCost q p+sourceBump.length))+1+
        gatherCost q h p by simp only [gatherCost,sourceStart,sourceBump,List.length_cons,List.length_nil];ring]
      exact .more (A.left ▸ wNonzero hw h.succ_pos)
        (.seq (block_exec _ _) (.seq he (block_exec _ _))) he'
    refine ⟨t,run,?_,?_,?_⟩
    · rw [show select+(h+1)=select+1+h by omega,
        show dst+(h+1)*(p*q)=dst+p*q+h*(p*q) by rw [Nat.succ_mul];omega]
      exact T
    · intro a ha
      change a.val<dst ∨ dst+(h+1)*(p*q)≤a.val at ha
      rw [Nat.succ_mul] at ha
      exact (fr' a (by omega)).trans (fr a (by omega))
    · intro i hi j hj z hz
      have hJ := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at hJ
      cases i with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero]
        rw [fr' _ (Or.inl (by rw [word_exact (by omega)];omega))]
        change w.mem (word b (dst+j*q+z))=_
        rw [dat j hj z hz]
        have eq : (x+q+j*q+z)=src+ids 0*ss+(j+1)*q+z := by rw [Nat.succ_mul]; unfold x;omega
        rw [eq]
        rfl
      | succ i =>
        have shift : dst+(i+1)*(p*q)+j*q+z=dst+p*q+i*(p*q)+j*q+z := by rw [Nat.succ_mul];omega
        rw [shift,dat' i (by omega) j hj z hz]
        simp only [IndexCopy.skipIds,Nat.add_comm 1 i]
        have hLo := R.sourceLow (i+1) hi
        rw [Nat.succ_mul] at hLo
        have hh₁ : src+ids (i+1)*ss+j*q+z<dst := by omega
        have hh₂ : src+ids (i+1)*ss+(j+1)*q+z<dst := by rw [Nat.succ_mul]; omega
        change blend (w.mem (word b (src+ids (i+1)*ss+j*q+z)))
          (w.mem (word b (src+ids (i+1)*ss+(j+1)*q+z))) off L = _
        rw [fr _ (Or.inl (by rw [word_exact (hh₁.trans_le (by omega))];exact hh₁)),
          fr _ (Or.inl (by rw [word_exact (hh₂.trans_le (by omega))];exact hh₂))]
        rfl

end WMI.Packed.Slice

