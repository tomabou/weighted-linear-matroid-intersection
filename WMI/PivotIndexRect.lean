import WMI.PivotIndexLine

/-! # Rectangular gather with independent indexed rows and packet columns -/
namespace WMI.PivotCache.IndexCopy
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} [Field F] {b q src rp cp rs cs dst height width : ℕ}
  {s t : State b} {rowIDs colIDs : ℕ → ℕ}

def rowStart : List Op :=
  [.load 210 200,.alu .mul 207 210 204,.alu .add 207 199 207,.mov 208 201,.mov 209 203]

def rowBump : List Op := [.alu .add 200 200 186,.alu .sub 202 202 186]

def row : Cmd := .seq (block rowStart) (.seq line (block rowBump))

def rectangle : Cmd := .loop 202 row

def rectCost (q h w : ℕ) := 1+h*(9+lineCost q w)

structure RectArgs (s : State b) (q src rp cp rs cs dst height width : ℕ) : Prop where
  qword : s.reg 185 = word b q
  one : s.reg 186 = word b 1
  src : s.reg 199 = word b src
  rows : s.reg 200 = word b rp
  cols : s.reg 201 = word b cp
  left : s.reg 202 = word b height
  width : s.reg 203 = word b width
  rowStride : s.reg 204 = word b rs
  colStride : s.reg 205 = word b cs
  dest : s.reg 206 = word b dst

structure RectRoom (b q src rp cp rs cs dst height width : ℕ)
    (rowIDs colIDs : ℕ → ℕ) : Prop where
  qFit : q<2^b
  heightFit : height<2^b
  widthFit : width<2^b
  endFit : dst+height*(width*q)≤2^b
  rowIndexLow : rp+height≤dst
  colIndexLow : cp+width≤dst
  sourceLow : ∀ i<height, ∀ j<width,
    src+rowIDs i*rs+colIDs j*cs+q≤dst

theorem rect_saves (r : Reg) (h : r.val<187 ∨ (190<r.val ∧ r.val<199) ∨ 210<r.val) :
    Rows.saves r rectangle=true := by
  have ne (x : Reg) (hx : 199≤x.val ∧ x.val≤210) : r≠x := by
    intro eq; subst x;omega
  have H := saves r (by omega) (ne 206 (by decide)) (ne 208 (by decide))
    (ne 209 (by decide)) (ne 210 (by decide))
  simp [rectangle,row,rowStart,rowBump,block,Rows.saves,Rows.silent,H,
    ne 200 (by decide),ne 202 (by decide),ne 207 (by decide),
    ne 208 (by decide),ne 209 (by decide),ne 210 (by decide)]

theorem rect_exec (A : RectArgs s q src rp cp rs cs dst height width)
    (R : RectRoom b q src rp cp rs cs dst height width rowIDs colIDs)
    (RI : Index s rp height rowIDs) (CI : Index s cp width colIDs) :
    ∃ t, Exec rectangle s (rectCost q height width) t ∧
      RectArgs t q src (rp+height) cp rs cs (dst+height*(width*q)) 0 width ∧
      Gather.Outside s t dst (height*(width*q)) ∧
      ∀ i<height, ∀ j<width, ∀ z<q,
        t.mem (word b (dst+i*(width*q)+j*q+z)) =
          s.mem (word b (src+rowIDs i*rs+colIDs j*cs+z)) := by
  induction height generalizing s rp dst rowIDs with
  | zero =>
    exact ⟨s,by simpa [rectCost,rectangle] using (.stop A.left : Exec (.loop 202 _) s 1 s),
      by simpa using A,fun _ _ => rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ h ih =>
    let sr := src+rowIDs 0*rs
    let v := execute rowStart s
    have hRow : v.reg 207=word b sr := by
      change Bin.eval .add (s.reg 199) (Bin.eval .mul (s.mem (s.reg 200)) (s.reg 204))=_
      have hIndex : s.mem (word b rp)=word b (rowIDs 0) := by simpa using RI _ h.succ_pos
      rw [A.src,A.rows,A.rowStride,hIndex,wMul,wAdd]
    have a₀ : Args v q sr cp cs dst width := ⟨A.qword,A.one,hRow,A.cols,A.width,A.colStride,A.dest⟩
    have hFit := R.endFit
    rw [Nat.succ_mul] at hFit
    have room : LineRoom b q sr cp cs dst width colIDs :=
      ⟨R.qFit,R.widthFit,by omega,R.colIndexLow,fun j hj => R.sourceLow _ h.succ_pos _ hj⟩
    obtain ⟨w,he,W,fr,copy⟩ := line_exec a₀ room CI
    have save (z : Reg) (h₁ : z.val<187 ∨ 190<z.val) (h₂ : z≠206) (h₃ : z≠208)
        (h₄ : z≠209) (h₅ : z≠210) : w.reg z=v.reg z :=
      Rows.saved he _ (saves z h₁ h₂ h₃ h₄ h₅)
    let u := execute rowBump w
    have hn := R.heightFit
    have H₀ := R.rowIndexLow
    have H₁ := R.colIndexLow
    have next : RectArgs u q src (rp+1) cp rs cs (dst+width*q) h width := by
      refine ⟨W.qword,W.one,(save _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans A.src,
        ?_,(save _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans A.cols, ?_,
        (save _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans A.width,
        (save _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans A.rowStride,
        W.stride,W.dest⟩
      · change Bin.eval .add (w.reg 200) (w.reg 186)=_
        rw [save _ (by decide) (by decide) (by decide) (by decide) (by decide),W.one]
        change Bin.eval .add (s.reg 200) (word b 1)=_
        rw [A.rows,wAdd]
      · change Bin.eval .sub (w.reg 202) (w.reg 186)=_
        rw [save _ (by decide) (by decide) (by decide) (by decide) (by decide),W.one]
        change Bin.eval .sub (s.reg 202) (word b 1)=_
        rw [A.left,wSub hn (by omega)]
        rfl
    have rowNext : Index u (rp+1) h (skipIds rowIDs 1) := by
      intro i hi
      change w.mem (word b (rp+1+i))=_
      rw [fr _ (Or.inl (by rw [word_exact (by omega)]; omega))]
      change s.mem (word b (rp+1+i))=_
      simpa only [skipIds,Nat.add_assoc] using RI (1+i) (by omega)
    have colNext : Index u cp width colIDs := by
      intro j hj
      change w.mem (word b (cp+j))=_
      rw [fr _ (Or.inl (by rw [word_exact (by omega)]; omega))]
      exact CI _ hj
    have roomNext : RectRoom b q src (rp+1) cp rs cs (dst+width*q) h width
        (skipIds rowIDs 1) colIDs := by
      refine ⟨R.qFit,by omega,R.widthFit,by omega,by omega,by omega,?_⟩
      intro i hi j hj
      exact (R.sourceLow (1+i) (by omega) j hj).trans (Nat.le_add_right _ _)
    obtain ⟨t,he',T,fr',copy'⟩ := ih next roomNext rowNext colNext
    have run : Exec rectangle s (rectCost q (h+1) width) t := by
      rw [show rectCost q (h+1) width=
        1+(rowStart.length+(lineCost q width+rowBump.length))+1+rectCost q h width by
        simp only [rectCost,rowStart,rowBump,List.length_cons,List.length_nil];ring]
      exact .more (A.left ▸ wNonzero hn h.succ_pos)
        (.seq (block_exec _ _) (.seq he (block_exec _ _))) he'
    refine ⟨t,run,?_,?_,?_⟩
    · rw [show rp+(h+1)=rp+1+h by omega,show dst+(h+1)*(width*q)=dst+width*q+h*(width*q) by
        rw [Nat.succ_mul];omega]
      exact T
    · intro a hr
      change a.val<dst ∨ dst+(h+1)*(width*q)≤a.val at hr
      rw [Nat.succ_mul] at hr
      exact (fr' a (by omega)).trans (fr a (by omega))
    · intro i hi j hj z hz
      have hJ := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at hJ
      cases i with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero]
        exact (fr' _ (Or.inl (by rw [word_exact (by omega)];omega))).trans (copy j hj z hz)
      | succ i =>
        have hA : dst+(i+1)*(width*q)+j*q+z=dst+width*q+i*(width*q)+j*q+z := by rw [Nat.succ_mul];omega
        rw [hA,copy' i (by omega) j hj z hz]
        simp only [skipIds,Nat.add_comm 1 i]
        have hSrc := R.sourceLow (i+1) hi j hj
        exact fr _ (Or.inl (by rw [word_exact (by omega)];omega))

end WMI.PivotCache.IndexCopy

