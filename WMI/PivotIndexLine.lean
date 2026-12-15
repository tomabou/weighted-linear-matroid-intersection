import WMI.PivotGather

/-! # Copies of selected packed cells from a physical address line

Each selection descriptor is a native packet / factor / basis slot ID.
Only q entire words move per selection, irrespective of the number
of active field lanes in a packet.
-/
namespace WMI.PivotCache.IndexCopy
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {b q src cp cs dst width : ℕ} {s t : State b} {ids : ℕ → ℕ}

def Index (s : State b) (p n : ℕ) (ids : ℕ → ℕ) : Prop :=
  ∀ j<n, s.mem (word b (p+j))=word b (ids j)

def skipIds (ids : ℕ → ℕ) (k : ℕ) := fun i => ids (k+i)

def seed : List Op :=
  [.load 210 208,.alu .mul 187 210 205,.alu .add 187 207 187,.mov 188 206,.mov 189 185]

def bump : List Op := [.alu .add 206 206 185,.alu .add 208 208 186,.alu .sub 209 209 186]

def selected : Cmd := .seq (block seed) (.seq Gather.line (block bump))

def line : Cmd := .loop 209 selected

def lineCost (q n : ℕ) := 1+n*(11+7*q)

structure Args (s : State b) (q src cp cs dst width : ℕ) : Prop where
  qword : s.reg 185 = word b q
  one : s.reg 186 = word b 1
  src : s.reg 207 = word b src
  cols : s.reg 208 = word b cp
  left : s.reg 209 = word b width
  stride : s.reg 205 = word b cs
  dest : s.reg 206 = word b dst

structure LineRoom (b q src cp cs dst width : ℕ) (ids : ℕ → ℕ) : Prop where
  qFit : q<2^b
  widthFit : width<2^b
  endFit : dst+width*q≤2^b
  indexLow : cp+width≤dst
  sourceLow : ∀ j<width, src+ids j*cs+q≤dst

theorem copy_cell_saves (r : Reg) (h : r.val<187 ∨ 190<r.val) :
    Rows.saves r Gather.line=true := by
  have ne (x : Reg) (hx : 187≤x.val ∧ x.val≤190) : r≠x := by
    intro eq; subst x; omega
  simp [Gather.line,Gather.body,block,Rows.saves,Rows.silent,
    ne 187 (by decide),ne 188 (by decide),ne 189 (by decide),ne 190 (by decide)]

theorem saves (r : Reg) (h : r.val<187 ∨ 190<r.val)
    (h206 : r≠206) (h208 : r≠208) (h209 : r≠209) (h210 : r≠210) :
    Rows.saves r line=true := by
  have ne (x : Reg) (hx : 187≤x.val ∧ x.val≤190) : r≠x := by
    intro eq; subst x; omega
  simp [line,selected,seed,bump,block,Rows.saves,Rows.silent,copy_cell_saves r h,
    ne 187 (by decide),ne 188 (by decide),ne 189 (by decide),h206,h208,h209,h210]

theorem line_exec (A : Args s q src cp cs dst width)
    (R : LineRoom b q src cp cs dst width ids) (I : Index s cp width ids) :
    ∃ t, Exec line s (lineCost q width) t ∧
      Args t q src (cp+width) cs (dst+width*q) 0 ∧
      Gather.Outside s t dst (width*q) ∧
      ∀ j<width, ∀ h<q,
        t.mem (word b (dst+j*q+h))=s.mem (word b (src+ids j*cs+h)) := by
  induction width generalizing s cp dst ids with
  | zero =>
    exact ⟨s,by simpa [line,lineCost] using (.stop A.left : Exec (.loop 209 _) s 1 s),
      by simpa using A,fun _ _ => rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    let x := src+ids 0*cs
    let v := execute seed s
    have hx : x+q≤dst := R.sourceLow 0 n.succ_pos
    have hi : cp+(n+1)≤dst := R.indexLow
    have hf : dst+(n+1)*q≤2^b := R.endFit
    have hw := R.widthFit
    have hv : Gather.Cursor v x dst q := by
      refine ⟨?_,A.dest,A.one,A.qword⟩
      change Bin.eval .add (s.reg 207) (Bin.eval .mul (s.mem (s.reg 208)) (s.reg 205))=_
      have hh : s.mem (word b cp)=word b (ids 0) := by simpa using I 0 n.succ_pos
      rw [A.src,A.cols,hh,A.stride,wMul,wAdd]
    obtain ⟨w,he,copy,fr⟩ := Gather.line_exec hv (by rw [Nat.succ_mul] at hf; omega)
      (by rw [Nat.succ_mul] at hf; omega) R.qFit (Or.inl hx)
    let u := execute bump w
    have keep (r : Reg) (h : r.val<187 ∨ 190<r.val) : w.reg r=v.reg r :=
      Rows.saved he r (copy_cell_saves r h)
    have gu : Args u q src (cp+1) cs (dst+q) n := by
      refine ⟨(keep _ (by decide)).trans A.qword,(keep _ (by decide)).trans A.one,
        (keep _ (by decide)).trans A.src,?_,?_,(keep _ (by decide)).trans A.stride,?_⟩
      · change Bin.eval .add (w.reg 208) (w.reg 186)=_
        rw [keep _ (by decide),keep _ (by decide)]
        change Bin.eval .add (s.reg 208) (s.reg 186)=_
        rw [A.cols,A.one,wAdd]
      · change Bin.eval .sub (w.reg 209) (w.reg 186)=_
        rw [keep _ (by decide),keep _ (by decide)]
        change Bin.eval .sub (s.reg 209) (s.reg 186)=_
        rw [A.left,A.one,wSub hw (by omega)]
        rfl
      · change Bin.eval .add (w.reg 206) (w.reg 185)=_
        rw [keep _ (by decide),keep _ (by decide)]
        change Bin.eval .add (s.reg 206) (s.reg 185)=_
        rw [A.dest,A.qword,wAdd]
    have inxt : Index u (cp+1) n (skipIds ids 1) := by
      intro j hj
      change w.mem (word b (cp+1+j))=_
      rw [fr _ (Or.inl (by rw [word_exact (by rw [Nat.succ_mul] at hf; omega)]; omega))]
      change s.mem (word b (cp+1+j))=_
      simpa only [skipIds,Nat.add_assoc] using I (1+j) (by omega)
    have rnxt : LineRoom b q src (cp+1) cs (dst+q) n (skipIds ids 1) := by
      refine ⟨R.qFit,by omega,?_,by omega,?_⟩
      · rw [Nat.succ_mul] at hf; omega
      · intro j hj
        exact (R.sourceLow (1+j) (by omega)).trans (Nat.le_add_right _ _)
    obtain ⟨t,hl,A',F',data⟩ := ih gu rnxt inxt
    have run : Exec line s (lineCost q (n+1)) t := by
      rw [show lineCost q (n+1)=1+(seed.length+((1+7*q)+bump.length))+1+lineCost q n by
        simp only [lineCost,seed,bump,List.length_cons,List.length_nil];ring]
      exact .more (A.left ▸ wNonzero hw n.succ_pos)
        (.seq (block_exec _ _) (.seq he (block_exec _ _))) hl
    have hp := R.endFit
    rw [Nat.succ_mul] at hp
    refine ⟨t,run,?_,?_,?_⟩
    · rw [show cp+(n+1)=cp+1+n by omega,
        show dst+(n+1)*q=dst+q+n*q by rw [Nat.succ_mul];omega]
      exact A'
    · intro a ha
      change a.val<dst ∨ dst+(n+1)*q≤a.val at ha
      rw [Nat.succ_mul] at ha
      exact (F' a (by omega)).trans (fr a (by omega))
    · intro j hj z hz
      cases j with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero]
        exact (F' _ (Or.inl (by rw [word_exact (by omega)];omega))).trans (copy z hz)
      | succ j =>
        have haddr : dst+(j+1)*q+z=dst+q+j*q+z := by rw [Nat.succ_mul];omega
        rw [haddr,data j (by omega) z hz]
        simp only [skipIds,Nat.add_comm 1 j]
        have hf' := R.sourceLow (j+1) (by omega)
        exact fr _ (Or.inl (by rw [word_exact (by omega)];omega))

end WMI.PivotCache.IndexCopy

