import WMI.PackedSlicePacket

/-! # A charged contiguous target interval after priority re-layout -/
namespace WMI.Packed.Slice
open WMI.RAM WMI.Packed.Walk WMI.PivotCache
variable {b q x y d off L p : ℕ} {s t : State b}

def lineStart : List Op := [.mov 185 193]
def lineBump : List Op := [.alu .sub 194 194 186]
def stripe : Cmd := .seq (block lineStart) (.seq packet (block lineBump))
def row : Cmd := .loop 194 stripe

def rowCost (q p : ℕ) := 1+p*(7+13*q)

structure RowArgs (s : State b) (q x y d off L p : ℕ) : Prop where
  first : s.reg 187=word b x
  second : s.reg 191=word b y
  dest : s.reg 188=word b d
  qword : s.reg 193=word b q
  left : s.reg 194=word b p
  one : s.reg 186=word b 1
  shift1 : s.reg 183=word b off
  shift2 : s.reg 184=word b (L-off)

structure RowRoom (b q x y d off L p : ℕ) : Prop where
  firstLow : x+p*q≤d
  secondLow : y+p*q≤d
  endFit : d+p*q≤2^b
  planesFit : q<2^b
  packetsFit : p<2^b
  width : L≤b
  offset : off<L

theorem row_saves (r : Reg) (h : r.val<182 ∨ (192<r.val ∧ r≠194)) :
    Rows.saves r row=true := by
  have h₁ : r≠185 := by intro eq;subst r;omega
  have h₂ : r≠194 := by
    intro eq; subst r
    rcases h with h|h
    · omega
    · exact h.2 rfl
  simp [row,stripe,lineStart,lineBump,block,Rows.saves,Rows.silent,packet_saves r (by omega),h₁,h₂]

theorem row_exec (A : RowArgs s q x y d off L p) (R : RowRoom b q x y d off L p) :
    ∃ t, Exec row s (rowCost q p) t ∧ RowArgs t q (x+p*q) (y+p*q) (d+p*q) off L 0 ∧
      Gather.Outside s t d (p*q) ∧
      ∀ j<p, ∀ z<q, t.mem (word b (d+j*q+z)) =
        blend (s.mem (word b (x+j*q+z))) (s.mem (word b (y+j*q+z))) off L := by
  induction p generalizing s x y d with
  | zero =>
    exact ⟨s,by simpa [row,rowCost] using (.stop A.left : Exec (.loop 194 _) s 1 s),
      by simpa using A,fun _ _ => rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ p ih =>
    let v := execute lineStart s
    have a₀ : Args v q x y d off L :=
      ⟨A.first,A.second,A.dest,A.qword,A.one,A.shift1,A.shift2⟩
    have hx := R.firstLow
    have hy := R.secondLow
    have hf := R.endFit
    have hp := R.packetsFit
    rw [Nat.succ_mul] at hx hy hf
    obtain ⟨w,he,W,fr,dat⟩ := packet_exec a₀ ⟨by omega,by omega,by omega,R.planesFit,R.width,R.offset⟩
    let u := execute lineBump w
    have q' : w.reg 193=word b q :=
      (Rows.saved he _ (packet_saves _ (by decide))).trans A.qword
    have h' : w.reg 194=word b (p+1) :=
      (Rows.saved he _ (packet_saves _ (by decide))).trans A.left
    have a' : RowArgs u q (x+q) (y+q) (d+q) off L p := by
      refine ⟨W.first,W.second,W.dest,q',?_,W.one,W.shift1,W.shift2⟩
      change Bin.eval .sub (w.reg 194) (w.reg 186)=_
      rw [h',W.one,wSub hp (by omega)]
      rfl
    have r' : RowRoom b q (x+q) (y+q) (d+q) off L p :=
      ⟨by omega,by omega,by omega,R.planesFit,by omega,R.width,R.offset⟩
    obtain ⟨t,hr,T,fr',dat'⟩ := ih a' r'
    have run : Exec row s (rowCost q (p+1)) t := by
      rw [show rowCost q (p+1)=1+(lineStart.length+((3+13*q)+lineBump.length))+1+rowCost q p by
        simp only [rowCost,lineStart,lineBump,List.length_cons,List.length_nil];ring]
      exact .more (A.left ▸ wNonzero hp p.succ_pos) (.seq (block_exec _ _) (.seq he (block_exec _ _))) hr
    have shift (a : ℕ) (j : ℕ) : a+(j+1)*q=a+q+j*q := by rw [Nat.succ_mul];omega
    refine ⟨t,run,?_,?_,?_⟩
    · rw [shift x,shift y,shift d]
      exact T
    · intro a ha
      change a.val<d ∨ d+(p+1)*q≤a.val at ha
      rw [Nat.succ_mul] at ha
      exact (fr' a (by omega)).trans (fr a (by omega))
    · intro j hj z hz
      cases j with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero]
        exact (fr' _ (Or.inl (by rw [word_exact (by omega)];omega))).trans (dat z hz)
      | succ j =>
        rw [shift d,dat' j (by omega) z hz,← shift x,← shift y]
        change blend (w.mem (word b (x+(j+1)*q+z))) (w.mem (word b (y+(j+1)*q+z))) off L = _
        have hJ := Nat.mul_le_mul_right q (show j+1≤p by omega)
        have hX : x+(j+1)*q+z<d := by omega
        have hY : y+(j+1)*q+z<d := by omega
        rw [fr (word b (x+(j+1)*q+z)) (Or.inl (by rw [word_exact (hX.trans_le (by omega))]; exact hX)),
          fr (word b (y+(j+1)*q+z)) (Or.inl (by rw [word_exact (hY.trans_le (by omega))]; exact hY))]
        rfl

end WMI.Packed.Slice

