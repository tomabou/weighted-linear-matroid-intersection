import WMI.CostReducedExportLane

/-! Canonical row-major export of a frozen physically permuted bank.
Only the stated destination rows are written; position/map and packed
source may remain live and dirty scratch is allowed. -/
namespace WMI.Cost.WideOuter.Reduced.ExportGrid
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.PivotCache
open ExportLane
noncomputable section

variable {F : Type} {b q r n p u d i j rem : ℕ} {s t z : State b}
variable {e : F ≃ Fin q} {C : Cache F r n} {P : Fin n ≃ Fin n}

def cell (q : ℕ) : Cmd := .seq (.op (.mov 93 182))
  (.seq (ExportLane.code q) (block [.store 184 234,.alu .add 184 184 187,
    .alu .add 182 182 187,.alu .sub 183 183 187]))
def columns (q : ℕ) := Cmd.loop 183 (cell q)
def nextRow : List Op := [.alu .add 230 230 185,.lit 182 0,.mov 183 186,
  .alu .add 180 180 187,.alu .sub 181 181 187]
def grid (q : ℕ) := Cmd.loop 181 (.seq (columns q) (block nextRow))

structure Cursor (s : State b) (p u d r n q i j : ℕ) : Prop where
  row : s.reg 180=word b i
  rr : s.reg 181=word b (r-i)
  col : s.reg 182=word b j
  cc : s.reg 183=word b (n-j)
  dst : s.reg 184=word b (d+i*n+j)
  stride : s.reg 185=word b (n*q)
  cols : s.reg 186=word b n
  one : s.reg 187=word b 1
  src : s.reg 230=word b (rowAddr u q r n i)
  map : s.reg 99=word b p

structure Ready (e : F ≃ Fin q) (z : State b) (C : Cache F r n)
    (P : Fin n ≃ Fin n) (p u d : ℕ) (bits : 0<b) : Prop where
  dst : d+r*n≤p
  map : Position.Image z p P
  low : d+r*n≤bankAddr u q r n
  source : ∀ (i : Fin r) (j : Fin n),
    Enc (Image.codec e) z (word b (rowAddr u q r n i.val+(P.symm j).val*q)) ⟨0,bits⟩ (C.base i j)
  sourceFit : ∀ (i : Fin r) (j : Fin n), rowAddr u q r n i.val+(P.symm j).val*q+q≤2^b
  count : r<2^b ∧ n<2^b

structure Written (e : F ≃ Fin q) (C : Cache F r n) (z s : State b) (d k : ℕ) : Prop where
  frame : Load.Outside z s d (r*n)
  past : ∀ (i : Fin r) (j : Fin n), i.val*n+j.val<k →
     s.mem (word b (d+i.val*n+j.val))=Word.enc e b (C.base i j)

theorem cell_exec {bits : 0<b} (Q : Ready e z C P p u d bits) (A : Cursor s p u d r n q i j)
    (W : Written e C z s d (i*n+j)) (hi : i<r) (hj : j<n) :
    ∃ t, Exec (cell q) s (14+7*q) t ∧ Cursor t p u d r n q i (j+1) ∧
      Written e C z t d (i*n+j+1) := by
  let I : Fin r := ⟨i,hi⟩
  let J : Fin n := ⟨j,hj⟩
  let v := (Op.mov 93 182).exec s
  have MP : Position.Image v p P := Q.map.frame (fun a lo _ => W.frame a (.inr (Q.dst.trans lo)))
  have Haddr := Q.sourceFit I J
  change rowAddr u q r n i+(P.symm J).val*q+q≤2^b at Haddr
  obtain ⟨w,E,codeVal,wm⟩ := exec_cell (C:=C) u MP A.map bits I J A.col A.src
    (by
      intro f
      unfold hit
      rw [plane_addr]
      change (s.mem (word b (rowAddr u q r n i+(P.symm J).val*q+(e f).val))).val.testBit 0=true ↔ _
      have keep : d+r*n≤rowAddr u q r n i+(P.symm J).val*q+(e f).val := by
        have := Q.low;unfold rowAddr;omega
      rw [W.frame _ (.inr (by rw [word_exact (by have := (e f).isLt;omega)];exact keep))]
      simpa only [hit,plane_addr] using Q.source I J f) Haddr
  let post : List Op := [.store 184 234,.alu .add 184 184 187,.alu .add 182 182 187,.alu .sub 183 183 187]
  let t := execute post w
  have keep (k : Reg) (lo : k.val<230 ∨ 238<k.val) (h₀ : k≠93) (h₁ : k≠94) :
      w.reg k=s.reg k := (Rows.saved E k (preserves k lo h₀ h₁)).trans (State.put_ne _ _ h₀)
  have K230 : w.reg 230=s.reg 230 := by
    have eq : Rows.saves 230 (ExportLane.code q)=true := by
      rw [ExportLane.code,Rows.saves,Rows.saves,Position.saves _ (by decide) (by decide),Peek.saves _ _ (by decide)]
      rfl
    exact Rows.saved E _ eq
  have mem : t.mem=(s.write (word b (d+i*n+j)) (Word.enc e b (C.base I J))).mem := by
    change (w.write (w.reg 184) (w.reg 234)).mem=_
    rw [codeVal,keep _ (by decide) (by decide) (by decide),A.dst]
    ext a
    unfold State.write
    simp only
    rw [show w.mem=s.mem from wm]
  have dstPos : i*n+j<r*n := by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at this
    omega
  have limit := Q.map.fit
  have lo := Q.dst
  have curr : d+i*n+j<2^b := by omega
  have N : Cursor t p u d r n q i (j+1) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (keep _ (by decide) (by decide) (by decide)).trans A.row
    · exact (keep _ (by decide) (by decide) (by decide)).trans A.rr
    · change Bin.eval .add (w.reg 182) (w.reg 187)=_
      rw [keep _ (by decide) (by decide) (by decide),keep _ (by decide) (by decide) (by decide),A.col,A.one,wAdd]
    · change Bin.eval .sub (w.reg 183) (w.reg 187)=_
      rw [keep _ (by decide) (by decide) (by decide),keep _ (by decide) (by decide) (by decide),A.cc,A.one,
        wSub (by have := Q.count.2;omega) (by omega),Nat.sub_sub]
    · change Bin.eval .add (w.reg 184) (w.reg 187)=_
      rw [keep _ (by decide) (by decide) (by decide),keep _ (by decide) (by decide) (by decide),A.dst,A.one,wAdd,Nat.add_assoc]
    · exact (keep _ (by decide) (by decide) (by decide)).trans A.stride
    · exact (keep _ (by decide) (by decide) (by decide)).trans A.cols
    · exact (keep _ (by decide) (by decide) (by decide)).trans A.one
    · exact K230.trans A.src
    · exact (keep _ (by decide) (by decide) (by decide)).trans A.map
  refine ⟨t,?_,N,⟨?_,?_⟩⟩
  · unfold cell
    rw [show 14+7*q=1+((9+7*q)+4) by omega]
    exact .seq .op (.seq E (block_exec _ _))
  · intro a outside
    rw [mem,State.write_ne _ _ (by intro h;rw [h,word_exact curr] at outside;omega)]
    exact W.frame a outside
  · intro x y h
    rcases lt_or_eq_of_le (show x.val * n + y.val ≤ i*n+j by omega) with lt|eq
    · rw [mem,State.write_ne]
      · exact W.past _ _ lt
      · intro h
        have T := congrArg Fin.val h
        rw [word_exact (by omega),word_exact curr] at T
        omega
    · obtain ⟨ex,ey⟩ := Address.digit_inj y.isLt hj eq
      rw [show x=I from Fin.ext ex,show y=J from Fin.ext ey,mem,State.write_eq]

theorem line {bits : 0<b} (Q : Ready e z C P p u d bits) (A : Cursor s p u d r n q i j)
    (W : Written e C z s d (i*n+j)) (hi : i<r) (size : j+rem=n) :
    ∃ t, Exec (columns q) s ((16+7*q)*rem+1) t ∧ Cursor t p u d r n q i n ∧
      Written e C z t d (i*n+n) := by
  induction rem generalizing j s with
  | zero =>
    have a : j=n := by omega
    subst j
    exact ⟨s,.stop (by rw [A.cc,Nat.sub_self]),A,W⟩
  | succ rem ih =>
    obtain ⟨w,R,T,S⟩ := cell_exec Q A W hi (by omega)
    have M : Written e C z w d (i*n+(j+1)) := by rw [←Nat.add_assoc];exact S
    obtain ⟨t,E,N,F⟩ := ih T M (by omega)
    have go : s.reg 183≠word b 0 := by rw [A.cc];exact wNonzero (by have := Q.count.2;omega) (by omega)
    refine ⟨t,?_,N,F⟩
    rw [Nat.mul_succ,show (16+7*q)*rem+(16+7*q)+1=1+(14+7*q)+1+((16+7*q)*rem+1) by omega]
    exact .more go R E

theorem advance (A : Cursor s p u d r n q i n) (fit : r<2^b) (hi : i<r) :
    Cursor (execute nextRow s) p u d r n q (i+1) 0 := by
  refine ⟨?_,?_,rfl,?_,?_,A.stride,A.cols,A.one,?_,A.map⟩
  · change Bin.eval .add (s.reg 180) (s.reg 187)=_
    rw [A.row,A.one,wAdd]
  · change Bin.eval .sub (s.reg 181) (s.reg 187)=_
    rw [A.rr,A.one,wSub (by omega) (by omega),Nat.sub_sub]
  · exact A.cols
  · rw [show d+(i+1)*n+0=d+i*n+n by rw [Nat.succ_mul];omega]
    exact A.dst
  · change Bin.eval .add (s.reg 230) (s.reg 185)=_
    rw [A.src,A.stride,wAdd,rowAddr,rowAddr,Nat.succ_mul,Nat.add_assoc]

theorem all {bits : 0<b} (Q : Ready e z C P p u d bits) (A : Cursor s p u d r n q i 0)
    (W : Written e C z s d (i*n)) (size : i+rem=r) :
    ∃ t, Exec (grid q) s (((16+7*q)*n+8)*rem+1) t ∧
      Written e C z t d (r*n) := by
  induction rem generalizing i s with
  | zero =>
    have eq : i=r := by omega
    subst i
    exact ⟨s,.stop (by rw [A.rr,Nat.sub_self]),W⟩
  | succ rem ih =>
    have W' : Written e C z s d (i*n+0) := W
    obtain ⟨w,R,T,S⟩ := line Q A W' (by omega) (Nat.zero_add _)
    have S' : Written e C z (execute nextRow w) d ((i+1)*n) := by
      rw [Nat.succ_mul]
      exact ⟨S.frame,S.past⟩
    obtain ⟨t,E,F⟩ := ih (advance T Q.count.1 (by omega)) S' (by omega)
    have go : s.reg 181≠word b 0 := by rw [A.rr];exact wNonzero (by have := Q.count.1;omega) (by omega)
    refine ⟨t,?_,F⟩
    rw [Nat.mul_succ]
    rw [show ((16+7*q)*n+8)*rem+((16+7*q)*n+8)+1=
      1+(((16+7*q)*n+1)+5)+1+(((16+7*q)*n+8)*rem+1) by omega]
    exact .more go (.seq R (block_exec _ _)) E

end
end WMI.Cost.WideOuter.Reduced.ExportGrid
