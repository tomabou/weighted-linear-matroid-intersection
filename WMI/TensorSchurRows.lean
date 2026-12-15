import WMI.TensorSchurDot
import WMI.TensorElimRAM

/-! Native row of coefficients: exact fixed loop, read-only input and ROM,
dense row-major output. The only stores are the final scalar codewords. -/
namespace WMI.TensorPrune.SchurRows
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
open scoped BigOperators
variable {F : Type} [Field F] {b q : ℕ} {s t : State b} {e : F ≃ Fin q}

def cellPrep : List Op :=
  [.mov 130 125,.mov 131 142,.mov 132 124,.mov 134 140]

def store : List Op :=
  [.store 126 134,.alu .add 126 126 136,.alu .add 142 142 136,.alu .sub 141 141 136]

def cell : Cmd := .seq (block cellPrep)
  (.seq SchurDot.loop (.seq (block SchurDot.negate) (block store)))

def line : Cmd := .loop 141 cell

def bill (k n : ℕ) := 1+(15+15*k)*n

structure Static (e : F ≃ Fin q) (s : State b) (p k stride mul sub : ℕ) : Prop where
  left : s.reg 125=word b p
  width : s.reg 124=word b k
  stride : s.reg 133=word b stride
  one : s.reg 136=word b 1
  size : s.reg 135=word b q
  zero : s.reg 140=enc e b 0
  mul : s.reg 174=word b mul
  sub : s.reg 175=word b sub

structure Args (e : F ≃ Fin q) (s : State b) (p k stride mul sub r d n : ℕ) : Prop where
  saved : Static e s p k stride mul sub
  right : s.reg 142=word b r
  out : s.reg 126=word b d
  count : s.reg 141=word b n

structure Room (b q p k stride mul sub r d n : ℕ) : Prop where
  left : p+k≤d
  right : ∀ i<k, ∀ j<n, r+j+i*stride<d
  fit : d+n≤2^b
  cols : n<2^b
  width : k<2^b
  mul : mul+q*q≤d
  sub : sub+q*q≤d

def Preserved (z : Reg) : Prop :=
  ((z.val<130 ∨ 139<z.val) ∨ z=133 ∨ z=135 ∨ z=136) ∧ z≠126 ∧ z≠141 ∧ z≠142

theorem cell_saves (z : Reg) (H : Preserved z) : Rows.saves z cell=true := by
  obtain ⟨A,B,C,D⟩ := H
  have hn (j : Reg) (hj : 130≤j.val∧j.val≤139∧j≠133∧j≠135∧j≠136) : z≠j := by
    intro he; subst j
    rcases A with (A|A)|rfl|rfl|rfl
    · omega
    · omega
    · exact hj.2.2.1 rfl
    · exact hj.2.2.2.1 rfl
    · exact hj.2.2.2.2 rfl
  simp [cell,cellPrep,store,block,Rows.saves,Rows.silent,SchurDot.saves z A,
    SchurDot.negate_saves z (hn 134 (by decide)) (hn 139 (by decide)),
    hn 130 (by decide),hn 131 (by decide),hn 132 (by decide),hn 134 (by decide),B,C,D]

theorem line_saves (z : Reg) (H : Preserved z) : Rows.saves z line=true := cell_saves z H

theorem static_keep {p k stride mul sub : ℕ}
    (A : Static e s p k stride mul sub) (H : ∀ z, Preserved z → t.reg z=s.reg z) :
    Static e t p k stride mul sub :=
  ⟨(H 125 (by unfold Preserved; decide)).trans A.left,(H 124 (by unfold Preserved; decide)).trans A.width,
   (H 133 (by unfold Preserved; decide)).trans A.stride,(H 136 (by unfold Preserved; decide)).trans A.one,
   (H 135 (by unfold Preserved; decide)).trans A.size,(H 140 (by unfold Preserved; decide)).trans A.zero,
   (H 174 (by unfold Preserved; decide)).trans A.mul,(H 175 (by unfold Preserved; decide)).trans A.sub⟩

theorem single {p k stride mul sub r d n : ℕ} (A : Args e s p k stride mul sub r d (n+1))
    (T : SchurDot.Tables e s mul sub) (hc : n+1<2^b) (hk : k<2^b)
    (X Y : Fin k → F)
    (HX : ∀ i, s.mem (word b (p+i.val))=enc e b (X i))
    (HY : ∀ i, s.mem (word b (r+i.val*stride))=enc e b (Y i)) :
    ∃ t, Exec cell s (13+15*k) t ∧ Args e t p k stride mul sub (r+1) (d+1) n ∧
      t.mem=(s.write (word b d) (enc e b (∑ i, X i*Y i))).mem := by
  let u := execute cellPrep s
  have DU : SchurDot.Args e u p r k stride mul sub 0 :=
    ⟨A.saved.left,A.right,A.saved.width,A.saved.stride,A.saved.zero,
     A.saved.size,A.saved.one,A.saved.mul,A.saved.sub⟩
  have um : u.mem=s.mem := rfl
  obtain ⟨v,vd,va,vm⟩ := SchurDot.exec DU (T.keep um) hk X Y
    (fun i => (congrFun um _).trans (HX i)) (fun i => (congrFun um _).trans (HY i))
  have vv (z : Reg) (hz : ((z.val<130 ∨ 139<z.val) ∨ z=133 ∨ z=135 ∨ z=136)) :
      v.reg z=u.reg z := Rows.saved vd z (SchurDot.saves z hz)
  let w := execute SchurDot.negate v
  have vm' := vm.trans um
  obtain ⟨wn,wval,wm⟩ := SchurDot.negate_exec (e:=e)
    ((vv 140 (by decide)).trans A.saved.zero) va ((vv 175 (by decide)).trans A.saved.sub)
    ((vv 135 (by decide)).trans A.saved.size) (T.keep vm').minus
  change Exec (block SchurDot.negate) v 4 w at wn
  change w.reg 134=enc e b (∑ i, X i*Y i) at wval
  change w.mem=v.mem at wm
  have ww (z : Reg) (hz : ((z.val<130 ∨ 139<z.val) ∨ z=133 ∨ z=135 ∨ z=136)) :
      w.reg z=u.reg z := by
    have ne (a : Reg) (ha : a.val=134∨a.val=139) : z≠a := by
      intro h; subst a
      rcases ha with ha|ha <;> (rcases hz with (h|h)|rfl|rfl|rfl) <;> omega
    exact (Rows.saved wn z (SchurDot.negate_saves z (ne 134 (by decide)) (ne 139 (by decide)))).trans (vv z hz)
  let t := execute store w
  have run : Exec cell s (13+15*k) t := by
    rw [show 13+15*k=4+((1+15*k)+(4+4)) by omega]
    exact .seq (block_exec _ _) (.seq vd (.seq wn (block_exec _ _)))
  have stat := static_keep A.saved (fun z hz => Rows.saved run z (cell_saves z hz))
  have wd := (ww 126 (by decide)).trans A.out
  have wr := (ww 142 (by decide)).trans A.right
  have wc := (ww 141 (by decide)).trans A.count
  have w1 := (ww 136 (by decide)).trans A.saved.one
  refine ⟨t,run,⟨stat,?_,?_,?_⟩,?_⟩
  · change Bin.eval .add (w.reg 142) (w.reg 136)=_
    rw [wr,w1,wAdd]
  · change Bin.eval .add (w.reg 126) (w.reg 136)=_
    rw [wd,w1,wAdd]
  · change Bin.eval .sub (w.reg 141) (w.reg 136)=_
    rw [wc,w1,wSub hc (by omega)]
    rfl
  · change (w.write (w.reg 126) (w.reg 134)).mem=_
    rw [wd,wval]
    funext a; simp [State.write,wm,vm']

theorem frame_write {d : ℕ} {x : Word b} (hf : d<2^b)
    (hm : t.mem=(s.write (word b d) x).mem) : Row.Frame s t d 1 := by
  intro a ha
  rw [hm]
  apply State.write_ne
  intro he
  rw [he,word_exact hf] at ha
  omega

theorem read_before {d n a : ℕ} (hf : d≤2^b) (ha : a<d) (H : Row.Frame s t d n) :
    t.mem (word b a)=s.mem (word b a) :=
  H _ (.inl (by rw [word_exact (by omega)]; exact ha))

theorem tables_before {d n mul sub : ℕ} (hf : d≤2^b) (ht : mul+q*q≤d) (hs : sub+q*q≤d)
    (H : Row.Frame s t d n) (T : SchurDot.Tables e s mul sub) : SchurDot.Tables e t mul sub :=
  ⟨ElimRAM.preserves_table e _ (by omega) (.inr ht) H T.times,
   ElimRAM.preserves_table e _ (by omega) (.inr hs) H T.minus⟩

theorem exec {p k stride mul sub r d n : ℕ} (A : Args e s p k stride mul sub r d n)
    (T : SchurDot.Tables e s mul sub) (R : Room b q p k stride mul sub r d n)
    (X : Fin k → F) (Y : Fin k → Fin n → F)
    (HX : ∀ i, s.mem (word b (p+i.val))=enc e b (X i))
    (HY : ∀ i j, s.mem (word b (r+j.val+i.val*stride))=enc e b (Y i j)) :
    ∃ t, Exec line s (bill k n) t ∧ Args e t p k stride mul sub (r+n) (d+n) 0 ∧
      Row.Frame s t d n ∧ ∀ j, t.mem (word b (d+j.val))=enc e b (∑ i, X i*Y i j) := by
  induction n generalizing s r d with
  | zero =>
    exact ⟨s,by simpa [line,bill] using (Exec.stop A.count : Exec (.loop 141 _) s 1 s),
      by simpa using A,fun _ _ => rfl,fun j => j.elim0⟩
  | succ n ih =>
    obtain ⟨u,hu,Au,hm⟩ := single A T R.cols R.width X (fun i => Y i 0) HX
      (fun i => by simpa using HY i 0)
    have hf := R.fit
    have hL := R.left
    have fr := frame_write (by omega) hm
    have Hu : Room b q p k stride mul sub (r+1) (d+1) n := {
      left := by omega
      right i hi j hj := by have := R.right i hi (j+1) (by omega); omega
      fit := by omega
      cols := by have := R.cols; omega
      width := R.width
      mul := by have := R.mul; omega
      sub := by have := R.sub; omega
    }
    have Tu := tables_before (by omega) R.mul R.sub fr T
    have Lu (i : Fin k) := (read_before (by omega)
      (show p+i.val<d by have := i.isLt; omega) fr).trans (HX i)
    have Yu (i : Fin k) (j : Fin n) : u.mem (word b (r+1+j.val+i.val*stride))=enc e b (Y i j.succ) := by
      have he : r+1+j.val+i.val*stride=r+j.succ.val+i.val*stride := by rw [Fin.val_succ];omega
      rw [he,read_before (by omega) (R.right i.val i.isLt j.succ.val j.succ.isLt) fr]
      exact HY i j.succ
    obtain ⟨t,ht,At,tf,tv⟩ := ih Au Tu Hu (fun i j => Y i j.succ) Lu Yu
    have hrun : Exec line s (bill k (n+1)) t := by
      rw [show bill k (n+1)=1+(13+15*k)+1+bill k n by unfold bill; ring]
      exact .more (A.count ▸ wNonzero R.cols (by omega)) hu ht
    refine ⟨t,hrun,?_,?_,?_⟩
    · convert At using 1 <;> omega
    · intro a ha
      exact (tf a (by omega)).trans (fr a (by omega))
    · intro j
      refine Fin.cases ?_ (fun c => ?_) j
      · simp only [Fin.val_zero,Nat.add_zero]
        rw [tf _ (.inl (by rw [word_exact (by omega)];omega)),hm,State.write_eq]
      · simpa only [Fin.val_succ,Nat.add_assoc,Nat.add_comm 1] using tv c

end WMI.TensorPrune.SchurRows
