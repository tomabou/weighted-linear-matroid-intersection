import WMI.SearchGatherPair

/-! # Gathering the selected source rows against one live stripe -/
namespace WMI.Search.Gather
open WMI.RAM WMI.Search.Trials
variable {b a n k i j w p c d l z r u : ℕ} {s t v : State b} {side : Bool}
variable {ids : ℕ → ℕ}
open WMI.PivotCache.IndexCopy
variable {active : Word b}

structure RowPins (s : State b) (a p n c w d : ℕ) (active : Word b) : Prop where
  base : s.reg 70=word b a
  line : s.reg 78=word b p
  rem : s.reg 79=word b n
  tgt : s.reg 73=word b c
  width : s.reg 75=word b w
  out : s.reg 76=word b d
  unit : s.reg 77=word b 1
  mask : s.reg 80=active

structure Cell (side : Bool) (s t : State b) (p c w d : ℕ) (active : Word b) : Prop where
  mask : t.mem (word b d)=active
  bits : PairSet side s t p c w (d+1)

theorem Cell.move {s' t' : State b} (g : Cell side s t p c w d active)
    (left : ∀ i<w, s'.mem (word b (p+i))=s.mem (word b (p+i)))
    (right : ∀ i<w, s'.mem (word b (c+i))=s.mem (word b (c+i)))
    (out : ∀ z : ℕ, d ≤ z → z < d+(1+2*w) → t'.mem (word b z)=t.mem (word b z)) :
    Cell side s' t' p c w d active := by
  refine ⟨(out d (by omega) (by omega)).trans g.mask,?_⟩
  intro i hi
  rw [left i hi,right i hi]
  exact ⟨(out _ (by omega) (by omega)).trans (g.bits i hi).1,
         (out _ (by omega) (by omega)).trans (g.bits i hi).2⟩

theorem row_exec (side : Bool) (h : RowPins s a p (n+1) c w d active)
    (I : s.mem (word b p)=word b i)
    (fit : d+(1+2*w) < 2^b) (width : w<2^b) (size : n+1<2^b)
    (A : a+i*w+w≤d) (B : c+w≤d) :
    ∃ t, Exec (row side) s (11*w+10) t ∧
      RowPins t a (p+1) n c w (d+(1+2*w)) active ∧
      Parser.Frame s t d (1+2*w) ∧ Cell side s t (a+i*w) c w d active := by
  let v := execute rowStart s
  have mem : v.mem=(s.write (word b d) active).mem := by
    change (s.write (s.reg 76) (s.reg 80)).mem=_
    rw [h.out,h.mask]
  have fr : Parser.Frame s v d 1 := by
    intro z hz
    rw [mem,State.write_ne]
    intro he;subst z;rw [word_exact (by omega)] at hz;omega
  have ps : Pins v (a+i*w) c w (d+1) := by
    refine ⟨?_,h.tgt,h.width,?_,h.unit⟩
    · change Bin.eval .add (s.reg 70) (Bin.eval .mul (s.mem (s.reg 78)) (s.reg 75))=_
      rw [h.base,h.line,h.width,I,Trials.mul,Parser.add]
    · change Bin.eval .add (s.reg 76) (s.reg 77)=_
      rw [h.out,h.unit,Parser.add]
  have line : v.reg 78=word b (p+1) := by
    change Bin.eval .add (s.reg 78) (s.reg 77)=_
    rw [h.line,h.unit,Parser.add]
  have rem : v.reg 79=word b n := by
    change Bin.eval .sub (s.reg 79) (s.reg 77)=_
    rw [h.rem,h.unit,Parser.sub (by omega) size,Nat.add_sub_cancel]
  obtain ⟨t,go,last,frm,bits⟩ := prices_exec side ps (by omega) width (by omega) (by omega)
  have keep := prices_saved go
  rw [show 11*w+10=rowStart.length+(11*w+1) by rw [show rowStart.length=9 by rfl];omega]
  have mask : t.mem (word b d)=active := by
    rw [frm _ (.inl (by rw [word_exact (by omega)];omega)),mem,State.write_eq]
  refine ⟨t,.seq (block_exec rowStart s) go,
    ⟨(keep _ (by decide)).trans h.base,(keep _ (by decide)).trans line,
    (keep _ (by decide)).trans rem,(keep _ (by decide)).trans h.tgt,
    (keep _ (by decide)).trans h.width,last.trans (by rw [Nat.add_assoc]),
    (keep _ (by decide)).trans h.unit,(keep _ (by decide)).trans h.mask⟩,
    fun z hz => (frm z (by omega)).trans (fr z (by omega)),?_⟩
  exact Cell.move (s:=v) (t:=t) ⟨mask,bits⟩
    (fun j hj => (fr _ (.inl (by rw [word_exact (by omega)];omega))).symm)
    (fun j hj => (fr _ (.inl (by rw [word_exact (by omega)];omega))).symm)
    (fun _ _ _ => rfl)

theorem rows_exec (side : Bool) (h : RowPins s a p n c w d active)
    (I : Index s p n ids)
    (fit : d+n*(1+2*w)<2^b) (width : w<2^b) (size : n<2^b)
    (P : p+n≤d) (A : ∀ i<n, a+ids i*w+w≤d) (B : c+w≤d) :
    ∃ t, Exec (rows side) s (n*(11*w+12)+1) t ∧
      t.reg 76=word b (d+n*(1+2*w)) ∧ Parser.Frame s t d (n*(1+2*w)) ∧
      ∀ i<n, Cell side s t (a+ids i*w) c w (d+i*(1+2*w)) active := by
  induction n generalizing p d s ids with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    exact ⟨s,.stop h.rem,h.out,fun _ _ => rfl,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at fit
    obtain ⟨v,go,post,frame,data⟩ := row_exec side h (by simpa using I 0 (by omega))
      (by omega) width size (A 0 (by omega)) B
    have inp : Index v (p+1) n (fun j => ids (j+1)) := by
      intro i hi
      rw [frame _ (.inl (by rw [word_exact (by omega)];omega)),show p+1+i=p+(i+1) by omega]
      exact I _ (by omega)
    obtain ⟨t,rest,last,fr,tail⟩ := ih post inp (by omega) (by omega) (by omega)
      (by intro i hi;have := A (i+1) (by omega);omega) (by omega)
    have nz : s.reg 79≠word b 0 := by rw [h.rem];exact Emit.nz (by omega) size
    rw [show (n+1)*(11*w+12)+1=1+(11*w+10)+1+(n*(11*w+12)+1) by rw [Nat.succ_mul];omega,
      Nat.succ_mul n (1+2*w)]
    refine ⟨t,.more nz go rest,last.trans (by congr 1;omega),
      fun z hz => (fr z (by omega)).trans (frame z (by omega)),?_⟩
    intro i hi
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.add_zero]
      exact data.move (fun _ _ => rfl) (fun _ _ => rfl)
        (fun z _ _ => fr _ (.inl (by rw [word_exact (by omega)];omega)))
    | succ i =>
      rw [show d+(i+1)*(1+2*w)=d+(1+2*w)+i*(1+2*w) by rw [Nat.succ_mul];omega]
      have low := A _ hi
      exact (tail i (by omega)).move
        (fun j hj => (frame _ (.inl (by rw [word_exact (by omega)];omega))).symm)
        (fun j hj => (frame _ (.inl (by rw [word_exact (by omega)];omega))).symm)
        (fun _ _ _ => rfl)

theorem rows_saved (go : Exec (rows side) s k t) (r : Reg)
    (hr : r.val<76 ∨ r.val=77 ∨ 85 < r.val) : t.reg r=s.reg r := by
  apply PivotCache.Move.Preserves.value go
  cases side <;> simp only [rows,row,rowStart,prices,pair,block,copy,store,seqRegs,Bool.false_eq_true,
    ite_false,ite_true,PivotCache.Move.Preserves]
  all_goals repeat' first | constructor | rintro rfl;revert hr;decide

end WMI.Search.Gather
