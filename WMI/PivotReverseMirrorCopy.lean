import WMI.PivotIndexRect

/-! Copy one packet from each physical source selected by a frozen row table.
Both source and output have a pitch. Only the selected output packet in
each row is written, so old factor slots are not overwritten. -/
namespace WMI.PivotCache.ReverseMirror.Pitched
open WMI.RAM WMI.Packed WMI.Packed.Walk
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {b q p d ps ds idx n : ℕ} {s t : State b} {ids : ℕ→ℕ}

def before (q : ℕ) : List Op :=
  [.load 229 231,.alu .mul 229 229 235,.alu .add 187 233 229,
    .mov 188 232,.lit 189 q,.lit 186 1]
def after : List Op :=
  [.alu .add 231 231 186,.alu .add 232 232 236,.alu .sub 234 234 186]
def code (q : ℕ) := Cmd.loop 234
  (.seq (block (before q)) (.seq Gather.line (block after)))
def ticks (q n : ℕ) := 1+(12+7*q)*n

structure Args (s : State b) (p d ps ds idx n : ℕ) : Prop where
  map : s.reg 231=word b idx
  dst : s.reg 232=word b d
  src : s.reg 233=word b p
  count : s.reg 234=word b n
  psrc : s.reg 235=word b ps
  pdst : s.reg 236=word b ds

structure Room (b q p d ps ds idx n : ℕ) (ids : ℕ→ℕ) : Prop where
  qFit : q<2^b
  nFit : n<2^b
  fit : d+n*ds≤2^b
  stride : q≤ds
  index : idx+n≤d
  source : ∀ i<n, p+ids i*ps+q≤d

theorem line_saves (z : Reg) (h : z.val<187 ∨ 190<z.val) : Rows.saves z Gather.line=true := by
  have ne (i : Reg) (hi : 187 ≤ i.val ∧ i.val ≤ 190) : z≠i := by intro eq;subst z;omega
  simp [Gather.line,Gather.body,block,Rows.saves,Rows.silent,ne 187 (by decide),
    ne 188 (by decide),ne 189 (by decide),ne 190 (by decide)]

theorem saves (q : ℕ) (z : Reg) (h : z.val<186 ∨ 190<z.val)
    (hz : z≠229 ∧ z≠231 ∧ z≠232 ∧ z≠234) :
    Rows.saves z (code q)=true := by
  have ne (i : Reg) (hi : 186 ≤ i.val ∧ i.val ≤ 190) : z≠i := by intro eq;subst z;omega
  simp [code,before,after,block,Rows.saves,Rows.silent,
    line_saves z (h.imp (fun h => by omega) id),hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,
    ne 186 (by decide),ne 187 (by decide),ne 188 (by decide),ne 189 (by decide)]

private theorem moved (d stride j : ℕ) : d+(j+1)*stride=d+stride+j*stride := by rw [Nat.succ_mul];omega

theorem exec (A : Args s p d ps ds idx n) (R : Room b q p d ps ds idx n ids)
    (I : IndexCopy.Index s idx n ids) :
    ∃ t, Exec (code q) s (ticks q n) t ∧ Gather.RectFrame s t d ds n q ∧
      ∀ i<n, ∀ j<q, t.mem (word b (d+i*ds+j))=s.mem (word b (p+ids i*ps+j)) := by
  induction n generalizing s d idx ids with
  | zero =>
    exact ⟨s,.stop A.count,fun _ _=>rfl,fun i h => False.elim (Nat.not_lt_zero i h)⟩
  | succ n ih =>
    let u := execute (before q) s
    let xi := p+ids 0*ps
    have Z : Gather.Cursor u xi d q := by
      refine ⟨?_,A.dst,rfl,rfl⟩
      change Bin.eval .add (s.reg 233) (Bin.eval .mul (s.mem (s.reg 231)) (s.reg 235))=_
      have i₀ := I 0 (by omega)
      simp only [Nat.add_zero] at i₀
      rw [A.src,A.map,A.psrc,i₀,wMul,wAdd]
    have ld : xi+q≤d := R.source 0 (by omega)
    have b₀ : d+q≤2^b := by
      have h := R.fit
      rw [Nat.succ_mul] at h
      have := R.stride
      omega
    obtain ⟨v,E,data,fr⟩ := Gather.line_exec Z (by omega) b₀ R.qFit (Or.inl ld)
    have keep (j : Reg) (hj : 230<j.val) : v.reg j=s.reg j := by
      rw [Rows.saved E _ (line_saves j (Or.inr (by omega)))]
      change (execute (before q) s).reg j=s.reg j
      have ne (a : Reg) (ha : a.val≤229) : j≠a := by intro eq;subst a;omega
      simp [before,execute_cons,execute_nil,Op.exec,ne 229 (by decide),ne 187 (by decide),
        ne 188 (by decide),ne 189 (by decide),ne 186 (by decide)]
    have one : v.reg 186=word b 1 := Rows.saved E _ (line_saves _ (by decide))
    let w := execute after v
    have W : Args w p (d+ds) ps ds (idx+1) n := by
      refine ⟨?_,?_,(keep _ (by decide)).trans A.src,?_,
        (keep _ (by decide)).trans A.psrc,(keep _ (by decide)).trans A.pdst⟩
      · change Bin.eval .add (v.reg 231) (v.reg 186)=_
        rw [keep 231 (by decide),A.map,one,wAdd]
      · change Bin.eval .add (v.reg 232) (v.reg 236)=_
        rw [keep 232 (by decide),keep 236 (by decide),A.dst,A.pdst,wAdd]
      · change Bin.eval .sub (v.reg 234) (v.reg 186)=_
        rw [keep 234 (by decide),A.count,one,wSub R.nFit (by omega)]
        rfl
    have V : Room b q p (d+ds) ps ds (idx+1) n (fun j=>ids (j+1)) := by
      refine ⟨R.qFit,by have := R.nFit;omega,?_,R.stride,?_,?_⟩
      · have h := R.fit
        rw [Nat.succ_mul] at h
        omega
      · have := R.index;omega
      · intro i hi
        exact (R.source (i+1) (by omega)).trans (Nat.le_add_right _ _)
    have first (a : Word b) (ha : a.val<d ∨ d+q≤a.val) : w.mem a=s.mem a := fr a ha
    have J : IndexCopy.Index w (idx+1) n (fun j=>ids (j+1)) := by
      intro j hj
      have ij : idx+1+j<d := by have := R.index;omega
      have ji : idx+1+j<2^b := ij.trans_le (Nat.le_add_right _ _ |>.trans R.fit)
      rw [first _ (Or.inl (by rw [word_exact ji];exact ij)),show idx+1+j=idx+(j+1) by omega]
      exact I _ (by omega)
    obtain ⟨t,go,Rf,Vv⟩ := ih W V J
    have full : Exec (code q) s (ticks q (n+1)) t := by
      rw [show ticks q (n+1)=1+(6+((1+7*q)+3))+1+ticks q n by unfold ticks;ring]
      exact .more (A.count ▸ wNonzero R.nFit (by omega)) (.seq (block_exec _ _) (.seq E (block_exec _ _))) go
    refine ⟨t,full,?_,?_⟩
    · intro x h
      exact (Rf x (fun j hj => by simpa only [moved] using h (j+1) (by omega))).trans
        (first x (by simpa using h 0 (by omega)))
    · intro i hi j hj
      by_cases z : i=0
      · subst i
        simp only [Nat.zero_mul,Nat.add_zero]
        have wd := word_exact (b:=b) (show d+j<2^b by omega)
        rw [Rf _ (fun j' _ => Or.inl (by rw [wd];have := R.stride;omega))]
        exact data j hj
      · have q0 : i-1<n := by omega
        have eq := moved d ds (i-1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at eq
        rw [eq,Vv (i-1) q0 j hj,Nat.sub_add_cancel (by omega : 1 ≤ i)]
        have low := R.source i hi
        have address : p+ids i*ps+j<d := by omega
        rw [first _ (Or.inl (by rw [word_exact (address.trans_le (Nat.le_add_right _ _ |>.trans R.fit))];exact address))]

end WMI.PivotCache.ReverseMirror.Pitched
