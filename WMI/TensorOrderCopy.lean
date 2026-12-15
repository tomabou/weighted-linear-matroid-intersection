import WMI.TensorTable

/-! Apply an already resident ordered label list to scalar rows in linear
time. The label list may contain repetitions; sorting is a separate step. -/
namespace WMI.TensorPrune.OrderCopy

open WMI.RAM WMI.Packed WMI.Packed.Walk

variable {b : ℕ}

def body : List Op :=
  [.load 175 171, .alu .add 175 170 175, .load 176 175, .store 172 176,
   .alu .add 171 171 174, .alu .add 172 172 174, .alu .sub 173 173 174]

def row : Cmd := .loop 173 (block body)

def rowBill (k : ℕ) := 1+9*k

structure Args (s : State b) (src order dst k : ℕ) : Prop where
  input : s.reg 170 = word b src
  labels : s.reg 171 = word b order
  output : s.reg 172 = word b dst
  count : s.reg 173 = word b k
  one : s.reg 174 = word b 1

structure Room (b src order dst n k : ℕ) : Prop where
  inFit : src+n ≤ 2^b
  labelFit : order+k ≤ 2^b
  outFit : dst+k ≤ 2^b
  cntFit : k < 2^b
  inputApart : src+n ≤ dst ∨ dst+k ≤ src
  labelApart : order+k ≤ dst ∨ dst+k ≤ order

def wordAt (s : State b) (i : ℕ) := s.mem (word b i)

theorem row_exec {s : State b} {src order dst n k : ℕ}
    (h : Args s src order dst k) (hr : Room b src order dst n k)
    (hv : ∀ i<k, (wordAt s (order+i)).val<n) :
    ∃ t, Exec row s (rowBill k) t ∧ Row.Frame s t dst k ∧
      Args t src (order+k) (dst+k) 0 ∧
      ∀ i<k, wordAt t (dst+i) = wordAt s (src+(wordAt s (order+i)).val) := by
  induction k generalizing s order dst with
  | zero =>
    exact ⟨s, by simpa [row,rowBill] using (.stop h.count : Exec (.loop 173 _) s 1 s),
      fun _ _ => rfl, by simpa using h, fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ k ih =>
    let l := wordAt s order
    let u := execute body s
    have hlt : l.val<n := by simpa [l] using hv 0 (Nat.succ_pos _)
    have hm : u.mem = (s.write (word b dst) (wordAt s (src+l.val))).mem := by
      change (s.write (s.reg 172) (s.mem (Bin.eval .add (s.reg 170) (s.mem (s.reg 171))))).mem = _
      rw [h.output,h.input,h.labels]
      change (s.write (word b dst) (s.mem (Bin.eval .add (word b src) l))).mem = _
      rw [← word_round l, wAdd]
      simp [wordAt,l]
    have huf : Row.Frame s u dst 1 := by
      intro z hz
      rw [hm, State.write_ne]
      intro hz'
      have hf := hr.outFit
      rw [hz',word_exact (by omega)] at hz
      omega
    have hu : Args u src (order+1) (dst+1) k := by
      refine ⟨h.input, ?_, ?_, ?_, h.one⟩
      · change Bin.eval .add (s.reg 171) (s.reg 174) = _
        rw [h.labels,h.one,wAdd]
      · change Bin.eval .add (s.reg 172) (s.reg 174) = _
        rw [h.output,h.one,wAdd]
      · change Bin.eval .sub (s.reg 173) (s.reg 174) = _
        rw [h.count,h.one,wSub hr.cntFit (by omega)]
        rfl
    have hR : Room b src (order+1) (dst+1) n k := by
      cases hr
      constructor <;> first | assumption | omega
    have hlabel (i : ℕ) (hi : i<k) : wordAt u (order+1+i) = wordAt s (order+(i+1)) := by
      rw [show order+1+i=order+(i+1) by omega]
      apply huf
      have hf := hr.labelFit
      rw [word_exact (by omega)]
      have ha := hr.labelApart
      omega
    obtain ⟨t,ht,hf,hfinal,hout⟩ := ih hu hR (fun i hi => by rw [hlabel i hi]; exact hv _ (by omega))
    refine ⟨t,?_,?_,?_,?_⟩
    · rw [show rowBill (k+1)=1+body.length+1+rowBill k by simp [body,rowBill]; omega]
      exact .more (h.count ▸ wNonzero hr.cntFit (Nat.succ_pos _)) (block_exec _ _) ht
    · intro p hp
      exact (hf p (by omega)).trans (huf p (by omega))
    · simpa [Nat.add_assoc,Nat.add_comm 1 k] using hfinal
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero,Nat.add_zero]
        have hp := hr.outFit
        have hn : (word b dst).val<dst+1 := by rw [word_exact (by omega)]; omega
        change t.mem (word b dst) = _
        rw [hf _ (Or.inl hn),hm,State.write_eq]
      | succ i =>
        have hh : i<k := by omega
        rw [show dst+(i+1)=dst+1+i by omega,hout i hh,hlabel i hh]
        apply huf
        have hb := hr.inFit
        have ha := hr.inputApart
        have hl := hv (i+1) hi
        rw [word_exact (by omega)]
        omega

theorem row_saves (z : Reg) (hz : 177≤z.val) : Rows.saves z row = true := by
  have ne (a : Reg) (ha : a.val < 177) : z ≠ a := fun h => by rw [h] at hz; omega
  simp [row,body,block,Rows.saves,Rows.silent,ne 171 (by decide),ne 172 (by decide),
    ne 173 (by decide),ne 175 (by decide),ne 176 (by decide)]


def tableHead : List Op :=
  [.mov 170 180,.mov 171 181,.mov 172 182,.mov 173 183,.mov 174 186]
def tableBump : List Op :=
  [.alu .add 180 180 184,.mov 182 172,.alu .sub 185 185 186]
def tableBody : Cmd := .seq (block tableHead) (.seq row (block tableBump))
def table : Cmd := .loop 185 tableBody

def tableBill (r k : ℕ) := 1+(10+rowBill k)*r

structure TableArgs (s : State b) (src order dst n k r : ℕ) : Prop where
  input : s.reg 180 = word b src
  labels : s.reg 181 = word b order
  output : s.reg 182 = word b dst
  cols : s.reg 183 = word b k
  stride : s.reg 184 = word b n
  rows : s.reg 185 = word b r
  one : s.reg 186 = word b 1

structure TableRoom (b src order dst n k r : ℕ) : Prop where
  inFit : src+r*n ≤ 2^b
  labelFit : order+k ≤ 2^b
  outFit : dst+r*k ≤ 2^b
  colsFit : k < 2^b
  rowsFit : r < 2^b
  inputApart : src+r*n ≤ dst ∨ dst+r*k ≤ src
  labelApart : order+k ≤ dst ∨ dst+r*k ≤ order

theorem table_exec {s : State b} {src order dst n k r : ℕ}
    (h : TableArgs s src order dst n k r) (hr : TableRoom b src order dst n k r)
    (hv : ∀ i<k, (wordAt s (order+i)).val<n) :
    ∃ t, Exec table s (tableBill r k) t ∧ Row.Frame s t dst (r*k) ∧
      TableArgs t (src+r*n) order (dst+r*k) n k 0 ∧
      ∀ j<r, ∀ i<k, wordAt t (dst+j*k+i) = wordAt s (src+j*n+(wordAt s (order+i)).val) := by
  induction r generalizing s src dst with
  | zero =>
    exact ⟨s, by simpa [table,tableBill] using (.stop h.rows : Exec (.loop 185 _) s 1 s),
      fun _ _ => rfl, by simpa using h, fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ r ih =>
    let a := execute tableHead s
    have hs := hr.inFit
    have hd := hr.outFit
    have ha := hr.inputApart
    have hl := hr.labelApart
    simp only [Nat.succ_mul] at hs hd ha hl
    have hA : Args a src order dst k := ⟨h.input,h.labels,h.output,h.cols,h.one⟩
    have hR : Room b src order dst n k :=
      ⟨by omega,hr.labelFit,by omega,hr.colsFit,by omega,by omega⟩
    obtain ⟨u,hu,huf,hf,hvalue⟩ := row_exec hA hR hv
    have keeps (w : Reg) (hw : 177 ≤ w.val) : u.reg w = s.reg w := by
      have ne (z : Reg) (hz : z.val < 177) : w ≠ z := fun h => by rw [h] at hw; omega
      rw [Rows.saved hu w (row_saves _ hw)]
      simp [a,tableHead,Op.exec,State.put,ne 170 (by decide),ne 171 (by decide),
        ne 172 (by decide),ne 173 (by decide),ne 174 (by decide)]
    let v := execute tableBump u
    have hV : TableArgs v (src+n) order (dst+k) n k r := by
      refine ⟨?_,(keeps _ (by decide)).trans h.labels,hf.output,(keeps _ (by decide)).trans h.cols,
        (keeps _ (by decide)).trans h.stride,?_,(keeps _ (by decide)).trans h.one⟩
      · change Bin.eval .add (u.reg 180) (u.reg 184) = _
        rw [keeps _ (by decide),keeps _ (by decide),h.input,h.stride,wAdd]
      · change Bin.eval .sub (u.reg 185) (u.reg 186) = _
        rw [keeps _ (by decide),keeps _ (by decide),h.rows,h.one,wSub hr.rowsFit (by omega)]
        rfl
    have hVR : TableRoom b (src+n) order (dst+k) n k r :=
      ⟨by omega,hr.labelFit,by omega,hr.colsFit,Nat.lt_of_succ_lt hr.rowsFit,by omega,by omega⟩
    have hkey (i : ℕ) (hi : i<k) : wordAt v (order+i) = wordAt s (order+i) := by
      apply huf
      have ht := hr.labelFit
      rw [word_exact (by omega)]
      omega
    obtain ⟨t,ht,htf,hfinal,hout⟩ := ih hV hVR (fun i hi => hkey i hi ▸ hv i hi)
    have hex : Exec table s (tableBill (r+1) k) t := by
      rw [show tableBill (r+1) k = 1+(tableHead.length+(rowBill k+tableBump.length))+1+tableBill r k by
        simp [tableBill,tableHead,tableBump,Nat.mul_succ]; omega]
      exact .more (h.rows ▸ wNonzero hr.rowsFit (by omega))
        (.seq (block_exec _ _) (.seq hu (block_exec _ _))) ht
    refine ⟨t,hex,?_,?_,?_⟩
    · intro z hz'
      simp only [Nat.succ_mul] at hz'
      exact (htf z (by omega)).trans (huf z (by omega))
    · simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm n,Nat.add_comm k] using hfinal
    · intro j hj i hi
      by_cases jz : j=0
      · subst j
        simp only [Nat.zero_mul,Nat.add_zero]
        have hm : wordAt t (dst+i) = wordAt u (dst+i) := by
          apply htf
          have := hr.outFit
          rw [word_exact (by omega)]
          omega
        rw [hm]
        exact hvalue i hi
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jz
        have hmul := Nat.mul_le_mul_right n (show j+1≤r by omega)
        have hcol := hv i hi
        rw [Nat.succ_mul] at hmul
        rw [show dst+(j+1)*k+i = dst+k+j*k+i by rw [Nat.succ_mul]; omega]
        rw [hout j (by omega) i hi,hkey i hi]
        rw [show src+(j+1)*n+(wordAt s (order+i)).val =
          src+n+j*n+(wordAt s (order+i)).val by rw [Nat.succ_mul]; omega]
        apply huf
        rw [word_exact (by omega)]
        omega

theorem compiled {s : State b} {src order dst n k r : ℕ}
    (h : TableArgs s src order dst n k r) (hr : TableRoom b src order dst n k r)
    (hv : ∀ i<k, (wordAt s (order+i)).val<n) (pc : table.span < 2^b) :
    ∃ t, RAM.run (compile table) (tableBill r k+1) (word b 0) s = some t ∧
      Row.Frame s t dst (r*k) ∧
      ∀ j<r, ∀ i<k, wordAt t (dst+j*k+i) = wordAt s (src+j*n+(wordAt s (order+i)).val) := by
  obtain ⟨t,he,hf,_,hv⟩ := table_exec h hr hv
  exact ⟨t,he.run_compile pc,hf,hv⟩

end WMI.TensorPrune.OrderCopy
