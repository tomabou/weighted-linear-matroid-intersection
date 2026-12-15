import WMI.PivotGather

/-! Read the selected square minor from an immutable scalar matrix and
write the row-major augmented matrix [K | I]. This is a fixed Word-RAM
command; even identity initialization is charged. No inverse or field
oracle appears in this pass. -/
namespace WMI.TensorPrune.Augment
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.PivotCache.Word

variable {F : Type} [Field F] {b q H k src tape dst : ℕ}
  {s t : State b} {e : F ≃ Fin q}

def init (e : F ≃ Fin q) : List Op :=
  [.mov 164 163,.lit 165 0,.lit 166 1,.lit 167 (e 0).val,.lit 168 (e 1).val]

def rowStart : List Op :=
  [.load 169 161,.alu .mul 169 169 163,.alu .add 169 160 169,.mov 170 162,.mov 173 163]

def copyItem : List Op :=
  [.load 177 169,.store 170 177,.alu .add 169 169 166,.alu .add 170 170 166,.alu .sub 173 173 166]

def copy : Cmd := .loop 173 (block copyItem)
def idStart : List Op := [.mov 173 163,.lit 176 0]
def hit : List Op := [.mov 177 168]
def miss : List Op := [.mov 177 167,.mov 178 178]
def idTest : Op := .alu .eq 178 165 176

def idSelect : Cmd := .seq (.op idTest) (.branch 178 (block hit) (block miss))
def idStore : List Op :=
  [.store 170 177,.alu .add 170 170 166,.alu .add 176 176 166,.alu .sub 173 173 166]
def idItem : Cmd := .seq idSelect (block idStore)
def identity : Cmd := .loop 173 idItem

def rowEnd : List Op :=
  [.mov 162 170,.alu .add 161 161 166,.alu .add 165 165 166,.alu .sub 164 164 166]

def row : Cmd := .seq (block rowStart) (.seq copy (.seq (block idStart) (.seq identity (block rowEnd))))
def sweep : Cmd := .loop 164 row
def code (e : F ≃ Fin q) : Cmd := .seq (block (init e)) sweep

def ticks (k : ℕ) := 6+k*(15+17*k)

structure CopyArgs (s : State b) (p d n : ℕ) : Prop where
  src : s.reg 169 = word b p
  dst : s.reg 170 = word b d
  rem : s.reg 173 = word b n
  one : s.reg 166 = word b 1

theorem copy_exec {p d n : ℕ} (A : CopyArgs s p d n)
    (sp : p+n≤2^b) (dp : d+n≤2^b) (count : n<2^b) (apart : p+n≤d ∨ d+n≤p) :
    ∃ t, Exec copy s (1+7*n) t ∧ t.reg 170 = word b (d+n) ∧
      Gather.Outside s t d n ∧ ∀ j<n, t.mem (word b (d+j)) = s.mem (word b (p+j)) := by
  induction n generalizing s p d with
  | zero =>
    exact ⟨s,.stop A.rem,by simpa using A.dst,fun _ _=>rfl,fun _ h=>False.elim (by omega)⟩
  | succ n ih =>
    let u := execute copyItem s
    have mem : u.mem = (s.write (word b d) (s.mem (word b p))).mem := by
      change (s.write (s.reg 170) (s.mem (s.reg 169))).mem=_
      rw [A.src,A.dst]
    have B : CopyArgs u (p+1) (d+1) n := by
      refine ⟨?_,?_,?_,A.one⟩
      · change Bin.eval .add (s.reg 169) (s.reg 166) = _
        rw [A.src,A.one,wAdd]
      · change Bin.eval .add (s.reg 170) (s.reg 166) = _
        rw [A.dst,A.one,wAdd]
      · change Bin.eval .sub (s.reg 173) (s.reg 166) = _
        rw [A.rem,A.one,wSub count (by omega)]
        rfl
    obtain ⟨t,rt,last,fr,V⟩ := ih B (by omega) (by omega) (by omega) (by omega)
    refine ⟨t,?_,?_,?_,?_⟩
    · rw [show 1+7*(n+1)=1+copyItem.length+1+(1+7*n) by simp [copyItem];omega]
      exact .more (A.rem ▸ wNonzero count (by omega)) (block_exec _ _) rt
    · rwa [show d+(n+1)=d+1+n by omega]
    · intro a ha
      rw [fr _ (by omega),mem,State.write_ne]
      intro h
      rw [h,word_exact (by omega)] at ha
      omega
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        rw [fr _ (Or.inl (by rw [word_exact (by omega)];omega)),mem,State.write_eq]
      | succ j =>
        have pos (a : ℕ) : a+(j+1)=a+1+j := by omega
        rw [pos d,pos p,V _ (by omega),mem,State.write_ne]
        intro eq
        have hh := congrArg Fin.val eq
        rw [word_exact (by omega),word_exact (by omega)] at hh
        omega

structure IdArgs (e : F ≃ Fin q) (s : State b) (d row col n : ℕ) : Prop where
  dst : s.reg 170 = word b d
  row : s.reg 165 = word b row
  col : s.reg 176 = word b col
  rem : s.reg 173 = word b n
  one : s.reg 166 = word b 1
  zeroField : s.reg 167 = enc e b 0
  oneField : s.reg 168 = enc e b 1

private theorem select_saves (z : Reg) (a : z≠177) (b : z≠178) :
    Rows.saves z idSelect = true := by
  simp [idSelect,idTest,hit,miss,block,Rows.saves,Rows.silent,a,b]

private theorem id_select {d row col n : ℕ} (A : IdArgs e s d row col n)
    (rw' : row<2^b) (cw : col<2^b) (one : 1<2^b) :
    ∃ u, Exec idSelect s 4 u ∧ u.mem=s.mem ∧
      u.reg 177 = enc e b (if row=col then 1 else 0) := by
  let v := idTest.exec s
  have t : v.reg 178 = word b (if row=col then 1 else 0) := by
    change (Bin.eval .eq (s.reg 165) (s.reg 176)) = _
    rw [A.row,A.col,Bin.eval,word_exact rw',word_exact cw]
  by_cases eq : row=col
  · have f : v.reg 178 ≠ word b 0 := by rw [t,ite_eq_left eq];exact wNonzero one (by decide)
    have vv : (execute hit v).reg 177 = enc e b (if row=col then 1 else 0) := by
      rw [ite_eq_left eq]
      exact A.oneField
    exact ⟨execute hit v,.seq .op (.yes f (block_exec hit v)),rfl,vv⟩
  · have f : v.reg 178 = word b 0 := by rw [t,ite_eq_right eq]
    have vv : (execute miss v).reg 177 = enc e b (if row=col then 1 else 0) := by
      rw [ite_eq_right eq]
      exact A.zeroField
    exact ⟨execute miss v,.seq .op (.no f (block_exec miss v)),rfl,vv⟩

theorem identity_exec {d row col n : ℕ} (A : IdArgs e s d row col n)
    (fit : d+n≤2^b) (nfit : n<2^b) (colfit : col+n≤2^b)
    (rowfit : row<2^b) (one : 1<2^b) :
    ∃ t, Exec identity s (1+10*n) t ∧ t.reg 170=word b (d+n) ∧
      Gather.Outside s t d n ∧
      ∀ j<n,t.mem (word b (d+j)) = enc e b (if row=col+j then 1 else 0) := by
  induction n generalizing s d col with
  | zero => exact ⟨s,.stop A.rem,by simpa using A.dst,fun _ _=>rfl,
      fun _ h=>False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨v,rv,mv,val⟩ := id_select A rowfit (by omega) one
    let u := execute idStore v
    have stable (z : Reg) (a : z≠177) (b : z≠178) :=
      Rows.saved rv z (select_saves z a b)
    have mem : u.mem =
        (s.write (word b d) (enc e b (if row=col then 1 else 0))).mem := by
      change (v.write (v.reg 170) (v.reg 177)).mem = _
      rw [stable 170 (by decide) (by decide),A.dst,val]
      simp only [State.write,mv]
    have B : IdArgs e u (d+1) row (col+1) n := by
      refine ⟨?_,(stable 165 (by decide) (by decide)).trans A.row,?_,?_, 
        (stable 166 (by decide) (by decide)).trans A.one,
        (stable 167 (by decide) (by decide)).trans A.zeroField,
        (stable 168 (by decide) (by decide)).trans A.oneField⟩
      · change Bin.eval .add (v.reg 170) (v.reg 166) = _
        rw [stable 170 (by decide) (by decide),stable 166 (by decide) (by decide),A.dst,A.one,wAdd]
      · change Bin.eval .add (v.reg 176) (v.reg 166) = _
        rw [stable 176 (by decide) (by decide),stable 166 (by decide) (by decide),A.col,A.one,wAdd]
      · change Bin.eval .sub (v.reg 173) (v.reg 166) = _
        rw [stable 173 (by decide) (by decide),stable 166 (by decide) (by decide),A.rem,A.one,wSub nfit (by omega)]
        rfl
    obtain ⟨t,rt,last,fr,V⟩ := ih B (by omega) (by omega) (by omega)
    refine ⟨t,?_,?_,?_,?_⟩
    · rw [show 1+10*(n+1)=1+(4+idStore.length)+1+(1+10*n) by simp [idStore];omega]
      exact .more (A.rem ▸ wNonzero nfit (by omega)) (.seq rv (block_exec _ _)) rt
    · rwa [show d+(n+1)=d+1+n by omega]
    · intro a ha
      rw [fr _ (by omega),mem,State.write_ne]
      intro h
      rw [h,word_exact (by omega)] at ha
      omega
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        rw [fr _ (Or.inl (by rw [word_exact (by omega)];omega)),mem,State.write_eq]
      | succ j =>
        have pos (a : ℕ) : a+(j+1)=a+1+j := by omega
        rw [pos d,pos col,V _ (by omega)]



theorem copy_saves (z : Reg) (h : z≠169 ∧ z≠170 ∧ z≠173 ∧ z≠177) :
    Rows.saves z copy = true := by
  simp [copy,copyItem,block,Rows.saves,Rows.silent,h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem identity_saves (z : Reg) (h : z≠170 ∧ z≠173 ∧ z≠176 ∧ z≠177 ∧ z≠178) :
    Rows.saves z identity = true := by
  simp [identity,idItem,idStore,block,Rows.saves,Rows.silent,h.1,h.2.1,h.2.2.1,
    select_saves z h.2.2.2.1 h.2.2.2.2]

structure Args (s : State b) (src tape dst k : ℕ) : Prop where
  src : s.reg 160=word b src
  tape : s.reg 161=word b tape
  dst : s.reg 162=word b dst
  width : s.reg 163=word b k

structure Room (b src tape dst H k : ℕ) : Prop where
  sourceFit : src+H*k≤2^b
  tapeFit : tape+k≤2^b
  outputFit : dst+k*(2*k)≤2^b
  sourceApart : src+H*k≤dst ∨ dst+k*(2*k)≤src
  tapeApart : tape+k≤dst ∨ dst+k*(2*k)≤tape
  countFit : k<2^b
  oneFit : 1<2^b

def MatrixImage (e : F ≃ Fin q) (s : State b) (src : ℕ) (M : Matrix (Fin H) (Fin k) F) : Prop :=
  ∀ (i : Fin H) (j : Fin k),
    s.mem (word b (src+i.val*k+j.val)) = enc e b (M i j)

def Tape (s : State b) (tape : ℕ) (sel : Fin k → Fin H) : Prop :=
  ∀ i : Fin k, s.mem (word b (tape+i.val)) = word b (sel i).val

def Image (e : F ≃ Fin q) (s : State b) (dst : ℕ)
    (M : Matrix (Fin H) (Fin k) F) (sel : Fin k → Fin H) : Prop :=
  ∀ i j : Fin k,
    s.mem (word b (dst+i.val*(2*k)+j.val)) = enc e b (M (sel i) j) ∧
    s.mem (word b (dst+i.val*(2*k)+k+j.val)) = enc e b (if i=j then 1 else 0)

structure SweepArgs (e : F ≃ Fin q) (s : State b)
    (src tape dst k first remaining : ℕ) : Prop where
  src : s.reg 160 = word b src
  tape : s.reg 161 = word b (tape+first)
  dst : s.reg 162 = word b (dst+first*(2*k))
  width : s.reg 163 = word b k
  count : s.reg 164 = word b remaining
  index : s.reg 165 = word b first
  one : s.reg 166 = word b 1
  zeroField : s.reg 167 = enc e b 0
  oneField : s.reg 168 = enc e b 1

private theorem tape_at (R : Room b src tape dst H k)
    (i : Fin k) : tape+i.val<2^b := by
  have := i.isLt
  have := R.tapeFit
  omega

private theorem src_row_bound (i : Fin H) : src+i.val*k+k≤src+H*k := by
  have h := Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  omega

private theorem out_row_bound {i : ℕ} (hi : i<k) : dst+i*(2*k)+(2*k)≤dst+k*(2*k) := by
  have h := Nat.mul_le_mul_right (2*k) (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  omega

theorem row_exec {i m : ℕ} (A : SweepArgs e s src tape dst k i (m+1))
    (R : Room b src tape dst H k) (d : i+(m+1)=k)
    (sel : Fin k → Fin H) (T : Tape s tape sel) :
    let I : Fin k := ⟨i,by omega⟩
    let target := dst+i*(2*k)
    ∃ t, Exec row s (13+17*k) t ∧ SweepArgs e t src tape dst k (i+1) m ∧
      Gather.Outside s t target (2*k) ∧
      (∀ j : Fin k,
        t.mem (word b (target+j.val)) = s.mem (word b (src+(sel I).val*k+j.val)) ∧
        t.mem (word b (target+k+j.val)) = enc e b (if I=j then 1 else 0)) := by
  intro I target
  let v := execute rowStart s
  let source := src+(sel I).val*k
  have hd : target+k+k ≤ 2^b := by
    have h := out_row_bound (dst:=dst) I.isLt
    have f := R.outputFit
    change target+2*k≤_ at h
    omega
  have hs : source+k≤2^b := (src_row_bound (src:=src) (sel I)).trans R.sourceFit
  have sep : source+k≤target ∨ target+k≤source := by
    have a := R.sourceApart
    have b := src_row_bound (src:=src) (k:=k) (sel I)
    have c := out_row_bound (dst:=dst) I.isLt
    change source+k≤_ at b
    change target+2*k≤_ at c
    dsimp [source,target] at *
    omega
  have E : CopyArgs v source target k := by
    refine ⟨?_,A.dst,A.width,A.one⟩
    change Bin.eval .add (s.reg 160) (Bin.eval .mul (s.mem (s.reg 161)) (s.reg 163)) = _
    rw [A.src,A.tape,A.width,T I,wMul,wAdd]
  obtain ⟨u,uc,cursor,frC,left⟩ := copy_exec E hs (by omega) R.countFit sep
  let x := execute idStart u
  have keep (z : Reg) (h : z≠169 ∧ z≠170 ∧ z≠173 ∧ z≠177) : u.reg z=s.reg z := by
    refine (Rows.saved uc z (copy_saves z h)).trans ?_
    have hn (a : Reg) (ha : a=169 ∨ a=170 ∨ a=173) : z≠a := by
      rcases ha with rfl|rfl|rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
    exact Rows.saved (block_exec rowStart s) z (by simp [rowStart,block,Rows.saves,Rows.silent,
      hn 169 (by decide),hn 170 (by decide),hn 173 (by decide)])
  have IX : IdArgs e x (target+k) i 0 k :=
    ⟨cursor,(keep 165 (by decide)).trans A.index,rfl,(keep 163 (by decide)).trans A.width,
      (keep 166 (by decide)).trans A.one,(keep 167 (by decide)).trans A.zeroField,
      (keep 168 (by decide)).trans A.oneField⟩
  obtain ⟨y,rt,nd,frI,right⟩ := identity_exec IX hd R.countFit (by have := R.countFit;omega)
    (I.isLt.trans R.countFit) R.oneFit
  let z := execute rowEnd y
  have keep' (z : Reg) (h : z≠169∧z≠170∧z≠173∧z≠176∧z≠177∧z≠178) : y.reg z=s.reg z :=
    (Rows.saved rt z (identity_saves z ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩)).trans
      ((Rows.saved (block_exec idStart u) z (by simp [idStart,block,Rows.saves,Rows.silent,h.2.2.1,h.2.2.2.1])).trans
        (keep z ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1⟩))
  have next : SweepArgs e z src tape dst k (i+1) m := by
    refine ⟨(keep' 160 (by decide)).trans A.src,?_,?_,(keep' 163 (by decide)).trans A.width,?_,?_,
      (keep' 166 (by decide)).trans A.one,(keep' 167 (by decide)).trans A.zeroField,
      (keep' 168 (by decide)).trans A.oneField⟩
    · change Bin.eval .add (y.reg 161) (y.reg 166) = _
      rw [keep' 161 (by decide),keep' 166 (by decide),A.tape,A.one,wAdd,Nat.add_assoc]
    · change y.reg 170 = _
      rw [nd,Nat.succ_mul]
      change word b (dst+i*(2*k)+k+k) = _
      congr 1;omega
    · change Bin.eval .sub (y.reg 164) (y.reg 166) = _
      rw [keep' 164 (by decide),keep' 166 (by decide),A.count,A.one,wSub
        (show m+1<2^b from (by omega : m+1≤k).trans_lt R.countFit) (by omega)]
      rfl
    · change Bin.eval .add (y.reg 165) (y.reg 166) = _
      rw [keep' 165 (by decide),keep' 166 (by decide),A.index,A.one,wAdd]
  refine ⟨z,?_,next,?_,?_⟩
  · have bill : 13+17*k = 5+((1+7*k)+(2+((1+10*k)+4))) := by omega
    rw [bill]
    exact .seq (block_exec _ _) (.seq uc (.seq (block_exec _ _) (.seq rt (block_exec _ _))))
  · intro a f
    exact (frI a (by omega)).trans (frC a (by omega))
  · intro j
    have hj := j.isLt
    have eij : i=j.val ↔ I=j := ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
    refine ⟨?_,?_⟩
    · exact (frI _ (Or.inl (by rw [word_exact (by omega)];omega))).trans (left j.val hj)
    · have h := right j.val hj
      change y.mem (word b (target+k+j.val)) = _
      simpa only [Nat.zero_add,eij] using h


private theorem pos_step (dst k i : ℕ) : dst+(i+1)*(2*k)=dst+i*(2*k)+2*k := by
  rw [Nat.succ_mul,Nat.add_assoc]

theorem sweep_exec {i m : ℕ} (A : SweepArgs e s src tape dst k i m)
    (R : Room b src tape dst H k) (d : i+m=k) (sel : Fin k → Fin H)
    (T : Tape s tape sel) :
    ∃ t, Exec sweep s (1+(15+17*k)*m) t ∧
      Gather.Outside s t (dst+i*(2*k)) (m*(2*k)) ∧
      ∀ j : Fin k, i≤j.val → ∀ a : Fin k,
        t.mem (word b (dst+j.val*(2*k)+a.val)) = s.mem (word b (src+(sel j).val*k+a.val)) ∧
        t.mem (word b (dst+j.val*(2*k)+k+a.val)) = enc e b (if j=a then 1 else 0) := by
  induction m generalizing i s with
  | zero =>
    exact ⟨s,.stop A.count,fun _ _=>rfl,fun j h=>False.elim (by have := j.isLt;omega)⟩
  | succ m ih =>
    let I : Fin k := ⟨i,by omega⟩
    let first := dst+i*(2*k)
    obtain ⟨v,run,next,fr,data⟩ := row_exec A R d sel T
    have he : first+2*k≤dst+k*(2*k) := out_row_bound I.isLt
    have low : dst≤first := by dsimp [first];omega
    have T' : Tape v tape sel := by
      intro j
      have hval := tape_at R j
      have jlt := j.isLt
      have sep := R.tapeApart
      rw [fr _ (by rw [word_exact hval]; change tape+j.val<first ∨ first+2*k≤tape+j.val;omega)]
      exact T j
    obtain ⟨t,rest,frame,tail⟩ := ih next (by omega) T'
    refine ⟨t,?_,?_,?_⟩
    · rw [show 1+(15+17*k)*(m+1) = 1+(13+17*k)+1+(1+(15+17*k)*m) by
        rw [Nat.mul_succ];omega]
      exact .more (A.count ▸ wNonzero (show m+1<2^b from
        (by omega : m+1≤k).trans_lt R.countFit) (by omega)) run rest
    · intro a ha
      rw [show (m+1)*(2*k)=m*(2*k)+2*k from Nat.succ_mul m (2*k)] at ha
      rw [pos_step] at frame
      have h₁ : a.val<first+2*k ∨ (first+2*k)+m*(2*k)≤a.val := by
        change a.val<first ∨ first+(m*(2*k)+2*k)≤a.val at ha
        omega
      have h₂ : a.val<first ∨ first+2*k≤a.val := by
        change a.val<first ∨ first+(m*(2*k)+2*k)≤a.val at ha
        omega
      exact (frame a h₁).trans (fr a h₂)
    · intro j hj a
      rcases eq_or_lt_of_le hj with eq|lt
      · have je : j=I := Fin.ext eq.symm
        subst j
        have hk := a.isLt
        have hfull := R.outputFit
        have left : (word b (first+a.val)).val < dst+(i+1)*(2*k) := by
          rw [pos_step,word_exact (by omega)]
          omega
        have right : (word b (first+k+a.val)).val < dst+(i+1)*(2*k) := by
          rw [pos_step,word_exact (by omega)]
          omega
        exact ⟨(frame _ (.inl left)).trans (data a).1,(frame _ (.inl right)).trans (data a).2⟩
      · obtain ⟨l,r⟩ := tail j (by omega) a
        have hb := src_row_bound (src:=src) (k:=k) (sel j)
        have ha := a.isLt
        have hh := R.sourceFit
        have sep := R.sourceApart
        have hfit : src+(sel j).val*k+a.val<2^b := by omega
        have faddr : (word b (src+(sel j).val*k+a.val)).val<first ∨
            first+2*k≤(word b (src+(sel j).val*k+a.val)).val := by
          rw [word_exact hfit]
          omega
        exact ⟨l.trans (fr _ faddr),r⟩

def Selected (M : Matrix (Fin H) (Fin k) F) (sel : Fin k → Fin H) : Matrix (Fin k) (Fin k) F :=
  M.submatrix sel id

def aug (K : Matrix (Fin k) (Fin k) F) (i : Fin k) (j : Fin (2*k)) : F :=
  if h : j.val<k then K i ⟨j.val,h⟩ else if i.val=j.val-k then 1 else 0

theorem Image.read_aug {M : Matrix (Fin H) (Fin k) F} {sel : Fin k → Fin H}
    (I : Image e s dst M sel) (i : Fin k) (j : Fin (2*k)) :
    s.mem (word b (dst+i.val*(2*k)+j.val)) = enc e b (aug (Selected M sel) i j) := by
  unfold aug
  by_cases h : j.val<k
  · rw [dite_eq_left h]
    exact (I i ⟨j.val,h⟩).1
  · rw [dite_eq_right h]
    let j' : Fin k := ⟨j.val-k,by have := j.isLt;omega⟩
    have hjo : j.val=k+j'.val := by dsimp [j'];omega
    have he : i.val=j.val-k ↔ i=j' := ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
    simp only [he]
    rw [hjo]
    simpa only [Nat.add_assoc] using (I i j').2

theorem exec (e : F ≃ Fin q) (A : Args s src tape dst k)
    (R : Room b src tape dst H k) (M : Matrix (Fin H) (Fin k) F)
    (sel : Fin k → Fin H) (XI : MatrixImage e s src M) (T : Tape s tape sel) :
    ∃ t, Exec (code e) s (ticks k) t ∧ Gather.Outside s t dst (k*(2*k)) ∧
      MatrixImage e t src M ∧ Tape t tape sel ∧ Image e t dst M sel := by
  let v := execute (init e) s
  have initArgs : SweepArgs e v src tape dst k 0 k :=
    ⟨A.src,by change s.reg 161 = _; simpa using A.tape,
      by change s.reg 162 = _; simpa using A.dst,A.width,A.width,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,run,frame,out⟩ := sweep_exec initArgs R (by simp) sel (show Tape v tape sel from T)
  have fr : Gather.Outside s t dst (k*(2*k)) := by
    intro a h
    change t.mem a=v.mem a
    exact frame a (by simpa using h)
  refine ⟨t,?_,fr,?_,?_,?_⟩
  · unfold ticks
    rw [show 6+k*(15+17*k)=5+(1+(15+17*k)*k) by ring]
    exact .seq (block_exec _ _) run
  · intro i j
    have hb := src_row_bound (src:=src) (k:=k) i
    have hj := j.isLt
    have hs := R.sourceFit
    have sep := R.sourceApart
    rw [fr _ (by rw [word_exact (by omega)];omega)]
    exact XI i j
  · intro j
    have hj := j.isLt
    have hs := R.tapeFit
    have sep := R.tapeApart
    rw [fr _ (by rw [word_exact (by omega)];omega)]
    exact T j
  · intro i j
    obtain ⟨l,r⟩ := out i (by simp) j
    exact ⟨l.trans (XI (sel i) j),r⟩

def Preserved (z : Reg) : Prop :=
    z.val<161 ∨ z.val=163 ∨ z.val=171 ∨ z.val=172 ∨ z.val=174 ∨ z.val=175 ∨ 178<z.val

theorem saves (e : F ≃ Fin q) (z : Reg) (h : Preserved z) :
    Rows.saves z (code e) = true := by
  unfold Preserved at h
  have ne (a : Reg) (ha : a.val=161 ∨ a.val=162 ∨ 164≤a.val∧a.val≤170 ∨ a.val=173 ∨ 176≤a.val∧a.val≤178) :
      z≠a := by intro e; subst a;omega
  simp [code,init,sweep,row,rowStart,idStart,rowEnd,block,Rows.saves,Rows.silent,
    copy_saves z ⟨ne 169 (by decide),ne 170 (by decide),ne 173 (by decide),ne 177 (by decide)⟩,
    identity_saves z ⟨ne 170 (by decide),ne 173 (by decide),ne 176 (by decide),ne 177 (by decide),ne 178 (by decide)⟩,
    ne 161 (by decide),ne 162 (by decide),ne 164 (by decide),ne 165 (by decide),
    ne 166 (by decide),ne 167 (by decide),ne 168 (by decide),ne 169 (by decide),ne 170 (by decide),
    ne 173 (by decide),ne 176 (by decide)]

theorem compiled (e : F ≃ Fin q) (A : Args s src tape dst k)
    (R : Room b src tape dst H k) (M : Matrix (Fin H) (Fin k) F)
    (sel : Fin k → Fin H) (XI : MatrixImage e s src M) (T : Tape s tape sel)
    (pc : (code e).span<2^b) :
    ∃ t, RAM.run (compile (code e)) (ticks k+1) (word b 0) s=some t ∧
      Gather.Outside s t dst (k*(2*k)) ∧ MatrixImage e t src M ∧ Tape t tape sel ∧
      Image e t dst M sel ∧ (∀ z : Reg, Preserved z → t.reg z=s.reg z) := by
  obtain ⟨t,h,fr,hi,ht,aug⟩ := exec e A R M sel XI T
  exact ⟨t,h.run_compile pc,fr,hi,ht,aug,fun z hz=>Rows.saved h z (saves e z hz)⟩

end WMI.TensorPrune.Augment
