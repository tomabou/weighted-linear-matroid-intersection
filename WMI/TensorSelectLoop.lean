import WMI.TensorSelectEmit

/-! Fixed native pass for discovering independent scalar rows of a small
matrix. The source rows remain immutable; candidates use one scratch row.
The label output lists exactly the accepted rows in chronological order. -/
namespace WMI.TensorPrune.SelectLoop

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
open WMI.TensorPrune.Eliminate

variable {F : Type} [Field F] [DecidableEq F] {b q d : ℕ}

def head : List Op :=
  [.mov 155 210,.mov 156 211,.mov 157 203,.mov 158 215,
   .mov 181 211,.mov 182 212,.mov 183 213,.mov 184 202,.mov 185 215,.mov 186 203,
   .alu .add 200 214 202,.mov 201 217]
def bump : List Op := [.alu .add 210 210 215,.alu .sub 216 216 203,.alu .add 217 217 203]

def body (e : F ≃ Fin q) : Cmd :=
  .seq (block head) (.seq (SelectEmit.code e) (block bump))

def command (e : F ≃ Fin q) : Cmd := .loop 216 (body e)

def ticks (d cap m : ℕ) : ℕ := 1+((12+17*d)*cap+27*d+46)*m

structure Geometry where
  source : ℕ
  scratch : ℕ
  pivots : ℕ
  indices : ℕ
  out : ℕ
  times : ℕ
  minus : ℕ
  inv : ℕ
  cap : ℕ

structure Setup (s : State b) (g : Geometry) (pos k remaining : ℕ) : Prop where
  srcPtr : s.reg 210 = word b (g.source+pos*d)
  candidate : s.reg 211 = word b g.scratch
  history : s.reg 212 = word b g.pivots
  indices : s.reg 213 = word b g.indices
  chosen : s.reg 214 = word b g.out
  width : s.reg 215 = word b d
  left : s.reg 216 = word b remaining
  index : s.reg 217 = word b pos
  active : s.reg 202 = word b k
  one : s.reg 203 = word b 1
  mul : s.reg 174 = word b g.times
  sub : s.reg 175 = word b g.minus
  alphabet : s.reg 176 = word b q
  inv : s.reg 188 = word b g.inv

structure Room (b q d : ℕ) (g : Geometry) (m : ℕ) : Prop where
  a₀ : g.source+m*d ≤ g.scratch
  a₁ : g.scratch+d ≤ g.pivots
  a₂ : g.pivots+g.cap*d ≤ g.indices
  a₃ : g.indices+g.cap ≤ g.out
  a₄ : g.out+g.cap ≤ g.times
  a₅ : g.times+q*q ≤ g.minus
  a₆ : g.minus+q*q ≤ g.inv
  fit : g.inv+q ≤ 2^b
  qFit : q<2^b
  dFit : d<2^b
  capFit : g.cap<2^b
  mFit : m<2^b
  oneFit : 1<2^b

def Read (e : F ≃ Fin q) (s : State b) (g : Geometry) {m : ℕ}
    (M : Fin m → Vec F d) : Prop :=
  ∀ pos : Fin m, Cells e s (g.source+pos.val*d) (List.ofFn (M pos))

def Chosen (s : State b) (g : Geometry) {m : ℕ} (L : List (Fin m)) : Prop :=
  ∀ j (hj : j<L.length), s.mem (word b (g.out+j))=word b (L[j]'hj).val

def Frame (s t : State b) (g : Geometry) : Prop :=
  ∀ z : Word b, z.val<g.scratch ∨ g.out+g.cap≤z.val → t.mem z=s.mem z

def modelStep {m : ℕ} (V : Fin m → Vec F d)
    (p : List (Pivot F d) × List (Fin m)) (i : Fin m) :
    List (Pivot F d) × List (Fin m) :=
  match choose (reduce p.1 (V i)) with
  | none => p
  | some j => (Eliminate.append p.1 (V i) j,p.2++[i])

def model {m : ℕ} (V : Fin m → Vec F d) (todo : List (Fin m))
    (p : List (Pivot F d) × List (Fin m)) : List (Pivot F d) × List (Fin m) :=
  todo.foldl (modelStep V) p

omit [DecidableEq F] in
omit [DecidableEq F] in
theorem stable_body (e : F ≃ Fin q) (z : Reg) (hz : 187<z.val)
    (hn'' : z≠202) :
    Rows.saves z (SelectEmit.code e) = true := by
  simp [SelectEmit.code,SelectEmit.finish,SelectEmit.write,block,Rows.saves,Rows.silent,
    SelectEmit.keep_copy e z hz,hn'']


theorem step_exec (e : F ≃ Fin q) {s : State b} {g : Geometry} {m pos remaining : ℕ}
    (V : Fin m → Vec F d) (hpos : pos<m) (pr : List (Pivot F d) × List (Fin m))
    (h : Setup (q:=q) (d:=d) s g pos pr.1.length (remaining+1))
    (gR : Room b q d g m) (room : pr.1.length+(remaining+1)≤g.cap)
    (hm : Table e (·*·) s g.times) (hs : Table e (·-·) s g.minus)
    (hi : WMI.PivotCache.Append.Inverses e s g.inv)
    (hread : Read e s g V)
    (hHist : ElimSweep.History e s g.pivots g.indices pr.1)
    (hChosen : Chosen s g pr.2) (hLen : pr.1.length=pr.2.length) :
    let nxt := modelStep V pr ⟨pos,hpos⟩
    ∃ t k, Exec (body e) s k t ∧ k≤(12+17*d)*g.cap+27*d+44 ∧ Frame s t g ∧
      Setup (q:=q) (d:=d) t g (pos+1) nxt.1.length remaining ∧
      ElimSweep.History e t g.pivots g.indices nxt.1 ∧ Chosen t g nxt.2 ∧
      nxt.1.length=nxt.2.length ∧ nxt.1.length+remaining≤g.cap := by
  intro nxt
  let ix : Fin m := ⟨pos,hpos⟩
  let a := execute head s
  have hSource := gR.a₀
  have hSC := gR.a₁
  have hp := gR.a₂
  have hi₀ := gR.a₃
  have ho := gR.a₄
  have ht := gR.a₅
  have hx := gR.a₆
  have hFit := gR.fit
  have hcur : (pos+1)*d ≤ m*d := Nat.mul_le_mul_right _ (by omega)
  have hLenMul : (pr.1.length+1)*d ≤ g.cap*d := Nat.mul_le_mul_right _ (by omega)
  simp only [Nat.add_mul,Nat.one_mul] at hcur hLenMul
  have cArgs : WMI.PivotCache.StrideCopy.Ready a (g.source+pos*d) g.scratch d :=
    ⟨h.srcPtr,h.candidate,h.one,h.width⟩
  have sArgs : ElimSweep.Args (q:=q) (d:=d) a g.scratch g.pivots g.indices pr.1.length g.times g.minus :=
    ⟨h.candidate,h.history,h.indices,h.active,h.width,h.one,h.mul,h.sub,h.alphabet⟩
  have vArgs : SelectEmit.Args a (g.out+pr.1.length) pos pr.1.length := by
    refine ⟨?_,h.index,h.active,h.one⟩
    change Bin.eval .add (s.reg 214) (s.reg 202) = _
    rw [h.chosen,h.active,wAdd]
  have srcFit : g.source+pos*d+d≤2^b := by omega
  have srcSep : g.source+pos*d+d≤g.scratch ∨ g.scratch+d≤g.source+pos*d := Or.inl (by omega)
  have swRoom : ElimSweep.Room b q d g.scratch g.pivots g.indices pr.1.length g.times g.minus :=
    ⟨fun _ => ⟨by omega,by omega,by omega,by omega,gR.dFit,gR.qFit,gR.oneFit,
      Or.inl hSC,Or.inl (by omega),Or.inl (by omega)⟩,
      by omega,by omega,by have := gR.capFit; omega,Or.inl hSC,Or.inl (by omega)⟩
  have cmRoom : ElimCommit.Room b q g.scratch (g.pivots+pr.1.length*d) (g.indices+pr.1.length) d
      g.times g.inv :=
    ⟨by omega,by omega,by omega,gR.dFit,gR.qFit,gR.oneFit,by omega,hFit,
      Or.inl (by omega),Or.inr (by omega),Or.inr (by omega)⟩
  have hsrc : Cells e a (g.source+pos*d) (List.ofFn (V ix)) :=
    Cells.congr (s:=s) (t:=a) rfl (hread ix)
  have histA := ElimSweep.keep_history e hHist swRoom.rowsFit swRoom.idsFit swRoom.rowSep swRoom.idxSep
    (t := a) (fun _ _ => rfl)
  have capD : (pr.1.length+1)*d≤g.cap*d := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨u,k,hu,hk,hframe,hout⟩ :=
    SelectEmit.exec e pr.1 (V ix) cArgs srcFit srcSep sArgs swRoom cmRoom h.inv
      (show Table e (·*·) a g.times from hm) (show Table e (·-·) a g.minus from hs)
      (show WMI.PivotCache.Append.Inverses e a g.inv from hi)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (by omega) hsrc histA
      (Or.inl (by omega)) vArgs (by omega) (Or.inr (by omega)) (Or.inr (by omega))
  have keep (z : Reg) (hz : z.val ∈ ([174,175,176,188,203,210,211,212,213,214,215,216,217] : List ℕ)) :
      u.reg z = s.reg z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    have hz₀ : z.val=174 ∨ z.val=175 ∨ z.val=176 ∨ z.val=188 ∨ 203≤z.val := by omega
    have hc : Rows.saves z (SelectCopy.code e) = true := by
      simp [SelectCopy.code,SelectRow.program,Rows.saves,SelectCopy.copy_saves _ (by omega : 159<z.val),
        ElimSweep.command,ElimSweep.setup,ElimSweep.bump,block,Rows.silent,
        ElimSweep.row_saved _ (by omega : z.val<170 ∨ 172<z.val∧z.val<177 ∨ 180<z.val),
        ElimCommit.append_saves e z (by omega : z.val<60 ∨ 77<z.val),
        show z≠170 from fun he => by rw [he] at hz; omega,
        show z≠171 from fun he => by rw [he] at hz; omega,
        show z≠172 from fun he => by rw [he] at hz; omega,
        show z≠173 from fun he => by rw [he] at hz; omega,
        show z≠182 from fun he => by rw [he] at hz; omega,
        show z≠183 from fun he => by rw [he] at hz; omega,
        show z≠184 from fun he => by rw [he] at hz; omega,
        show z≠187 from fun he => by rw [he] at hz; omega]
    rw [Rows.saved hu z (by
      simp [SelectEmit.code,SelectEmit.finish,SelectEmit.write,block,Rows.saves,Rows.silent,hc,
        show z≠202 from fun he => by rw [he] at hz; omega])]
    simp [a,head,Op.exec,State.put,
      show z≠155 from fun he => by rw [he] at hz; omega,
      show z≠156 from fun he => by rw [he] at hz; omega,
      show z≠157 from fun he => by rw [he] at hz; omega,
      show z≠158 from fun he => by rw [he] at hz; omega,
      show z≠181 from fun he => by rw [he] at hz; omega,
      show z≠182 from fun he => by rw [he] at hz; omega,
      show z≠183 from fun he => by rw [he] at hz; omega,
      show z≠184 from fun he => by rw [he] at hz; omega,
      show z≠185 from fun he => by rw [he] at hz; omega,
      show z≠186 from fun he => by rw [he] at hz; omega,
      show z≠200 from fun he => by rw [he] at hz; omega,
      show z≠201 from fun he => by rw [he] at hz; omega]
  let t := execute bump u
  have targs {c' : ℕ} (hc' : u.reg 202 = word b c') :
      Setup (q:=q) (d:=d) t g (pos+1) c' remaining := by
    refine ⟨?_,(keep 211 (by decide)).trans h.candidate,
      (keep 212 (by decide)).trans h.history,(keep 213 (by decide)).trans h.indices,
      (keep 214 (by decide)).trans h.chosen,(keep 215 (by decide)).trans h.width,
      ?_,?_,hc',(keep 203 (by decide)).trans h.one,(keep 174 (by decide)).trans h.mul,
      (keep 175 (by decide)).trans h.sub,(keep 176 (by decide)).trans h.alphabet,
      (keep 188 (by decide)).trans h.inv⟩
    · change Bin.eval .add (u.reg 210) (u.reg 215) = _
      rw [keep 210 (by decide),keep 215 (by decide),h.srcPtr,h.width,wAdd,Nat.succ_mul,Nat.add_assoc]
    · change Bin.eval .sub (u.reg 216) (u.reg 203) = _
      rw [keep 216 (by decide),keep 203 (by decide),h.left,h.one,
        wSub (by have := gR.capFit; omega) (by omega)]
      rfl
    · change Bin.eval .add (u.reg 217) (u.reg 203) = _
      rw [keep 217 (by decide),keep 203 (by decide),h.index,h.one,wAdd]
  have ex : Exec (body e) s (12+(k+3)) t :=
    .seq (block_exec _ _) (.seq hu (block_exec _ _))
  simp only [Nat.add_mul,Nat.one_mul] at hframe
  have wholeFrame : Frame s t g := by
    intro z hz
    exact hframe _ (by
      intro he
      rw [he,word_exact (by omega)] at hz
      omega) (by omega) (by omega) (by omega)
  have oldLabels : Chosen t g pr.2 := by
    intro j hj
    have hJ : j<pr.1.length := by omega
    have hfit : g.out+j<2^b := by omega
    rw [show t.mem (word b (g.out+j)) = u.mem (word b (g.out+j)) from rfl]
    rw [hframe _ (by
      intro eq
      have he := congrArg Fin.val eq
      rw [word_exact hfit,word_exact (by omega)] at he
      omega) (by rw [word_exact hfit]; omega) (by rw [word_exact hfit]; omega)
      (by rw [word_exact hfit]; omega)]
    exact hChosen _ hj
  have hb : 12+(k+3) ≤ (12+17*d)*g.cap+27*d+44 := by
    have hh := Nat.mul_le_mul_left (12+17*d) (show pr.1.length≤g.cap by omega)
    unfold ElimSweep.ticks at hk
    omega
  refine ⟨t,_,ex,hb,wholeFrame,?_⟩
  rcases hout with ⟨hv,_,hc,hH⟩ | ⟨j,hv,_,_,hc,hLabel,hH⟩
  · have en : nxt=pr := by
      change modelStep V pr ix = _
      simp [modelStep,hv]
    rw [en]
    exact ⟨targs hc,SelectEmit.history_unchanged e hH (fun _ _ => rfl)
      swRoom.rowsFit swRoom.idsFit,oldLabels,hLen,by omega⟩
  · have en : nxt = (append pr.1 (V ix) j,pr.2++[ix]) := by
      change modelStep V pr ix = _
      simp [modelStep,hv]
    rw [en]
    dsimp only
    have hL : (append pr.1 (V ix) j).length = pr.1.length+1 := by simp [append]
    rw [hL,List.length_append,List.length_singleton]
    have hh : ElimSweep.History e t g.pivots g.indices (append pr.1 (V ix) j) :=
      SelectEmit.history_unchanged e hH (fun _ _ => rfl) (by rw [hL]; omega) (by rw [hL]; omega)
    refine ⟨targs hc,hh,?_,by omega,by omega⟩
    intro k hk
    by_cases hlt : k<pr.2.length
    · rw [List.getElem_append_left hlt]
      exact oldLabels k hlt
    · have heq : k=pr.2.length := by
        simp only [List.length_append,List.length_singleton] at hk
        omega
      subst k
      rw [List.getElem_append_right (by rfl)]
      have htLabel : t.mem (word b (g.out+pr.1.length))=word b pos := hLabel
      simpa [Nat.sub_self,ix,hLen] using htLabel


omit [Field F] [DecidableEq F] in
private theorem transfer_table (e : F ≃ Fin q) {s t : State b} {g : Geometry} {a : ℕ}
    (f : F → F → F) (h : Table e f s a) (H : Frame s t g)
    (hlo : g.out+g.cap ≤ a) (hhi : a+q*q ≤ 2^b) :
    Table e f t a := by
  intro x y
  rw [H _]
  · exact h x y
  · have hx := (e x).isLt
    have hy := (e y).isLt
    have hw := Nat.mul_le_mul_left q (show (e x).val+1≤q by omega)
    rw [Nat.mul_succ] at hw
    unfold address
    rw [word_exact (by omega)]
    exact Or.inr (by omega)

theorem exec (e : F ≃ Fin q) {s : State b} {g : Geometry} {m pos : ℕ}
    (V : Fin m → Vec F d) (todo : List (Fin m))
    (order : ∀ j (hj : j<todo.length), (todo[j]'hj).val=pos+j)
    (pr : List (Pivot F d) × List (Fin m))
    (h : Setup (q:=q) (d:=d) s g pos pr.1.length todo.length)
    (gR : Room b q d g m) (room : pr.1.length+todo.length≤g.cap)
    (hm : Table e (·*·) s g.times) (hs : Table e (·-·) s g.minus)
    (hi : WMI.PivotCache.Append.Inverses e s g.inv)
    (hread : Read e s g V)
    (hHist : ElimSweep.History e s g.pivots g.indices pr.1)
    (hChosen : Chosen s g pr.2) (hLen : pr.1.length=pr.2.length) :
    let nxt := model V todo pr
    ∃ t k, Exec (command e) s k t ∧ k ≤ ticks d g.cap todo.length ∧ Frame s t g ∧
      Setup (q:=q) (d:=d) t g (pos+todo.length) nxt.1.length 0 ∧
      ElimSweep.History e t g.pivots g.indices nxt.1 ∧ Chosen t g nxt.2 ∧
      nxt.1.length=nxt.2.length ∧ nxt.1.length≤g.cap := by
  induction todo generalizing s pos pr with
  | nil =>
    exact ⟨s,1,.stop h.left,by simp [ticks],fun _ _ => rfl,
      by simpa [model] using h,hHist,hChosen,hLen,by simpa [model] using room⟩
  | cons j todo ih =>
    have hpos : j.val=pos := by
      have hh := order 0 (by simp)
      change j.val=pos+0 at hh
      simpa using hh
    have hj : j=(⟨pos,hpos ▸ j.isLt⟩ : Fin m) := Fin.ext hpos
    let pr' := modelStep V pr j
    obtain ⟨u,hk,hE,htick,hf,hA,hH,hC,hLen',hroom⟩ :=
      step_exec e V (hpos ▸ j.isLt) pr h gR room hm hs hi hread hHist hChosen hLen
    rw [←hj] at hA hH hC hLen' hroom
    have horder (i : ℕ) (hi : i<todo.length) :
        (todo[i]'hi).val = pos+1+i := by
      have hb := order (i+1) (by simpa using hi)
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using hb
    have hread' : Read e u g V := by
      intro p
      apply ElimRAM.cells_frame e _ (hread p)
      intro j hj
      have hj' : j<d := by simpa using hj
      have hml := Nat.mul_le_mul_right d (Nat.succ_le_of_lt p.isLt)
      rw [Nat.succ_mul] at hml
      have ha := gR.a₀
      have hcap := gR.fit
      have h₁ := gR.a₁;have h₂ := gR.a₂;have h₃ := gR.a₃
      have h₄ := gR.a₄;have h₅ := gR.a₅;have h₆ := gR.a₆
      apply hf
      rw [word_exact (by omega)]
      exact Or.inl (by omega)
    have hmf := gR.a₅
    have hsf := gR.a₆
    have hif := gR.fit
    have hm' := transfer_table e (·*·) hm hf gR.a₄ (by omega)
    have hs' := transfer_table e (·-·) hs hf (by have := gR.a₄; omega) (by omega)
    have hi' : WMI.PivotCache.Append.Inverses e u g.inv := by
      intro x
      rw [hf]
      · exact hi x
      · have hA := gR.a₄
        have hx := (e x).isLt
        rw [word_exact (by omega)]
        exact Or.inr (by omega)
    obtain ⟨t,k,ht,hb,hft,hA',hH',hC',hL',hc⟩ :=
      ih horder pr' hA hroom hm' hs' hi' hread' hH hC hLen'
    have letEq : model V (j::todo) pr = model V todo pr' := rfl
    dsimp
    rw [letEq]
    refine ⟨t,_,.more (h.left ▸ wNonzero (by have := gR.capFit; omega) (by simp)) hE ht,
      ?_,fun z hz => (hft z hz).trans (hf z hz),?_,hH',hC',hL',hc⟩
    · unfold ticks at hb ⊢
      rw [Nat.mul_succ]
      omega
    · simpa [Nat.add_assoc,Nat.add_comm 1 todo.length] using hA'

theorem model_matches (V : Fin m → Vec F d) (todo : List (Fin m))
    (pr : List (Pivot F d) × List (Fin m)) :
    Eliminate.run V todo ⟨pr.1,pr.2.toFinset⟩ =
      ⟨(model V todo pr).1,(model V todo pr).2.toFinset⟩ := by
  induction todo generalizing pr with
  | nil => rfl
  | cons i todo ih =>
    change Eliminate.run V todo (Eliminate.step V ⟨pr.1,pr.2.toFinset⟩ i) =
      ⟨(model V todo (modelStep V pr i)).1,(model V todo (modelStep V pr i)).2.toFinset⟩
    rw [←ih]
    unfold Eliminate.step modelStep
    split <;> rename_i t
    · rw [t]
    · rw [t]
      simp [List.toFinset_append]


theorem model_nodup {m : ℕ} (V : Fin m → Vec F d) (todo : List (Fin m))
    (pr : List (Pivot F d) × List (Fin m)) (h : (pr.2++todo).Nodup) :
    (model V todo pr).2.Nodup := by
  induction todo generalizing pr with
  | nil => simpa [model] using h
  | cons i todo ih =>
    change (model V todo (modelStep V pr i)).2.Nodup
    apply ih
    unfold modelStep
    split
    · exact h.sublist ((List.sublist_cons_self i todo).append_left _)
    · simpa [List.append_assoc] using h

theorem run_exec (e : F ≃ Fin q) {s : State b} {g : Geometry} {m : ℕ}
    (V : Fin m → Vec F d) (h : Setup (q:=q) (d:=d) s g 0 0 m)
    (gR : Room b q d g m) (room : m≤g.cap)
    (hm : Table e (·*·) s g.times) (hs : Table e (·-·) s g.minus)
    (hi : WMI.PivotCache.Append.Inverses e s g.inv)
    (hread : Read e s g V) :
    ∃ (t : State b) (k : ℕ) (us : List (Fin m)), Exec (command e) s k t ∧
      k≤ticks d g.cap m ∧ Frame s t g ∧ Chosen t g us ∧ us.Nodup ∧
      us.toFinset=Eliminate.select V ∧ t.reg 202=word b us.length ∧
      LinearIndepOn F V (us.toFinset : Set (Fin m)) ∧
      Submodule.span F (V '' (us.toFinset : Set (Fin m)))=Submodule.span F (Set.range V) := by
  let pr : List (Pivot F d) × List (Fin m) := ([],[])
  let todo := List.finRange m
  have order (j : ℕ) (hj : j<todo.length) : (todo[j]'hj).val=0+j := by simp [todo]
  obtain ⟨t,k,hE,hk,hF,hA,_,hC,hL,_⟩ := exec e V todo order pr
    (by simpa [todo,pr] using h) gR (by simpa [todo,pr] using room)
    hm hs hi hread trivial (by simp [Chosen,pr]) rfl
  let out := (model V todo pr).2
  have hEq : out.toFinset=Eliminate.select V := by
    have he := congrArg Eliminate.State.labels (model_matches V todo pr)
    exact he.symm
  refine ⟨t,k,out,hE,?_,hF,hC,
    model_nodup V todo pr (by simp [todo,pr,List.nodup_finRange]),hEq,?_,?_,?_⟩
  · simpa [todo] using hk
  · rw [←hL]
    exact hA.active
  · rw [hEq]
    exact select_independent V
  · rw [hEq]
    exact select_spans V

theorem compiled (e : F ≃ Fin q) {s : State b} {g : Geometry} {m : ℕ}
    (V : Fin m → Vec F d) (h : Setup (q:=q) (d:=d) s g 0 0 m)
    (gR : Room b q d g m) (room : m≤g.cap)
    (hm : Table e (·*·) s g.times) (hs : Table e (·-·) s g.minus)
    (hi : WMI.PivotCache.Append.Inverses e s g.inv)
    (hread : Read e s g V) (pc : (command e).span<2^b) :
    ∃ (t : State b) (k : ℕ) (us : List (Fin m)), RAM.run (compile (command e)) k (word b 0) s = some t ∧
      k≤ticks d g.cap m+1 ∧ Frame s t g ∧ Chosen t g us ∧ us.Nodup ∧
      us.toFinset=Eliminate.select V ∧ t.reg 202=word b us.length ∧
      LinearIndepOn F V (us.toFinset : Set (Fin m)) ∧
      Submodule.span F (V '' (us.toFinset : Set (Fin m)))=Submodule.span F (Set.range V) := by
  obtain ⟨t,k,us,hE,hk,hh⟩ := run_exec e V h gR room hm hs hi hread
  exact ⟨t,k+1,us,hE.run_compile pc,by omega,hh⟩

end WMI.TensorPrune.SelectLoop
