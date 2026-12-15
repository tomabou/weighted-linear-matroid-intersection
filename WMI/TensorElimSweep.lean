import WMI.TensorElimRAM

/-! A counted stream of actual scalar projections for the small row minor.
Each record consists of one pivot-column index and one full normalized row.
-/
namespace WMI.TensorPrune.ElimSweep

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
open WMI.TensorPrune.Eliminate

variable {F : Type} [Field F] {b q d : ℕ}

def setup : List Op :=
  [.mov 170 181,.mov 171 182,.mov 172 185,.load 187 183,
    .alu .add 187 181 187,.load 173 187]
def bump : List Op :=
  [.alu .add 182 182 185,.alu .add 183 183 186,.alu .sub 184 184 186]
def command : Cmd := .loop 184 (.seq (block setup) (.seq ElimRAM.code (block bump)))
def ticks (n k : ℕ) := 1+(12+17*n)*k

structure Args (s : State b) (x p i k times minus : ℕ) : Prop where
  xPtr : s.reg 181 = word b x
  rowPtr : s.reg 182 = word b p
  idxPtr : s.reg 183 = word b i
  remaining : s.reg 184 = word b k
  width : s.reg 185 = word b d
  one : s.reg 186 = word b 1
  mulPtr : s.reg 174 = word b times
  subPtr : s.reg 175 = word b minus
  fieldSize : s.reg 176 = word b q

structure Room (b q d x p i k times minus : ℕ) : Prop where
  pair : 0 < k → ElimRAM.Room b q x p d times minus
  rowsFit : p+k*d≤2^b
  idsFit : i+k≤2^b
  stepsFit : k<2^b
  rowSep : x+d≤p ∨ p+k*d≤x
  idxSep : x+d ≤ i ∨ i+k≤x

def History (e : F ≃ Fin q) (s : State b) : ℕ → ℕ → List (Pivot F d) → Prop
  | _,_,[] => True
  | p,i,a::xs => s.mem (word b i)=word b a.1.val ∧
    Cells e s p (List.ofFn a.2) ∧ History e s (p+d) (i+1) xs

omit [Field F] in
private theorem cells_get (e : F ≃ Fin q) {s : State b} {p : ℕ}
    {xs : List F} (k : ℕ) (hk : k < xs.length) (h : Cells e s p xs) :
    s.mem (word b (p+k)) = enc e b (xs[k]'hk) := by
  induction xs generalizing p k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simpa using h.1
    | succ k =>
      simpa [Nat.add_assoc,Nat.add_comm 1 k] using ih k (by simpa using hk) h.2

omit [Field F] in
theorem cells_index (e : F ≃ Fin q) {s : State b} {p : ℕ}
    (f : Vec F d) (h : Cells e s p (List.ofFn f)) (i : Fin d) :
    s.mem (word b (p+i.val)) = enc e b (f i) := by
  simpa using cells_get e i.val (by simp) h

theorem line_zip (x v : Vec F d) (α : F) :
    List.zipWith (fun X V => X-α*V) (List.ofFn x) (List.ofFn v) =
      List.ofFn (fun i => x i-α*v i) := by
  apply List.ext_get
  · simp
  · intro i hi hx
    simp

theorem row_saved (z : Reg) (h : z.val<170 ∨ 172<z.val∧z.val<177 ∨ 180<z.val) :
    Rows.saves z ElimRAM.code = true := by
  have ne (j : Reg) (hj : j ∈ ([170,171,172,177,178,179,180] : List Reg)) : z ≠ j := by
    intro eq
    rw [eq] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  simp [ElimRAM.code,ElimRAM.body,block,Rows.saves,Rows.silent,
    ne 170 (by simp),ne 171 (by simp),ne 172 (by simp),ne 177 (by simp),
    ne 178 (by simp),ne 179 (by simp),ne 180 (by simp)]

omit [Field F] in
theorem keep_history (e : F ≃ Fin q) {s t : State b}
    {x p i : ℕ} {xs : List (Pivot F d)}
    (h : History e s p i xs)
    (hrow : p+xs.length*d≤2^b) (hid : i+xs.length≤2^b)
    (hsepP : x+d≤p ∨ p+xs.length*d≤x) (hsepI : x+d ≤ i ∨ i+xs.length≤x)
    (hf : Row.Frame s t x d) : History e t p i xs := by
  induction xs generalizing p i with
  | nil => trivial
  | cons a xs ih =>
    simp only [List.length_cons,Nat.succ_mul] at hrow hid hsepP hsepI
    refine ⟨?_,?_,ih h.2.2 (by omega) (by omega) (by omega) (by omega)⟩
    · rw [hf _ (by rw [word_exact (by omega)]; omega)]
      exact h.1
    · apply ElimRAM.cells_frame e _ h.2.1
      intro j hj
      have hj' : j<d := by simpa using hj
      apply hf
      rw [word_exact (by omega)]
      omega

theorem exec (e : F ≃ Fin q) {s : State b} {x p i times minus : ℕ}
    (xs : List (Pivot F d)) (X : Vec F d)
    (h : Args (q := q) (d := d) s x p i xs.length times minus)
    (hr : Room b q d x p i xs.length times minus)
    (hm : Table e (·*·) s times) (hs : Table e (·-·) s minus)
    (hx : Cells e s x (List.ofFn X)) (hp : History e s p i xs) :
    ∃ t, Exec command s (ticks d xs.length) t ∧ Row.Frame s t x d ∧
      Args (q := q) (d := d) t x (p+xs.length*d) (i+xs.length) 0 times minus ∧
      Cells e t x (List.ofFn (reduce xs X)) := by
  induction xs generalizing s p i X with
  | nil =>
    exact ⟨s,by simpa [command,ticks] using (.stop h.remaining : Exec (.loop 184 _) s 1 s),
      fun _ _ => rfl,by simpa using h,hx⟩
  | cons pivot xs ih =>
    let a := execute setup s
    have hα : a.reg 173 = enc e b (X pivot.1) := by
      change s.mem (Bin.eval .add (s.reg 181) (s.mem (s.reg 183))) = _
      rw [h.xPtr,h.idxPtr,hp.1,wAdd]
      exact cells_index e X hx _
    have aReady : ElimRAM.Args e a x p q d times minus (X pivot.1) :=
      ⟨h.xPtr,h.rowPtr,h.width,hα,h.mulPtr,h.subPtr,h.fieldSize⟩
    obtain ⟨u,hu,huf,hfin,hvalues⟩ := ElimRAM.line e _ aReady (hr.pair (by simp))
      (show Table e (·*·) a times from hm) (show Table e (·-·) a minus from hs)
      (List.ofFn X) (List.ofFn pivot.2) (by simp) (by simp) (Cells.congr (s := s) (t := a) rfl hx) (Cells.congr (s := s) (t := a) rfl hp.2.1)
    let v := execute bump u
    have keep (z : Reg) (hz : 181≤z.val) (hz' : z≠187) : u.reg z = s.reg z := by
      rw [Rows.saved hu z (row_saved _ (by omega))]
      have ne (w : Reg) (hw : w.val < 181) : z ≠ w := fun eq => by rw [eq] at hz;omega
      simp [a,setup,Op.exec,State.put,hz',ne 170 (by decide),ne 171 (by decide),ne 172 (by decide),ne 173 (by decide)]
    have hV : Args (q := q) (d := d) v x (p+d) (i+1) xs.length times minus := by
      refine ⟨keep 181 (by decide) (by decide) ▸ h.xPtr,?_,?_,?_,
        (keep 185 (by decide) (by decide)).trans h.width,
        (keep 186 (by decide) (by decide)).trans h.one,hfin.mulPtr,hfin.subPtr,hfin.size⟩
      · change Bin.eval .add (u.reg 182) (u.reg 185) = _
        rw [keep _ (by decide) (by decide),keep _ (by decide) (by decide),h.rowPtr,h.width,wAdd]
      · change Bin.eval .add (u.reg 183) (u.reg 186) = _
        rw [keep _ (by decide) (by decide),keep _ (by decide) (by decide),h.idxPtr,h.one,wAdd]
      · change Bin.eval .sub (u.reg 184) (u.reg 186) = _
        rw [keep _ (by decide) (by decide),keep _ (by decide) (by decide),h.remaining,h.one,
          wSub hr.stepsFit (by simp)]
        rfl
    have hy := hr.rowsFit
    have hz := hr.idsFit
    have hsep := hr.rowSep
    have hsepI := hr.idxSep
    have hS := hr.pair (by simp)
    simp only [List.length_cons,Nat.succ_mul] at hy hz hsep hsepI
    have hvR : Room b q d x (p+d) (i+1) xs.length times minus := by
      refine ⟨?_,by omega,by omega,Nat.lt_of_succ_lt hr.stepsFit,by omega,by omega⟩
      intro hpos
      have h₁ := Nat.mul_le_mul_right d (show 1 ≤ xs.length by omega)
      simp only [Nat.one_mul] at h₁
      exact ⟨hS.xFit,by omega,hS.mFit,hS.sFit,hS.countFit,hS.qFit,hS.oneFit,by omega,hS.apartM,hS.apartS⟩
    have hvF : Row.Frame s v x d := huf
    have hvP : History e v (p+d) (i+1) xs :=
      keep_history e hp.2.2 (by omega) (by omega) (by omega) (by omega) hvF
    have hVm := ElimRAM.preserves_table e (·*·) hS.mFit hS.apartM hvF hm
    have hVs := ElimRAM.preserves_table e (·-·) hS.sFit hS.apartS hvF hs
    have hVX : Cells e v x (List.ofFn (erase pivot X)) := by
      rw [line_zip] at hvalues
      exact Cells.congr (s := u) (t := v) rfl hvalues
    obtain ⟨t,ht,hf,hfinal,correct⟩ := ih (erase pivot X) hV hvR hVm hVs hVX hvP
    have hex : Exec command s (ticks d (xs.length+1)) t := by
      rw [show ticks d (xs.length+1) =
        1+(setup.length+((1+17*d)+bump.length))+1+ticks d xs.length by
          simp [ticks,setup,bump,Nat.mul_succ]; omega]
      exact .more (h.remaining ▸ wNonzero hr.stepsFit (by simp))
        (.seq (block_exec _ _) (.seq hu (block_exec _ _))) ht
    refine ⟨t,hex,fun z hz => (hf z hz).trans (hvF z hz),?_,correct⟩
    simpa [Nat.add_assoc,Nat.add_comm 1,Nat.add_comm d,Nat.succ_mul] using hfinal


theorem compiled (e : F ≃ Fin q) {s : State b} {x p i times minus : ℕ}
    (xs : List (Pivot F d)) (X : Vec F d)
    (h : Args (q := q) (d := d) s x p i xs.length times minus)
    (hr : Room b q d x p i xs.length times minus)
    (hm : Table e (·*·) s times) (hs : Table e (·-·) s minus)
    (hx : Cells e s x (List.ofFn X)) (hp : History e s p i xs) (hpc : command.span < 2^b) :
    ∃ t, RAM.run (compile command) (2+(12+17*d)*xs.length) (word b 0) s = some t ∧
      Row.Frame s t x d ∧ Cells e t x (List.ofFn (reduce xs X)) := by
  obtain ⟨t,he,hf,_,hv⟩ := exec e xs X h hr hm hs hx hp
  refine ⟨t,?_,hf,hv⟩
  rw [show 2+(12+17*d)*xs.length = ticks d xs.length+1 by unfold ticks; omega]
  exact he.run_compile hpc

end WMI.TensorPrune.ElimSweep
