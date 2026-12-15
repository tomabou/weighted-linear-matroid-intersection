import WMI.TensorGatherRow

/-! A two-dimensional native gather. All selected columns have already had
their packet/lane coordinates computed once from the counted left tape. -/
namespace WMI.TensorPrune.GatherBlock
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost.Merge WMI.Cost.ProfileDriver
variable {b : ℕ} {s : State b}

def prep : List Op := [.mov 200 206,.mov 201 207,.mov 202 208,.mov 203 210,.lit 219 1]
def next : List Op := [.alu .add 206 206 211,.alu .add 207 207 210,.alu .sub 209 209 219]
def step (q : ℕ) : Cmd := .seq (block prep) (.seq (GatherRow.loop q) (block next))
def loop (q : ℕ) : Cmd := .loop 209 (step q)

structure Args (s : State b) (src dst pairs rows cols pitch : ℕ) : Prop where
  src : s.reg 206=word b src
  dst : s.reg 207=word b dst
  pairs : s.reg 208=word b pairs
  rows : s.reg 209=word b rows
  cols : s.reg 210=word b cols
  pitch : s.reg 211=word b pitch

structure Room (b src dst pairs rows cols pitch : ℕ) : Prop where
  srcFit : src+rows*pitch≤2^b
  outFit : dst+rows*cols<2^b
  pairFit : pairs+2*cols<2^b
  input : Apart src (rows*pitch) dst (rows*cols)
  tape : Apart pairs (2*cols) dst (rows*cols)
  nfit : rows<2^b

theorem one {F : Type} {q src dst pairs rows packets L n : ℕ} (e : F ≃ Fin q)
    (X : Fin n → F) (js : List (Fin n))
    (A : Args s src dst pairs (rows+1) js.length (packets*q))
    (H : GatherRow.RowImage e s src packets L X)
    (P : IndexPairs.Pairs s pairs L (js.map Fin.val))
    (R : GatherRow.Room b src (packets*q) dst pairs js.length)
    (hL : 0<L) (hW : L≤b) (hN : n≤packets*L) (hr : rows+1<2^b) :
    ∃ t, Exec (step q) s ((15+7*q)*js.length+9) t ∧
      Args t (src+packets*q) (dst+js.length) pairs rows js.length (packets*q) ∧
      Tape t dst (js.map fun j => (e (X j)).val) ∧ Frame s t dst js.length := by
  let u := execute prep s
  have hU : GatherRow.Args u src dst pairs js.length := ⟨A.src,A.dst,A.pairs,A.cols,rfl⟩
  have hu : u.mem=s.mem := rfl
  have hUH : GatherRow.RowImage e u src packets L X :=
    H.frame (fun z _ => congrFun hu z) R.rowFit R.rowApart
  have hUP : IndexPairs.Pairs u pairs L (js.map Fin.val) := by
    have go {ys : List ℕ} {p : ℕ} (h : Tape s p ys) : Tape u p ys := by
      induction ys generalizing p with
      | nil => trivial
      | cons _ _ ih => exact ⟨by rw [hu]; exact h.1,ih h.2⟩
    exact go P
  obtain ⟨v,he,hv,hf⟩ := GatherRow.iterate e X js hU hUH hUP R hL hW hN
  have saved (z : Reg) (h : 205<z.val ∧ z.val<230) : v.reg z=u.reg z :=
    Rows.saved he z (GatherRow.keeps q (.inr (.inl h)))
  have h206 : v.reg 206=word b src := (saved _ (by decide)).trans A.src
  have h207 : v.reg 207=word b dst := (saved _ (by decide)).trans A.dst
  have h208 : v.reg 208=word b pairs := (saved _ (by decide)).trans A.pairs
  have h209 : v.reg 209=word b (rows+1) := (saved _ (by decide)).trans A.rows
  have h210 : v.reg 210=word b js.length := (saved _ (by decide)).trans A.cols
  have h211 : v.reg 211=word b (packets*q) := (saved _ (by decide)).trans A.pitch
  have h219 : v.reg 219=word b 1 := saved _ (by decide)
  let t := execute next v
  refine ⟨t,?_,⟨?_,?_,h208,?_,h210,h211⟩,?_,?_⟩
  · have h : Exec (step q) s (prep.length+(((15+7*q)*js.length+1)+next.length)) t :=
      .seq (block_exec _ _) (.seq he (block_exec _ _))
    rw [show prep.length=5 from rfl,show next.length=3 from rfl,
      show 5+(((15+7*q)*js.length+1)+3)=(15+7*q)*js.length+9 by omega] at h
    exact h
  · change Bin.eval .add (v.reg 206) (v.reg 211) = _
    rw [h206,h211,wAdd]
  · change Bin.eval .add (v.reg 207) (v.reg 210) = _
    rw [h207,h210,wAdd]
  · change Bin.eval .sub (v.reg 209) (v.reg 219) = _
    rw [h209,h219,wSub hr (by omega : 1≤rows+1)]
    rfl
  · have hm : t.mem=v.mem := rfl
    have go {ys : List ℕ} {p : ℕ} (h : Tape v p ys) : Tape t p ys := by
      induction ys generalizing p with
      | nil => trivial
      | cons _ _ ih => exact ⟨by rw [hm]; exact h.1,ih h.2⟩
    exact go hv
  · exact hf

def ImageRows {F : Type} {q n : ℕ} (e : F ≃ Fin q) (s : State b)
    (src packets L : ℕ) : List (Fin n → F) → Prop
  | [] => True
  | x::xs => GatherRow.RowImage e s src packets L x ∧
      ImageRows e s (src+packets*q) packets L xs

theorem ImageRows.frame {F : Type} {q n src packets L dst d : ℕ}
    {e : F ≃ Fin q} {u : State b} {xs : List (Fin n → F)}
    (H : ImageRows e s src packets L xs) (h : Frame s u dst d)
    (hf : src+xs.length*(packets*q)≤2^b)
    (ha : Apart src (xs.length*(packets*q)) dst d) :
    ImageRows e u src packets L xs := by
  induction xs generalizing src with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.length_cons,Nat.succ_mul] at hf ha
    unfold Apart at ha
    exact ⟨H.1.frame h (by omega) (by unfold Apart;omega),
      ih H.2 (by omega) (by unfold Apart;omega)⟩

private theorem coord_len {n L : ℕ} (xs : List (Fin n)) :
    ((xs.map Fin.val).flatMap (fun j => [j/L,j%L])).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.flatMap_cons,List.length_append,ih]
    change 2+2*xs.length=2*(xs.length+1)
    omega

private theorem tape_append {a : ℕ} {xs ys : List ℕ}
    (hx : Tape s a xs) (hy : Tape s (a+xs.length) ys) : Tape s a (xs++ys) := by
  induction xs generalizing a with
  | nil => simpa using hy
  | cons x xs ih =>
    change s.mem (word b a)=word b x ∧ Tape s (a+1) (xs++ys)
    exact ⟨hx.1,ih hx.2 (by simpa [Nat.add_assoc,Nat.add_comm 1] using hy)⟩

theorem iterate {F : Type} {q src dst pairs packets L n : ℕ} (e : F ≃ Fin q)
    (xs : List (Fin n → F)) (js : List (Fin n))
    (A : Args s src dst pairs xs.length js.length (packets*q))
    (H : ImageRows e s src packets L xs)
    (P : IndexPairs.Pairs s pairs L (js.map Fin.val))
    (R : Room b src dst pairs xs.length js.length (packets*q))
    (hL : 0<L) (hW : L≤b) (hN : n≤packets*L) :
    ∃ t, Exec (loop q) s ((((15+7*q)*js.length+11)*xs.length)+1) t ∧
      Tape t dst (xs.flatMap fun X => js.map fun j => (e (X j)).val) ∧
      Frame s t dst (xs.length*js.length) := by
  induction xs generalizing s src dst with
  | nil => exact ⟨s,.stop A.rows,trivial,fun _ _ => rfl⟩
  | cons x xs ih =>
    have rfit := R.srcFit
    have dfit := R.outFit
    have pfit := R.pairFit
    have sfit := R.nfit
    have ha := R.input
    have hp := R.tape
    simp only [List.length_cons,Nat.succ_mul] at rfit dfit sfit ha hp
    unfold Apart at ha hp
    have r₁ : GatherRow.Room b src (packets*q) dst pairs js.length :=
      ⟨by omega,by omega,pfit,by unfold Apart;omega,by unfold Apart;omega⟩
    obtain ⟨u,he,hA,hv,hf⟩ := one e x js A H.1 P r₁ hL hW hN sfit
    have hU := H.2.frame hf (by omega : src+packets*q+xs.length*(packets*q)≤2^b)
      (by unfold Apart;omega)
    have pU : IndexPairs.Pairs u pairs L (js.map Fin.val) := by
      apply P.frame hf <;> rw [coord_len]
      · exact pfit
      · unfold Apart;omega
    have rU : Room b (src+packets*q) (dst+js.length) pairs xs.length js.length (packets*q) :=
      ⟨by omega,by omega,pfit,by unfold Apart;omega,by unfold Apart;omega,by omega⟩
    obtain ⟨t,ht,hT,hft⟩ := ih hA hU pU rU
    have go : s.reg 209 ≠ word b 0 := by
      rw [A.rows]
      exact wNonzero sfit (by simp)
    refine ⟨t,?_,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      have E := Exec.more go he ht
      change Exec (loop q) s (1+((15+7*q)*js.length+9)+1+
        (((15+7*q)*js.length+11)*xs.length+1)) t at E
      convert E using 1
      omega
    · simp only [List.flatMap_cons]
      have hhead := hv.frame hft (by rw [List.length_map]; omega)
        (by unfold Apart; rw [List.length_map]; omega)
      exact tape_append hhead (by simpa using hT)
    · intro a H'
      simp only [List.length_cons,Nat.succ_mul] at H'
      exact (hft _ (by omega)).trans (hf _ (by omega))

theorem ofFn {F : Type} {q rows n src packets L : ℕ} (e : F ≃ Fin q)
    (X : Fin rows → Fin n → F)
    (H : ∀ i : Fin rows, GatherRow.RowImage e s (src+i.val*(packets*q)) packets L (X i)) :
    ImageRows e s src packets L (List.ofFn X) := by
  induction rows generalizing src with
  | zero => simp [ImageRows]
  | succ m ih =>
    rw [List.ofFn_succ]
    refine ⟨by simpa using H 0,ih (fun i => X i.succ) (src:=src+packets*q) ?_⟩
    intro i
    have h := H i.succ
    change GatherRow.RowImage e s (src+(i.val+1)*(packets*q)) packets L (X i.succ) at h
    rwa [Nat.add_mul,Nat.one_mul,←Nat.add_assoc,Nat.add_right_comm] at h

theorem from_matrix {F : Type} [Field F] {q rows src : ℕ} {g : Layout}
    (e : F ≃ Fin q) {M : Matrix (Fin rows) (Fin g.columns) F}
    (H : PackedMat e s g src M) (hL : 0<g.lanes) :
    ImageRows e s src g.packets g.lanes (List.ofFn M) :=
  ofFn e M (fun i => GatherRow.resident_row e H i hL)

def code (q : ℕ) : Cmd :=
  .seq (.op (.load 210 215)) (.seq IndexPairs.code (loop q))

theorem from_counted {F : Type} {q src dst pairs packets L n tape : ℕ} (e : F ≃ Fin q)
    (xs : List (Fin n → F)) (js : List (Fin n))
    (hS : s.reg 215=word b tape) (hP : s.reg 216=word b pairs)
    (hLr : s.reg 242=word b L) (hB : s.reg 206=word b src)
    (hT : s.reg 207=word b dst) (hD : s.reg 208=word b pairs)
    (hR : s.reg 209=word b xs.length) (hW : s.reg 211=word b (packets*q))
    (C : Counted s tape (js.map Fin.val)) (H : ImageRows e s src packets L xs)
    (R : Room b src dst pairs xs.length js.length (packets*q))
    (I : IndexPairs.Room b (tape+1) pairs (js.map Fin.val).length)
    (hPS : Apart src (xs.length*(packets*q)) pairs (2*js.length))
    (hL : 0<L) (hWL : L≤b) (hN : n≤packets*L) (hNF : n≤2^b) :
    ∃ t k, Exec (code q) s k t ∧
      k≤((15+7*q)*js.length+11)*xs.length+(17*b+16)*js.length+6 ∧
      Tape t dst (xs.flatMap fun X => js.map fun j => (e (X j)).val) ∧
      ∀ a : Word b, (a.val<dst ∨ dst+xs.length*js.length≤a.val) →
        (a.val<pairs ∨ pairs+2*js.length≤a.val) → t.mem a=s.mem a := by
  let u := (Op.load 210 215).exec s
  have h210 : u.reg 210=word b js.length := by
    change s.mem (s.reg 215)=_
    rw [hS,C.1,List.length_map]
  have hu : u.mem=s.mem := rfl
  have hc : Counted u tape (js.map Fin.val) := by
    have go {ys : List ℕ} {p : ℕ} (h : Tape s p ys) : Tape u p ys := by
      induction ys generalizing p with
      | nil => trivial
      | cons _ _ ih => exact ⟨by rw [hu]; exact h.1,ih h.2⟩
    exact ⟨C.1,go C.2⟩
  obtain ⟨v,k,he,hk,hp,hf⟩ := IndexPairs.from_counted (s:=u) hS hP hLr hc I
    (fun x hx => by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact j.isLt.trans_le hNF) hL (hWL.trans_lt Nat.lt_two_pow_self)
  have keep (z : Reg) (hz : z.val<215) : v.reg z=u.reg z :=
    Rows.saved he z (IndexPairs.keeps (.inl hz))
  have hA : Args v src dst pairs xs.length js.length (packets*q) :=
    ⟨(keep _ (by decide)).trans hB,(keep _ (by decide)).trans hT,(keep _ (by decide)).trans hD,
      (keep _ (by decide)).trans hR,(keep _ (by decide)).trans h210,(keep _ (by decide)).trans hW⟩
  have hUV : Frame s v pairs (2*js.length) := by
    intro a ha
    have hFrame := hf a
    rw [List.length_map] at hFrame
    exact (hFrame ha).trans (congrFun hu a)
  have hV := H.frame hUV R.srcFit hPS
  obtain ⟨t,ht,hres,hft⟩ := iterate e xs js hA hV hp R hL hWL hN
  rw [List.length_map] at hk
  exact ⟨t,_,.seq .op (.seq he ht),by omega,hres,fun a h1 h2 => (hft a h1).trans (hUV a h2)⟩

end WMI.TensorPrune.GatherBlock
