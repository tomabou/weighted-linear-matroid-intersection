import WMI.PivotPatchWrite

/-!
# Every stack quadruple gives the next membership change

No map from tags back to semantic vertices is computed. The unseen
two fields of each quadruple are skipped by a fixed pointer increment.
-/
namespace WMI.PivotCache.Promote
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Search WMI.GX.Net WMI.GX.Net.Priority

variable {E : Type} [DecidableEq E] {b a n r m pos k : ℕ} {s t w : State b}
  {p : Priority E r} {ds : List (V E r)} {path : Seen}

def Change (s t : State b) (a n : ℕ) (p : Priority E r) (ds : List (V E r)) :=
  ∀ (d : Bool) (x : E ⊕ Fin r),
    ((d,x) ∈ ds → atKey t a (p.tag x) d = turn a n (p.tag x) d s) ∧
    ((d,x) ∉ ds → atKey t a (p.tag x) d = atKey s a (p.tag x) d)

omit [DecidableEq E] in
theorem cons {d : Bool} {x : E ⊕ Fin r} (fit : a+8*m ≤ 2^b) (valid : ∀ x, p.tag x < m)
    (go : w.mem=(writes a n (p.tag x) d s).mem)
    (ih : Change w t a n p ds) (no : x ∉ ds.map Prod.snd) :
    Change s t a n p ((d,x)::ds) := by
  intro side y
  classical
  by_cases h : y=x
  · subst y
    have miss : (side,x) ∉ ds := fun h => no (List.mem_map.mpr ⟨_,h,rfl⟩)
    rw [(ih _ _).2 miss]
    by_cases hi : side=d
    · subst side;exact ⟨fun _ => writes_here go (valid x) fit,fun h => False.elim (h List.mem_cons_self)⟩
    · exact ⟨fun h => False.elim ((by simp [hi,miss] : (side,x)∉(d,x)::ds) h),
        fun _ => writes_other go (valid x) (valid x) fit (.inr (Ne.symm hi))⟩
  · have eq (i : Bool) : atKey w a (p.tag y) i = atKey s a (p.tag y) i :=
      writes_other go (valid x) (valid y) fit (.inl (fun e => h (p.inj e.symm)))
    simp only [List.mem_cons,Prod.mk.injEq,h,and_false,false_or]
    constructor
    · intro hit
      rw [(ih _ _).1 hit]
      simp only [turn,eq]
    · exact fun hx => ((ih _ _).2 hx).trans (eq side)

omit [DecidableEq E] in
theorem line (h : Parser.Line s pos path) (fit : pos+path.length < 2^b)
    (fr : ∀ x : Word b, pos ≤ x.val → t.mem x=s.mem x) : Parser.Line t pos path := by
  induction path generalizing pos with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at fit
    exact ⟨(fr _ (by rw [word_exact (by omega)])).trans h.1,ih h.2 (by omega)
      (fun y hy => fr y (by omega))⟩

def step := Cmd.seq (block (ops false)) (.seq (.op (.alu .add 163 163 210))
  (.seq (block (ops true)) (block [.alu .add 163 163 213,.alu .sub 165 165 212])))

def init : List Op := [.lit 210 1,.lit 211 8,.lit 212 4,.lit 213 3]
def code := Cmd.seq (block init) (.loop 165 step)

def Carries (s t : State b) :=
    t.reg 141=s.reg 141 ∧ t.reg 170=s.reg 170 ∧ t.reg 226=s.reg 226 ∧
    t.reg 230=s.reg 230 ∧ t.reg 140=s.reg 140

set_option maxHeartbeats 1600000 in
omit [DecidableEq E] in
theorem loop (ch : Patch.Chunks p path ds) (nd : (ds.map Prod.snd).Nodup)
    (valid : ∀ x, p.tag x < m) (hn : n < 2^b) (bound : a+8*m ≤ pos) (room : pos+path.length < 2^b)
    (C : Constants s a n) (start : s.reg 163=word b pos) (len : s.reg 165=word b path.length)
    (data : Parser.Line s pos path) :
    ∃ t k, Exec (.loop 165 step) s k t ∧ k ≤ 8*path.length+1 ∧
      Change s t a n p ds ∧ Parser.Frame s t a (8*m) ∧ Carries s t := by
  induction ch generalizing s pos with
  | nil =>
    exact ⟨_,_,.stop len,le_rfl,by simp [Change],fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl⟩
  | @step us xs x y u v rest ih =>
    simp only [List.length_cons] at len room ⊢
    have fit : a+8*m≤2^b := by omega
    have htag (w : E ⊕ Fin r) : p.tag w<2^b := by have := valid w;omega
    have nz : s.reg 165≠word b 0 := by rw [len];exact wNonzero (by omega) (by omega)
    let l := execute (ops false) s
    obtain ⟨left,CL,pL,hL,jL,fL,cL⟩ := exec C start data.1 (htag x) hn false
    have frL : Parser.Frame s l a (8*m) := writes_frame left (valid x) fit
    let w := l.put 163 (Bin.eval .add (l.reg 163) (l.reg 210))
    have CW : Constants w a n := ⟨CL.key,CL.labels,CL.one,CL.eight,CL.four,CL.three⟩
    have pw : w.reg 163=word b (pos+1) := by
      change Bin.eval .add ((execute (ops false) s).reg 163) ((execute (ops false) s).reg 210)=_
      rw [pL,start,CL.one,wAdd]
    have value : w.mem (word b (pos+1)) = word b (p.tag (.inl y)) := by
      exact (frL _ (.inr (by rw [word_exact (by omega)];omega))).trans data.2.1
    let r' := execute (ops true) w
    obtain ⟨right,CR,pR,hR,jR,fR,cR⟩ := exec CW pw value (htag (.inl y)) hn true
    have frR : Parser.Frame w r' a (8*m) := writes_frame right (valid _) fit
    let z := execute [.alu .add 163 163 213,.alu .sub 165 165 212] r'
    have fr : Parser.Frame s z a (8*m) := fun x hx => (frR x hx).trans (frL x hx)
    have cz : Constants z a n := ⟨CR.key,CR.labels,CR.one,CR.eight,CR.four,CR.three⟩
    have ptr : z.reg 163=word b (pos+4) := by
      change Bin.eval .add ((execute (ops true) w).reg 163) ((execute (ops true) w).reg 213)=_
      rw [pR,pw,CR.three,wAdd]
    have depth : z.reg 165=word b us.length := by
      change Bin.eval .sub ((execute (ops true) w).reg 165) ((execute (ops true) w).reg 212)=_
      have eq : w.reg 165=s.reg 165 := hL
      rw [hR,eq,len,CR.four,wSub (by omega) (by omega)]
      congr 1
    have data' : Parser.Line z (pos+4) us := line data.2.2.2.2 (by omega)
      (fun j hj => fr j (.inr (by omega)))
    obtain ⟨hx,hy⟩ := List.nodup_cons.mp nd
    obtain ⟨hy',hy''⟩ := List.nodup_cons.mp hy
    obtain ⟨t,k,body,cost,patch,free,keep⟩ := ih hy'' (pos:=pos+4) (by omega)
      (by omega) cz ptr depth data'
    have go : Exec step s 29 z :=
      .seq (block_exec _ _) (.seq .op (.seq (block_exec _ _) (block_exec _ _)))
    have updates : Change w t a n p ((true,Sum.inl y)::xs) :=
      cons fit valid (show z.mem=_ from right) patch hy'
    exact ⟨_,_,.more nz go body,by omega,
      cons fit valid (show w.mem=_ from left) updates hx,
      fun u hu => (free u hu).trans (fr u hu),
      keep.1.trans (jR.trans jL), keep.2.1.trans (fR.trans fL),
      keep.2.2.1.trans (cR.trans cL),keep.2.2.2.1.trans (cz.key.trans C.key.symm),
      keep.2.2.2.2.trans (cz.labels.trans C.labels.symm)⟩

omit [DecidableEq E] in
theorem run (ch : Patch.Chunks p path ds) (nd : (ds.map Prod.snd).Nodup)
    (valid : ∀ x, p.tag x < m) (hn : n < 2^b) (bound : a+8*m ≤ pos) (room : pos+path.length < 2^b)
    (key : s.reg 230=word b a) (labels : s.reg 140=word b n)
    (start : s.reg 163=word b pos) (len : s.reg 165=word b path.length)
    (data : Parser.Line s pos path) :
    ∃ t k, Exec code s k t ∧ k ≤ 8*path.length+5 ∧
      Change s t a n p ds ∧ Parser.Frame s t a (8*m) ∧ Carries s t := by
  let z := execute init s
  obtain ⟨t,k,e,hk,update,fr,pr⟩ := loop ch nd valid hn bound room
    (show Constants z a n from ⟨key,labels,rfl,rfl,rfl,rfl⟩)
    start len (line data room (fun _ _ => rfl))
  exact ⟨t,_,.seq (block_exec _ _) e,by change 4+k≤_;omega,fun i x => update i x,
    fun y hy => fr y hy,pr⟩

end WMI.PivotCache.Promote
