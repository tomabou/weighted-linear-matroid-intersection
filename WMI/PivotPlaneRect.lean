import WMI.PivotPlaneCell
import WMI.PivotFlush

/-!
# Strided in-place addition on a resident plane-packed rectangle

The product's runtime padded row stride may differ from the dictionary
row stride. A panel may start at any column packet. The frame excludes
only the touched packets and one q-word scratch block, not an entire
padded bounding box. The cost is constant per packed cell, independent
of the number of field lanes represented by that word.
-/
namespace WMI.PivotCache.PlaneRect
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.PlaneCell

variable {F : Type} [Field F] {b q dst src scratch cols rows ds ss : ℕ}
variable {s t : State b} (enc : F ≃ Fin q)

def bump (q : ℕ) : List Op :=
  [.lit 151 q,.alu .add 148 148 151,.alu .add 149 149 151,.alu .sub 150 150 147]

def line : Cmd := .loop 150 (.seq (PlaneCell.code enc) (block (bump q)))

def lineCost (q n : ℕ) := 1+(14+q*11+q*q*12)*n

structure Cursor (s : State b) (dst src scratch cols : ℕ) : Prop where
  place : PlaneCell.Ready s dst src scratch
  left : s.reg 150 = word b cols
  one : s.reg 147 = word b 1

structure LineRoom (b q dst src scratch cols : ℕ) : Prop where
  dfit : dst+cols*q ≤ 2^b
  sfit : src+cols*q ≤ 2^b
  tfit : scratch+q ≤ 2^b
  clockfit : cols < 2^b
  qfit : q < 2^b
  dt : dst+cols*q ≤ scratch ∨ scratch+q ≤ dst
  st : src+cols*q ≤ scratch ∨ scratch+q ≤ src
  ds : dst+cols*q ≤ src ∨ src+cols*q ≤ dst

omit [Field F] in
private theorem slot_at (a : ℕ) (x : F) :
    slot (Image.codec enc) (word b a) x = word b (a+(enc x).val) := wAdd _ _

omit [Field F] in
private theorem keep (p : ℕ) (fit : p+q ≤ 2^b) {i : Fin b} {x : F}
    (hf : ∀ a : Word b, p≤a.val → a.val<p+q → t.mem a=s.mem a)
    (he : Enc (Image.codec enc) s (word b p) i x) :
    Enc (Image.codec enc) t (word b p) i x := by
  intro z
  unfold hit
  have hz := (enc z).isLt
  rw [hf _ (by rw [slot_at,word_exact (by omega)]; omega)
    (by rw [slot_at,word_exact (by omega)]; omega)]
  exact he z

private theorem outside {p l x q : ℕ} {a : Word b}
    (h : p+q ≤ x ∨ x+l ≤ p) (hlo : p ≤ a.val) (hhi : a.val < p+q) :
    a.val < x ∨ x+l ≤ a.val := by omega

private theorem line_exec (H : Cursor s dst src scratch cols) (G : LineRoom b q dst src scratch cols) :
    ∃ t, Exec (line enc) s (lineCost q cols) t ∧ PlaneCell.Frame s t dst scratch (cols*q) q ∧
      Cursor t (dst+cols*q) (src+cols*q) scratch 0 ∧
      ∀ j<cols, ∀ (lane : Fin b) (x y : F),
        Enc (Image.codec enc) s (word b (dst+j*q)) lane x →
        Enc (Image.codec enc) s (word b (src+j*q)) lane y →
        Enc (Image.codec enc) t (word b (dst+j*q)) lane (x+y) := by
  induction cols generalizing s dst src with
  | zero =>
    exact ⟨s,by simpa [lineCost,line] using (.stop H.left : Exec (.loop 150 _) s 1 s),
      (fun _ _ _ => rfl),by simpa using H,fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ n ih =>
    have hd := G.dfit; have hs := G.sfit; have ht := G.tfit
    have hdt := G.dt; have hst := G.st; have hds := G.ds; have hcount := G.clockfit
    simp only [Nat.succ_mul] at hd hs hdt hst hds
    obtain ⟨a,ha,hfa,hA⟩ := applyCell enc H.place G.qfit (by omega) (by omega) ht
      (by unfold Apart; omega) (by unfold Apart; omega)
    let u := execute (bump q) a
    have hp (z : Reg) (hz : 6≤z.val) (hza : z.val<155 ∨ 159<z.val) : a.reg z = s.reg z :=
      Rows.saved ha z (saves enc z hz hza)
    have hU : Cursor u (dst+q) (src+q) scratch n := ⟨⟨by
      change Bin.eval .add (a.reg 148) (word b q) = _
      rw [hp 148 (by decide) (by decide),H.place.left,wAdd],by
      change Bin.eval .add (a.reg 149) (word b q) = _
      rw [hp 149 (by decide) (by decide),H.place.right,wAdd],
      (hp 146 (by decide) (by decide)).trans H.place.temp⟩,by
      change Bin.eval .sub (a.reg 150) (a.reg 147) = _
      rw [hp 150 (by decide) (by decide),hp 147 (by decide) (by decide),H.left,H.one,wSub hcount (by omega)]
      rfl,(hp 147 (by decide) (by decide)).trans H.one⟩
    have hG : LineRoom b q (dst+q) (src+q) scratch n :=
      ⟨by omega,by omega,ht,by omega,G.qfit,by omega,by omega,by omega⟩
    obtain ⟨t,he,hf,hT,hOut⟩ := ih hU hG
    have hex : Exec (line enc) s (lineCost q (n+1)) t := by
      rw [show lineCost q (n+1) =
        1+(charge (Image.codec enc)+(bump q).length)+1+lineCost q n by
          simp only [lineCost,charge,Tape.cost,Image.codec_len,bump,List.length_cons,List.length_nil]
          ring]
      exact .more (H.left ▸ wNonzero hcount (by omega)) (.seq ha (block_exec _ _)) he
    refine ⟨t,hex,?_,?_,?_⟩
    · intro p h₀ h₁
      have hk : p.val < dst ∨ dst+(n*q+q) ≤ p.val := by simpa only [Nat.succ_mul] using h₀
      exact (hf p (by omega) h₁).trans (hfa p (by omega) h₁)
    · simp only [Nat.succ_mul]
      convert hT using 1 <;> omega
    · intro j hj lane x y hx hy
      by_cases heq : j=0
      · subst j
        simp only [Nat.zero_mul,Nat.add_zero] at hx hy ⊢
        exact keep enc dst (by omega) (fun p h₀ h₁ => hf p (Or.inl (by omega))
          (outside (by omega : dst+q ≤ scratch ∨ scratch+q ≤ dst) h₀ h₁))
          (hA lane x y hx hy)
      · have hj' : j-1<n := by omega
        have hq' : j*q=q+(j-1)*q := calc
          _ = ((j-1)+1)*q := congrArg (·*q) (by omega)
          _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
        have hjm := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
        have hqj := Nat.mul_le_mul_right q (show 1≤j by omega)
        rw [Nat.succ_mul,Nat.succ_mul] at hjm
        rw [Nat.one_mul] at hqj
        have hx' := keep enc (dst+j*q) (by omega)
          (fun p h₀ h₁ => hfa p (Or.inr (by omega)) (outside (by omega) h₀ h₁)) hx
        have hy' := keep enc (src+j*q) (by omega)
          (fun p h₀ h₁ => hfa p (outside (by omega) h₀ h₁) (outside (by omega) h₀ h₁)) hy
        rw [hq',← Nat.add_assoc] at hx'
        rw [hq',← Nat.add_assoc] at hy'
        rw [hq',← Nat.add_assoc]
        exact hOut (j-1) hj' lane x y hx' hy'

def rowSetup : List Op := [.mov 148 140,.mov 149 141,.mov 150 145]
def rowStep : List Op := [.alu .add 140 140 142,.alu .add 141 141 143,.alu .sub 144 144 147]
def row : Cmd := .seq (block rowSetup) (.seq (line enc) (block rowStep))
def rect : Cmd := .loop 144 (row enc)

def rectCost (q rows cols : ℕ) : ℕ := 1+(8+lineCost q cols)*rows

/-- Rows need not be adjacent. Each selected row updates only the packets
starting at its designated row address and within its active width. -/
def RectFrame (s t : State b) (dst ds rows cols q scratch : ℕ) : Prop :=
  ∀ (a : Word b), (∀ j < rows, a.val < dst+j*ds ∨ dst+j*ds+cols*q ≤ a.val) →
    (a.val<scratch ∨ scratch+q≤a.val) → t.mem a=s.mem a

structure Registers (s : State b) (dst src scratch rows cols ds ss : ℕ) : Prop where
  left : s.reg 140 = word b dst
  right : s.reg 141 = word b src
  dStride : s.reg 142 = word b ds
  sStride : s.reg 143 = word b ss
  count : s.reg 144 = word b rows
  cols : s.reg 145 = word b cols
  scratchPtr : s.reg 146 = word b scratch
  one : s.reg 147 = word b 1

structure Room (b q dst src scratch rows cols ds ss : ℕ) : Prop where
  dfit : dst+rows*ds ≤ 2^b
  sfit : src+rows*ss ≤ 2^b
  tfit : scratch+q ≤ 2^b
  rowsFit : rows < 2^b
  colsFit : cols < 2^b
  qFit : q < 2^b
  dc : cols*q ≤ ds
  sc : cols*q ≤ ss
  dt : dst+rows*ds ≤ scratch ∨ scratch+q ≤ dst
  st : src+rows*ss ≤ scratch ∨ scratch+q ≤ src
  sep : dst+rows*ds ≤ src ∨ src+rows*ss ≤ dst

private theorem line_saves (z : Reg) (h : 140 ≤ z.val ∧ z.val<148) :
    Rows.saves z (line enc) = true := by
  have h₀ (a : Reg) (ha : 148 ≤ a.val) : z ≠ a := by
    intro e
    rw [e] at h
    omega
  simp [line,bump,Rows.saves,Rows.silent,block,h₀ 148 (by decide),h₀ 149 (by decide),
    h₀ 150 (by decide),h₀ 151 (by decide),saves enc z (by omega) (by omega)]

theorem rect_exec (R : Registers s dst src scratch rows cols ds ss)
    (G : Room b q dst src scratch rows cols ds ss) :
    ∃ t, Exec (rect enc) s (rectCost q rows cols) t ∧ RectFrame s t dst ds rows cols q scratch ∧
      ∀ i<rows, ∀ j<cols, ∀ (lane : Fin b) (x y : F),
        Enc (Image.codec enc) s (word b (dst+i*ds+j*q)) lane x →
        Enc (Image.codec enc) s (word b (src+i*ss+j*q)) lane y →
        Enc (Image.codec enc) t (word b (dst+i*ds+j*q)) lane (x+y) := by
  induction rows generalizing s dst src with
  | zero =>
    exact ⟨s,by simpa [rect,rectCost] using (.stop R.count : Exec (.loop 144 _) s 1 s),
      fun _ _ _ => rfl,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    have hd := G.dfit; have hs := G.sfit; have ht := G.tfit; have hrc := G.rowsFit
    have hdc := G.dc; have hsc := G.sc; have hdt := G.dt; have hst := G.st; have hds := G.sep
    simp only [Nat.succ_mul] at hd hs hdt hst hds
    let v := execute rowSetup s
    have hv : Cursor v dst src scratch cols := ⟨⟨R.left,R.right,R.scratchPtr⟩,R.cols,R.one⟩
    have hG : LineRoom b q dst src scratch cols :=
      ⟨by omega,by omega,ht,G.colsFit,G.qFit,by omega,by omega,by omega⟩
    obtain ⟨a,ha,hf,_,hA⟩ := line_exec enc hv hG
    let u := execute rowStep a
    have hp (z : Reg) (hz : 140 ≤ z.val ∧ z.val<148) : a.reg z = v.reg z :=
      Rows.saved ha z (line_saves enc z hz)
    have hU : Registers u (dst+ds) (src+ss) scratch n cols ds ss := ⟨by
      change Bin.eval .add (a.reg 140) (a.reg 142) = _
      rw [(hp 140 (by decide)).trans R.left,(hp 142 (by decide)).trans R.dStride,wAdd],by
      change Bin.eval .add (a.reg 141) (a.reg 143) = _
      rw [(hp 141 (by decide)).trans R.right,(hp 143 (by decide)).trans R.sStride,wAdd],
      (hp 142 (by decide)).trans R.dStride,(hp 143 (by decide)).trans R.sStride,by
      change Bin.eval .sub (a.reg 144) (a.reg 147) = _
      rw [(hp 144 (by decide)).trans R.count,(hp 147 (by decide)).trans R.one,wSub hrc (by omega)]
      rfl,(hp 145 (by decide)).trans R.cols,(hp 146 (by decide)).trans R.scratchPtr,
      (hp 147 (by decide)).trans R.one⟩
    have hRoom : Room b q (dst+ds) (src+ss) scratch n cols ds ss :=
      ⟨by omega,by omega,ht,by omega,G.colsFit,G.qFit,hdc,hsc,by omega,by omega,by omega⟩
    obtain ⟨t,ex,htF,htE⟩ := ih hU hRoom
    have hex : Exec (rect enc) s (rectCost q (n+1) cols) t := by
      rw [show rectCost q (n+1) cols =
        1+(rowSetup.length+(lineCost q cols+rowStep.length))+1+rectCost q n cols by
          simp only [rectCost,rowSetup,rowStep,List.length_cons,List.length_nil]; ring]
      exact .more (R.count ▸ wNonzero hrc (by omega)) (.seq (block_exec _ _) (.seq ha (block_exec _ _))) ex
    have pos (base step i : ℕ) : base+(i+1)*step = base+step+i*step := by
      rw [Nat.succ_mul]
      omega
    refine ⟨t,hex,?_,?_⟩
    · intro t' ht' hb
      have hfirst := ht' 0 (by omega)
      have hnxt : ∀ k<n, t'.val<dst+ds+k*ds ∨ dst+ds+k*ds+cols*q≤t'.val := by
        intro k hk
        simpa only [pos] using ht' (k+1) (by omega)
      exact (htF t' hnxt hb).trans (hf t' (by simpa using hfirst) hb)
    · intro i hi j hj lane x y hx hy
      have hqj := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at hqj
      by_cases heq : i=0
      · subst i
        simp only [Nat.zero_mul,Nat.add_zero] at hx hy ⊢
        exact keep enc (dst+j*q) (by omega) (fun p p₀ p₁ => htF p
          (fun k hk => Or.inl (by omega))
          (outside (by omega : dst+j*q+q≤scratch ∨ scratch+q≤dst+j*q) p₀ p₁))
          (hA j hj lane x y hx hy)
      · have hi' : i-1<n := by omega
        have hdS := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt hi)
        have hsS := Nat.mul_le_mul_right ss (Nat.succ_le_of_lt hi)
        have hm := Nat.mul_le_mul_right ds (show 1 ≤ i by omega)
        simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at hdS hsS
        rw [Nat.one_mul] at hm
        have hx' := keep enc (dst+i*ds+j*q) (by omega) (fun p p₀ p₁ => hf p
          (Or.inr (by omega)) (outside (by omega) p₀ p₁)) hx
        have hy' := keep enc (src+i*ss+j*q) (by omega) (fun p p₀ p₁ => hf p
          (outside (by omega) p₀ p₁) (outside (by omega) p₀ p₁)) hy
        have exactPos (a d : ℕ) : a+i*d=a+d+(i-1)*d :=
          (congrArg (fun j => a+j*d) (show i = (i-1)+1 by omega)).trans (pos a d (i-1))
        rw [exactPos dst ds] at hx' ⊢
        rw [exactPos src ss] at hy'
        exact htE (i-1) hi' j hj lane x y hx' hy'

end WMI.PivotCache.PlaneRect

