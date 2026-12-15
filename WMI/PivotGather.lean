import WMI.PackedWalk
import WMI.PackedRelocate
import WMI.PivotFlush
import WMI.PivotCache

/-!
# Gathering a panel of resident packed factors

One copy moves one entire plane word. A row can start at an arbitrary
packet offset and has its own source and destination stride, so the
destination need not include source padding. Cells are addressed and
counted by this actual size-uniform Word-RAM program. Source and
destination may interleave, provided the actual row intervals do not
overlap. This is not a converter from scalar entries.
-/
namespace WMI.PivotCache.Gather

open WMI.RAM WMI.Packed.Walk
variable {b p d w rows ss ds : Nat} {s t : State b}

def body : List Op :=
  [.load 190 187,.store 188 190,.alu .add 187 187 186,.alu .add 188 188 186,
    .alu .sub 189 189 186]

def line : Cmd := .loop 189 (block body)

structure Cursor (s : State b) (p d w : Nat) : Prop where
  source : s.reg 187 = word b p
  dest : s.reg 188 = word b d
  one : s.reg 186 = word b 1
  remaining : s.reg 189 = word b w

def Outside (s t : State b) (d w : Nat) : Prop :=
  ∀ x : Word b, x.val < d ∨ d+w ≤ x.val → t.mem x = s.mem x

theorem line_exec (H : Cursor s p d w) (hp : p+w ≤ 2^b) (hd : d+w ≤ 2^b)
    (hw : w < 2^b) (sep : p+w ≤ d ∨ d+w ≤ p) :
    ∃ t, Exec line s (1+7*w) t ∧
      (∀ j < w, t.mem (word b (d+j)) = s.mem (word b (p+j))) ∧ Outside s t d w := by
  induction w generalizing s p d with
  | zero => exact ⟨s,.stop H.remaining,fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ _ => rfl⟩
  | succ w ih =>
    let u := execute body s
    have hmem (a : Word b) : u.mem a = if a = word b d then s.mem (word b p) else s.mem a := by
      change (s.write (s.reg 188) (s.mem (s.reg 187))).mem a = _
      simp [State.write,H.source,H.dest]
    have hU : Cursor u (p+1) (d+1) w :=
      ⟨by change Bin.eval .add (s.reg 187) (s.reg 186) = _; rw [H.source,H.one,wAdd],
       by change Bin.eval .add (s.reg 188) (s.reg 186) = _; rw [H.dest,H.one,wAdd],
       H.one,by change Bin.eval .sub (s.reg 189) (s.reg 186) = _
                rw [H.remaining,H.one,wSub hw (by omega)]; rfl⟩
    obtain ⟨t,ex,co,frame⟩ := ih hU (by omega) (by omega) (by omega) (by omega)
    have hE : Exec line s (1+7*(w+1)) t := by
      rw [show 1+7*(w+1)=1+body.length+1+(1+7*w) by simp [body]; omega]
      exact .more (H.remaining ▸ wNonzero hw (by omega)) (block_exec _ _) ex
    refine ⟨t,hE,?_,?_⟩
    · intro j hj
      by_cases hz : j=0
      · subst j
        simp only [Nat.add_zero]
        rw [frame _ (Or.inl (by rw [word_exact (by omega)]; omega)),hmem,ite_eq_left rfl]
      · have hj' : j-1 < w := by omega
        have pos (a : Nat) : a+j = a+1+(j-1) := by omega
        rw [pos d,pos p,co _ hj',hmem]
        apply ite_eq_right
        intro h
        have hh := congrArg Fin.val h
        rw [word_exact (by omega),word_exact (by omega)] at hh
        omega
    · intro a ha
      rw [frame a (by omega),hmem]
      apply ite_eq_right
      intro he
      rw [he,word_exact (by omega)] at ha
      omega

def seed : List Op := [.mov 187 180,.mov 188 181,.mov 189 185]
def next : List Op := [.alu .add 180 180 182,.alu .add 181 181 183,.alu .sub 184 184 186]
def row : Cmd := .seq (block seed) (.seq line (block next))
def copy : Cmd := .loop 184 row

structure Ready (s : State b) (p d ss ds rows w : Nat) : Prop where
  src : s.reg 180 = word b p
  dst : s.reg 181 = word b d
  src_stride : s.reg 182 = word b ss
  dst_stride : s.reg 183 = word b ds
  rows : s.reg 184 = word b rows
  width : s.reg 185 = word b w
  one : s.reg 186 = word b 1

structure Room (b p d ss ds rows w : Nat) : Prop where
  src_fit : ∀ i < rows, p+i*ss+w ≤ 2^b
  dst_fit : ∀ i < rows, d+i*ds+w ≤ 2^b
  rows_fit : rows < 2^b
  width_fit : w < 2^b
  src_stride : w ≤ ss
  dst_stride : w ≤ ds
  apart : ∀ i < rows, ∀ j < rows, p+i*ss+w ≤ d+j*ds ∨ d+j*ds+w ≤ p+i*ss

def RectFrame (s t : State b) (d ds rows w : Nat) : Prop :=
  ∀ x : Word b, (∀ j < rows, x.val < d+j*ds ∨ d+j*ds+w ≤ x.val) → t.mem x = s.mem x

def ticks (rows w : Nat) := 1+rows*(9+7*w)

private theorem line_saves (r : Reg) (h : r.val < 187) :
    WMI.Packed.Rows.saves r line = true := by
  have hn (x : Reg) (hx : 187 ≤ x.val) : r ≠ x := by
    intro he; subst r; omega
  simp [line,body,block,WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,
    hn 187 (by decide),hn 188 (by decide),hn 189 (by decide),hn 190 (by decide)]

private theorem bumpRow (k d s : Nat) : d+(k+1)*s = d+s+k*s := by rw [Nat.succ_mul]; omega

theorem copy_exec (H : Ready s p d ss ds rows w) (R : Room b p d ss ds rows w) :
    ∃ t, Exec copy s (ticks rows w) t ∧
      RectFrame s t d ds rows w ∧
      ∀ i < rows, ∀ j < w, t.mem (word b (d+i*ds+j)) = s.mem (word b (p+i*ss+j)) := by
  induction rows generalizing s p d with
  | zero => exact ⟨s,by simpa [ticks,copy] using (.stop H.rows : Exec (.loop 184 row) s 1 s),fun _ _ => rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ rows ih =>
    let u := execute seed s
    have U : Cursor u p d w := ⟨H.src,H.dst,H.one,H.width⟩
    have hp : p+w ≤ 2^b := by simpa using R.src_fit 0 (by omega)
    have hd : d+w ≤ 2^b := by simpa using R.dst_fit 0 (by omega)
    have hs₀ : p+w ≤ d ∨ d+w ≤ p := by simpa using R.apart 0 (by omega) 0 (by omega)
    obtain ⟨v,ele,vData,vFrame⟩ := line_exec U hp hd R.width_fit hs₀
    have keep (x : Reg) (hx : x.val < 187) : v.reg x = u.reg x :=
      WMI.Packed.Rows.saved ele x (line_saves x hx)
    let z := execute next v
    have HZ : Ready z (p+ss) (d+ds) ss ds rows w := ⟨by
      change Bin.eval .add (v.reg 180) (v.reg 182) = _
      rw [(keep 180 (by decide)).trans H.src,(keep 182 (by decide)).trans H.src_stride,wAdd],by
      change Bin.eval .add (v.reg 181) (v.reg 183) = _
      rw [(keep 181 (by decide)).trans H.dst,(keep 183 (by decide)).trans H.dst_stride,wAdd],
      (keep 182 (by decide)).trans H.src_stride,(keep 183 (by decide)).trans H.dst_stride,by
      change Bin.eval .sub (v.reg 184) (v.reg 186) = _
      rw [(keep 184 (by decide)).trans H.rows,(keep 186 (by decide)).trans H.one,
        wSub R.rows_fit (by omega)]; rfl,
      (keep 185 (by decide)).trans H.width,(keep 186 (by decide)).trans H.one⟩
    have RZ : Room b (p+ss) (d+ds) ss ds rows w := by
      refine ⟨?_,?_,by have := R.rows_fit; omega,R.width_fit,R.src_stride,R.dst_stride,?_⟩
      · intro i hi; simpa only [bumpRow] using R.src_fit (i+1) (by omega)
      · intro i hi; simpa only [bumpRow] using R.dst_fit (i+1) (by omega)
      · intro i hi j hj; simpa only [bumpRow] using R.apart (i+1) (by omega) (j+1) (by omega)
    obtain ⟨t,ex,tFrame,tData⟩ := ih HZ RZ
    have hn : Exec copy s (ticks (rows+1) w) t := by
      rw [show ticks (rows+1) w = 1+(seed.length+(1+7*w+next.length))+1+ticks rows w by
        simp only [ticks,seed,next,List.length_cons,List.length_nil]; ring]
      exact .more (H.rows ▸ wNonzero R.rows_fit (by omega))
        (.seq (block_exec seed _) (.seq ele (block_exec next _))) ex
    refine ⟨t,hn,?_,?_⟩
    · intro x hx
      have h₀ := hx 0 (by omega)
      have h' : ∀ j < rows, x.val < d+ds+j*ds ∨ d+ds+j*ds+w ≤ x.val := by
        intro j hj
        simpa only [bumpRow] using hx (j+1) (by omega)
      exact (tFrame x h').trans (vFrame x (by simpa using h₀))
    · intro i hi j hj
      by_cases h0 : i=0
      · subst i
        simp only [Nat.zero_mul,Nat.add_zero]
        have h' : ∀ k < rows, (word b (d+j)).val < d+ds+k*ds ∨
            d+ds+k*ds+w ≤ (word b (d+j)).val := by
          intro k hk
          rw [word_exact (by omega)]
          have := R.dst_stride
          omega
        exact (tFrame _ h').trans (vData j hj)
      · have hi' : i-1 < rows := by omega
        have shift (p s : Nat) : p+i*s=p+s+(i-1)*s :=
          (congrArg (fun n => p+n*s) (show i=(i-1)+1 by omega)).trans (bumpRow (i-1) p s)
        rw [shift d ds,shift p ss,tData (i-1) hi' j hj,← shift p ss]
        change v.mem _ = s.mem _
        have h := R.apart i hi 0 (by omega)
        have fit := R.src_fit i hi
        simp only [Nat.zero_mul,Nat.add_zero] at h
        apply vFrame
        rw [word_exact (by omega)]
        omega


/-! ## Two independent operands, one fixed gather command -/
def rightSetup : List Op :=
  [.mov 180 191,.mov 181 192,.mov 182 193,.mov 183 194,.mov 184 195,.mov 185 196]

def gather : Cmd := .seq copy (.seq (block rightSetup) copy)

structure RightArgs (s : State b) (p d ss ds rows w : Nat) : Prop where
  src : s.reg 191 = word b p
  dst : s.reg 192 = word b d
  src_stride : s.reg 193 = word b ss
  dst_stride : s.reg 194 = word b ds
  rows : s.reg 195 = word b rows
  width : s.reg 196 = word b w

private theorem copy_saves (r : Reg) (h : 190 < r.val ∨ r.val ≤ 179 ∨ r = 186) :
    WMI.Packed.Rows.saves r copy = true := by
  have hn (x : Reg) (hlo : 180 ≤ x.val) (hhi : x.val ≤ 190) (he : x ≠ 186) : r ≠ x := by
    intro hx
    rw [hx] at h
    exact h.elim (fun h => by omega) (fun h => h.elim (fun h => by omega) he)
  simp [copy,row,seed,next,line,body,block,WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,
    hn 180 (by decide) (by decide) (by decide),hn 181 (by decide) (by decide) (by decide),
    hn 184 (by decide) (by decide) (by decide),hn 187 (by decide) (by decide) (by decide),
    hn 188 (by decide) (by decide) (by decide),hn 189 (by decide) (by decide) (by decide),
    hn 190 (by decide) (by decide) (by decide)]

theorem copy_framed (r : Reg) (h : 190 < r.val ∨ r.val ≤ 179 ∨ r = 186)
    (H : Exec copy s k t) : t.reg r = s.reg r :=
  WMI.Packed.Rows.saved H r (copy_saves r h)

/-- Separation sufficient to copy both panels sequentially. The earlier
destination cannot overlap either later input interval or later output
interval; there is no restriction between the two source panels. -/
def Separated (d ds rows w p' d' ss' ds' rows' w' : Nat) : Prop :=
  ∀ i < rows, ∀ j < rows',
    (d+i*ds+w ≤ p'+j*ss' ∨ p'+j*ss'+w' ≤ d+i*ds) ∧
    (d+i*ds+w ≤ d'+j*ds' ∨ d'+j*ds'+w' ≤ d+i*ds)

theorem two (H : Ready s p d ss ds rows w) (R : Room b p d ss ds rows w)
    {p' d' ss' ds' rows' w' : Nat}
    (H' : RightArgs s p' d' ss' ds' rows' w') (R' : Room b p' d' ss' ds' rows' w')
    (sep : Separated d ds rows w p' d' ss' ds' rows' w') :
    ∃ t, Exec gather s (ticks rows w+6+ticks rows' w') t ∧
      (∀ i < rows, ∀ j < w, t.mem (word b (d+i*ds+j)) = s.mem (word b (p+i*ss+j))) ∧
      (∀ i < rows', ∀ j < w', t.mem (word b (d'+i*ds'+j)) = s.mem (word b (p'+i*ss'+j))) ∧
      (∀ x : Word b, (∀ j < rows, x.val < d+j*ds ∨ d+j*ds+w ≤ x.val) →
        (∀ j < rows', x.val < d'+j*ds' ∨ d'+j*ds'+w' ≤ x.val) → t.mem x=s.mem x) := by
  obtain ⟨u,hl,lf,lv⟩ := copy_exec H R
  let v := execute rightSetup u
  have vr (i : Reg) (hi : 190 < i.val) : u.reg i = s.reg i := copy_framed i (Or.inl hi) hl
  have HV : Ready v p' d' ss' ds' rows' w' :=
    ⟨(vr 191 (by decide)).trans H'.src,(vr 192 (by decide)).trans H'.dst,
    (vr 193 (by decide)).trans H'.src_stride,(vr 194 (by decide)).trans H'.dst_stride,
    (vr 195 (by decide)).trans H'.rows,(vr 196 (by decide)).trans H'.width,
    (copy_framed 186 (Or.inr (Or.inr rfl)) hl).trans H.one⟩
  obtain ⟨t,hr,rf,rv⟩ := copy_exec HV R'
  refine ⟨t,?_,?_,?_,fun x fx fy => (rf x fy).trans (lf x fx)⟩
  · rw [Nat.add_assoc]
    exact .seq hl (.seq (block_exec rightSetup _) hr)
  · intro i hi j hj
    rw [rf]
    · change u.mem _ = _; exact lv i hi j hj
    · intro k hk
      have := (sep i hi k hk).2
      have hfit := R.dst_fit i hi
      rw [word_exact (by omega)]
      omega
  · intro i hi j hj
    rw [rv i hi j hj]
    apply lf
    intro k hk
    have := (sep k hk i hi).1
    have hfit := R'.src_fit i hi
    rw [word_exact (by omega)]
    omega


/-! ## Right operand packets and broadcast left coefficients -/
open WMI.Packed
variable {F : Type} [Field F] {q r n : Nat}

omit [Field F] in
private theorem slotAt (e : F ≃ Fin q) (x : Nat) (y : F) :
    slot (Image.codec e) (word b x) y = word b (x+(e y).val) :=
  wAdd _ _

omit [Field F] in
/-- An exact copy of its q plane words gives the same scalar value in
*every* lane simultaneously, by the bit-plane encoding predicate. -/
theorem copy_enc (e : F ≃ Fin q) {x y : Nat} {u v : State b} (i : Fin b) {f : F}
    (H : ∀ k < q, v.mem (word b (y+k)) = u.mem (word b (x+k)))
    (hx : Enc (Image.codec e) u (word b x) i f) :
    Enc (Image.codec e) v (word b y) i f := by
  intro z
  unfold hit
  rw [slotAt, H (e z).val (e z).isLt, ← slotAt]
  exact hx z

def packetIndex (first frequency : Nat) (j lane : Nat) := (first+j)*frequency+lane

def rightOperand (C : Cache F r n) (first frequency packets : Nat) (i : Fin b) :
    Mat F C.history.length packets :=
  Matrix.of fun k j => if h : packetIndex first frequency j.val i.val < n then
    C.right k ⟨_,h⟩ else 0

/-- The output left and right slabs are row-major in the selected window;
no Q-fold overhead beyond the q plane moves, and no per-lane term.
Padding is explicit in the resident right slab. -/
theorem resident (e : F ≃ Fin q) (C : Cache F r n)
    {px py dx dy sx sy tx ty first frequency packets : Nat}
    (A : Ready s px dx sx tx r (C.history.length*q))
    (B : RightArgs s py dy sy ty C.history.length (packets*q))
    (RA : Room b px dx sx tx r (C.history.length*q))
    (RB : Room b py dy sy ty C.history.length (packets*q))
    (sep : Separated dx tx r (C.history.length*q) py dy sy ty C.history.length (packets*q))
    (left : ∀ (i : Fin r) (k : Fin C.history.length) (l : Fin b), l.val < frequency →
      Enc (Image.codec e) s (word b (px+i.val*sx+k.val*q)) l (C.left i k))
    (right : ∀ (k : Fin C.history.length) (j : Fin packets) (l : Fin b), l.val < frequency →
      Enc (Image.codec e) s (word b (py+k.val*sy+j.val*q)) l (rightOperand C first frequency packets l k j)) :
    ∃ t, Exec gather s (8+9*(r+C.history.length)+7*q*(r*C.history.length+C.history.length*packets)) t ∧
      (∀ (i : Fin r) (k : Fin C.history.length) (l : Fin b), l.val < frequency →
        Enc (Image.codec e) t (word b (dx+i.val*tx+k.val*q)) l (C.left i k)) ∧
      (∀ (k : Fin C.history.length) (j : Fin packets) (l : Fin b), l.val < frequency →
        Enc (Image.codec e) t (word b (dy+k.val*ty+j.val*q)) l (rightOperand C first frequency packets l k j)) ∧
      (∀ x : Word b, (∀ i < r, x.val < dx+i*tx ∨ dx+i*tx+C.history.length*q ≤ x.val) →
        (∀ k < C.history.length, x.val < dy+k*ty ∨ dy+k*ty+packets*q ≤ x.val) → t.mem x=s.mem x) := by
  obtain ⟨t,run,lv,rv,frame⟩ := two A RA B RB sep
  refine ⟨t,?_,?_,?_,frame⟩
  · rw [show 8+9*(r+C.history.length)+7*q*(r*C.history.length+C.history.length*packets) =
      ticks r (C.history.length*q)+6+ticks C.history.length (packets*q) by unfold ticks; ring]
    exact run
  · intro i k l hl
    apply copy_enc e l _ (left i k l hl)
    intro z hz
    have hb := Nat.mul_le_mul_right q (Nat.succ_le_of_lt k.isLt)
    rw [Nat.succ_mul] at hb
    simpa only [Nat.add_assoc] using lv i.val i.isLt (k.val*q+z) (by omega)
  · intro k j l hl
    apply copy_enc e l _ (right k j l hl)
    intro z hz
    have hb := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at hb
    simpa only [Nat.add_assoc] using rv k.val k.isLt (j.val*q+z) (by omega)

omit [Field F] in
/-- Relocated engine reads the same physical q contiguous words. This is
the offset conversion for X/Y used by Packed.Transfer.flat. -/
theorem virtual_enc (e : F ≃ Fin q) {x off : Nat} (s : State b) (i : Fin b) (v : F) :
    Enc (Image.codec e) (Relocate.virtual (word b off) s) (word b x) i v ↔
      Enc (Image.codec e) s (word b (off+x)) i v := by
  have add_commute (j : Nat) : Relocate.shift (word b off) (word b (x+j)) =
      word b (off+x+j) := by
    apply Fin.ext
    simp only [Relocate.shift,word_val,← Nat.add_mod]
    rw [Nat.add_comm (x+j) off,Nat.add_assoc]
  simp only [Enc,hit,slotAt,Relocate.virtual,add_commute]

omit [Field F] in
/-- Translate a physical contiguous row-major slab into the representation
used by the actual offset-addressed multiplication engine. -/
theorem abi (e : F ≃ Fin q) {P K : Nat} {X off : Nat}
    (i : Fin b) (M : Mat F P K) (v : Tape.Values F m)
    (H : ∀ (z : Fin m) x,
      Enc (Image.codec e) (Relocate.virtual (word b off) s) (Tape.base (Image.codec e) b z) i x →
        v z = some x)
    (fit : X+P*K ≤ m)
    (g : ∀ p k, Enc (Image.codec e) s (word b (off+X*q+p.val*(K*q)+k.val*q)) i (M p k)) :
    Transfer.flat v X M := by
  intro p k
  have hk : X+(p.val*K+k.val) < m := by
    have h := Address.digit_lt p.isLt k.isLt
    unfold Address.digit at h
    omega
  intro u hu
  obtain rfl : u = (⟨_,hk⟩ : Fin m) := Fin.ext hu
  apply H
  rw [Tape.base,Image.codec_len]
  apply (virtual_enc e s i _).mpr
  change Enc _ _ (word b (off+(X+(p.val*K+k.val))*q)) _ _
  have h : off+(X+(p.val*K+k.val))*q = off+X*q+p.val*(K*q)+k.val*q := by ring
  rw [h]
  exact g p k

end WMI.PivotCache.Gather
