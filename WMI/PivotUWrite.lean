import WMI.PivotUDot

/-!
# Entire U append after extraction of the entering column

The old U entries are read in scalar contiguous factor order. The column
of the baseline and the single entering lane of each old V row are already
staged by URead. The common reciprocal is computed once, and each row
appends its scalar and broadcast coefficient into the inactive kth slot.
-/
namespace WMI.PivotCache.UWrite

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
variable {F : Type} [Field F] {b q r n : Nat} {e : F ≃ Fin q} {C : Cache F r n}
variable {i : Fin r} {j : Fin n} {s t : State b}

structure Area where
  u : Nat
  cap : Nat
  plane : Nat
  stride : Nat
  base : Nat
  v : Nat
  sub : Nat
  add : Nat
  mul : Nat
  inv : Nat

def raw (A : Area) (row k : Nat) := A.u+row*A.cap+k
def packed (A : Area) (q row k : Nat) := A.plane+row*A.stride+k*q

variable {A : Area}

structure Bounds (A : Area) (r q k b : Nat) : Prop where
  active : k < A.cap
  size : A.cap*q ≤ A.stride
  first : A.u+r*A.cap ≤ A.plane
  second : A.plane+r*A.stride ≤ A.base
  third : A.base+r ≤ A.v
  fourth : A.v+k ≤ A.sub
  fifth : A.sub+q*q ≤ A.add
  sixth : A.add+q*q ≤ A.mul
  seventh : A.mul+q*q ≤ A.inv
  last : A.inv+q ≤ 2^b
  rows : r < 2^b
  count : k < 2^b
  q : q < 2^b
  one : 1 < 2^b

structure Mem (e : F ≃ Fin q) (A : Area) (s : State b) (C : Cache F r n) (j : Fin n) : Prop where
  old : ∀ i, Cells e s (A.u+i.val*A.cap) (C.history.map fun o => o.u i)
  bas : ∀ i : Fin r, s.mem (word b (A.base+i.val)) = enc e b (C.base i j)
  rhs : Cells e s A.v (C.history.map fun o => o.v j)
  sub : Table e (·-·) s A.sub
  add : Table e (·+·) s A.add
  mul : Table e (·*·) s A.mul
  inv : Append.Inverses e s A.inv

structure Args (e : F ≃ Fin q) (A : Area) (s : State b) (C : Cache F r n) (i : Fin r) : Prop where
  dot : UDot.Args s A.u A.cap A.base A.v A.add A.mul A.inv C
  plane : s.reg 183 = word b A.plane
  stride : s.reg 184 = word b A.stride
  sub : s.reg 188 = word b A.sub
  pivot : s.reg 193 = word b i.val
  one : s.reg 195 = word b 1
  zero : s.reg 196 = enc e b 0
  unit : s.reg 197 = enc e b 1
  rows : s.reg 199 = word b r

def Cursor (s : State b) (m k : Nat) : Prop :=
  s.reg 192 = word b m ∧ s.reg 194 = word b k

def locate (q : Nat) : List Op :=
  [.alu .mul 160 192 182,.alu .add 160 180 160,.alu .add 160 160 185,
   .alu .mul 161 192 184,.alu .add 161 183 161,.lit 162 q,.alu .mul 162 185 162,.alu .add 161 161 162]

def move : List Op := [.alu .add 192 192 195,.alu .sub 194 194 195]
def start : List Op := [.lit 192 0,.mov 194 199]
def row (q : Nat) : Cmd := .seq (UDot.code q 192)
  (.seq (block (locate q)) (.seq (UStore.code q) (block move)))
def sweep (q : Nat) : Cmd := .loop 194 (row q)
def code (q : Nat) : Cmd := .seq (.seq (UDot.inverse q) (block start)) (sweep q)

def perRow (q k : Nat) := 53+8*q+15*k
def ticks (q r k : Nat) := 17+15*k+r*perRow q k

def Frame (s t : State b) (A : Area) (r q k : Nat) : Prop :=
  ∀ z : Word b, (∀ i < r, z.val ≠ raw A i k) →
    (∀ i < r, z.val < packed A q i k ∨ packed A q i k+q ≤ z.val) →
    t.mem z=s.mem z

omit [Field F] in
private theorem readers {s t : State b} {p : Nat} {xs : List F} (h : Cells e s p xs)
    (fit : p+xs.length ≤ 2^b)
    (frame : ∀ a : Word b, p ≤ a.val → a.val < p+xs.length → t.mem a=s.mem a) :
    Cells e t p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := h
    rw [List.length_cons] at fit frame
    refine ⟨?_,ih hs (by omega) (fun a al ar => frame a (by omega) (by omega))⟩
    rw [frame _ (by rw [word_exact (by omega)]) (by rw [word_exact (by omega)]; omega)]
    exact hx

private theorem bounds {k : Nat} (R : Bounds A r q k b) :
    A.u ≤ A.plane ∧ A.plane ≤ A.base ∧ A.base ≤ A.v ∧ A.v ≤ A.sub ∧
      A.sub ≤ A.add ∧ A.add ≤ A.mul ∧ A.mul ≤ A.inv ∧ A.inv ≤ 2^b := by
  have := R.first; have := R.second; have := R.third; have := R.fourth
  have := R.fifth; have := R.sixth; have := R.seventh; have := R.last
  omega

private theorem raw_range {k i : Nat} (R : Bounds A r q k b) (hi : i < r) :
    A.u ≤ raw A i k ∧ raw A i k < A.plane := by
  have h := Address.digit_lt hi R.active
  unfold Address.digit at h
  have := R.first
  unfold raw
  omega

private theorem plane_range {k i : Nat} (R : Bounds A r q k b) (hi : i < r) :
    A.plane ≤ packed A q i k ∧ packed A q i k+q ≤ A.base := by
  have hk := Nat.mul_le_mul_right q (show k+1 ≤ A.cap from R.active)
  rw [Nat.succ_mul] at hk
  have hp := Nat.mul_le_mul_right A.stride (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at hp
  have := R.second
  have := R.size
  unfold packed
  omega

omit [Field F] in
private theorem highFrame (R : Bounds A r q C.history.length b)
    (fr : Frame s t A r q C.history.length) (x : Word b) (hx : A.base ≤ x.val) :
    t.mem x = s.mem x := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := bounds R
  apply fr x
  · intro i hi; have := (raw_range R hi).2; omega
  · intro i hi; have := (plane_range R hi).2; omega

private theorem mem_next (M : Mem e A s C j) (R : Bounds A r q C.history.length b)
    (fr : Frame s t A r q C.history.length) : Mem e A t C j := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := bounds R
  have right := R.fourth
  have left := R.third
  have A' := R.fifth; have B' := R.sixth; have C' := R.seventh; have D' := R.last
  have addr (x y : F) : q*(e x).val+(e y).val < q*q := by
    simpa [Address.digit,Nat.mul_comm (e x).val q] using Address.digit_lt (e x).isLt (e y).isLt
  refine ⟨?_,?_,readers M.rhs (by simpa using (show A.v+C.history.length ≤ 2^b by omega))
    (fun a h _ => highFrame R fr a (by omega)),?_,?_,?_,?_⟩
  · intro i
    have hp := (raw_range R i.isLt).2
    apply readers (M.old i) (by simpa [raw] using (show A.u+i.val*A.cap+C.history.length ≤ 2^b from by unfold raw at hp; omega))
    intro x hl hh
    have hh' : x.val < raw A i.val C.history.length := by simpa [raw] using hh
    apply fr x
    · intro j hj he
      rw [he] at hl hh'
      unfold raw at hl hh'
      by_cases e : j < i.val
      · have h := Nat.mul_le_mul_right A.cap (Nat.succ_le_of_lt e)
        rw [Nat.succ_mul] at h
        have := R.active
        omega
      · have h := Nat.mul_le_mul_right A.cap (show i.val ≤ j by omega)
        omega
    · intro j hj
      have h := (plane_range R hj).1
      omega
  · intro i
    have hi := i.isLt
    rw [highFrame R fr _ (by rw [word_exact (by omega)]; omega)]
    exact M.bas i
  · intro x y
    have hp := addr x y
    rw [highFrame R fr _ (by rw [word_exact (by unfold address; omega)]; unfold address; omega)]
    exact M.sub x y
  · intro x y
    have hp := addr x y
    rw [highFrame R fr _ (by rw [word_exact (by unfold address; omega)]; unfold address; omega)]
    exact M.add x y
  · intro x y
    have hp := addr x y
    rw [highFrame R fr _ (by rw [word_exact (by unfold address; omega)]; unfold address; omega)]
    exact M.mul x y
  · intro x
    have hi := (e x).isLt
    rw [highFrame R fr _ (by rw [word_exact (by omega)]; omega)]
    exact M.inv x


private theorem loc_saves (q : Nat) (z : Reg) (hz : 180 ≤ z.val) :
    Rows.saves z (block (locate q)) = true := by
  have hn (a : Reg) (ha : a.val<180) : z ≠ a := by intro he; subst z; omega
  simp [locate,block,Rows.saves,Rows.silent,hn 160 (by decide),hn 161 (by decide),hn 162 (by decide)]

theorem row_saves (q : Nat) (z : Reg) (h : 180 ≤ z.val) (hp : z ≠ 192) (hk : z ≠ 194) :
    Rows.saves z (row q) = true := by
  have hn (a : Reg) (ha : a.val<180) : z ≠ a := by intro he; subst z; omega
  simp [row,move,block,Rows.saves,Rows.silent,hp,hk,UDot.preserves _ _ _
    ⟨Or.inr (by omega),hn 167 (by decide),hn 169 (by decide)⟩,loc_saves _ _ h,
    UStore.saves _ _ (by omega : 166 ≤ z.val)]

private theorem args_copy {i : Fin r} (G : Args e A s C i)
    (h : ∀ z : Reg, 180 ≤ z.val → z ≠ 192 → z ≠ 194 → z ≠ 198 → t.reg z = s.reg z) :
    Args e A t C i := by
  constructor
  · constructor
    all_goals rw [h _ (by decide) (by decide) (by decide) (by decide)]
    all_goals first | exact G.dot.u | exact G.dot.cap | exact G.dot.base | exact G.dot.v |
      exact G.dot.ap | exact G.dot.mp | exact G.dot.ip | exact G.dot.active
  · exact (h 183 (by decide) (by decide) (by decide) (by decide)).trans G.plane
  · exact (h 184 (by decide) (by decide) (by decide) (by decide)).trans G.stride
  · exact (h 188 (by decide) (by decide) (by decide) (by decide)).trans G.sub
  · exact (h 193 (by decide) (by decide) (by decide) (by decide)).trans G.pivot
  · exact (h 195 (by decide) (by decide) (by decide) (by decide)).trans G.one
  · exact (h 196 (by decide) (by decide) (by decide) (by decide)).trans G.zero
  · exact (h 197 (by decide) (by decide) (by decide) (by decide)).trans G.unit
  · exact (h 199 (by decide) (by decide) (by decide) (by decide)).trans G.rows

def Recip (e : F ≃ Fin q) (s : State b) (C : Cache F r n) (i : Fin r) (j : Fin n) : Prop :=
  s.reg 198 = enc e b (C.eval i j)⁻¹

def RawPrefix (e : F ≃ Fin q) (s : State b) (C : Cache F r n)
    (i : Fin r) (j : Fin n) (A : Area) (m : Nat) : Prop :=
  ∀ p : Fin r, p.val<m → s.mem (word b (raw A p.val C.history.length)) =
    enc e b ((C.prepare i j).u p)

def PlanePrefix (e : F ≃ Fin q) (s : State b) (C : Cache F r n)
    (i : Fin r) (j : Fin n) (A : Area) (m : Nat) : Prop :=
  ∀ p : Fin r, p.val<m → ∀ l : Fin b,
    Enc (Image.codec e) s (word b (packed A q p.val C.history.length)) l ((C.prepare i j).u p)

private theorem inverse_and_start (G : Args e A s C i) (M : Mem e A s C j)
    (H : Bounds A r q C.history.length b) :
    ∃ t, Exec (.seq (UDot.inverse q) (block start)) s (16+15*C.history.length) t ∧
      Args e A t C i ∧ Recip e t C i j ∧ Cursor t 0 r ∧ t.mem=s.mem := by
  obtain ⟨u,he,hRec,hm⟩ := UDot.pivot_inverse G.dot G.pivot M.add M.mul M.inv (M.old i)
    M.rhs (M.bas i) H.count H.one
  let t := execute start u
  have hx : Exec (.seq (UDot.inverse q) (block start)) s (16+15*C.history.length) t := by
    rw [show 16+15*C.history.length=(15*C.history.length+14)+2 by omega]
    exact .seq he (block_exec start _)
  have ss (z : Reg) (hz : 180 ≤ z.val) (h' : z ≠ 198) : u.reg z = s.reg z := by
    apply Rows.saved he
    apply UDot.inverse_saves
    have hd (x : Reg) (hx : x.val < 180) : z ≠ x := by intro h; subst z; omega
    exact ⟨Or.inr (by omega),hd 167 (by decide),hd 169 (by decide),hd 168 (by decide),h'⟩
  refine ⟨t,hx,?_,hRec,⟨rfl,(ss 199 (by decide) (by decide)).trans G.rows⟩,hm⟩
  refine args_copy G ?_
  intro z hz h₁ h₂ hz'
  change ((u.put 192 (word b 0)).put 194 (u.reg 199)).reg z = _
  rw [State.put_ne _ _ h₂,State.put_ne _ _ h₁,ss z hz hz']
  

private theorem row_exec (G : Args e A s C i) (M : Mem e A s C j)
    (R : Bounds A r q C.history.length b) (rv : Recip e s C i j)
    {x rem : Nat} (hx : x+rem+1=r) (X : Cursor s x (rem+1))
    (old : RawPrefix e s C i j A x) (oldP : PlanePrefix e s C i j A x) :
    ∃ t, Exec (row q) s (perRow q C.history.length-2) t ∧
      Args e A t C i ∧ Mem e A t C j ∧ Recip e t C i j ∧ Cursor t (x+1) rem ∧
      RawPrefix e t C i j A (x+1) ∧ PlanePrefix e t C i j A (x+1) ∧
      Frame s t A r q C.history.length := by
  let f : Fin r := ⟨x,by omega⟩
  have fx : f.val = x := rfl
  obtain ⟨u,hq,ans,mem⟩ := UDot.query G.dot 192 X.1 M.add M.mul (M.old f) M.rhs (M.bas f) R.count R.one
  have save (z : Reg) (h : 180 ≤ z.val) : u.reg z = s.reg z := by
    apply Rows.saved hq
    apply UDot.preserves
    have hn (w : Reg) (hw : w.val<180) : z ≠ w := by intro he; subst z; omega
    exact ⟨Or.inr (by omega),hn 167 (by decide),hn 169 (by decide)⟩
  let v := execute (locate q) u
  have dR : v.reg 160 = word b (raw A x C.history.length) := by
    change Bin.eval .add (Bin.eval .add (u.reg 180) (Bin.eval .mul (u.reg 192) (u.reg 182)))
      (u.reg 185) = _
    rw [(save 180 (by decide)).trans G.dot.u,(save 192 (by decide)).trans X.1,
      (save 182 (by decide)).trans G.dot.cap,(save 185 (by decide)).trans G.dot.active,wMul,wAdd,wAdd]
    rfl
  have dP : v.reg 161 = word b (packed A q x C.history.length) := by
    change Bin.eval .add (Bin.eval .add (u.reg 183) (Bin.eval .mul (u.reg 192) (u.reg 184)))
      (Bin.eval .mul (u.reg 185) (word b q)) = _
    rw [(save 183 (by decide)).trans G.plane,(save 192 (by decide)).trans X.1,
      (save 184 (by decide)).trans G.stride,(save 185 (by decide)).trans G.dot.active,wMul,wMul,wAdd,wAdd]
    rfl
  have vArgs : UStore.Args e v (raw A x C.history.length) (packed A q x C.history.length)
      A.sub A.mul x i.val (C.eval f j) (C.eval i j)⁻¹ :=
    ⟨dR,dP,(save 188 (by decide)).trans G.sub,(save 190 (by decide)).trans G.dot.mp,
      (save 192 (by decide)).trans X.1,(save 193 (by decide)).trans G.pivot,
      (save 195 (by decide)).trans G.one,(save 196 (by decide)).trans G.zero,
      (save 197 (by decide)).trans G.unit,(save 198 (by decide)).trans rv,ans⟩
  have vMem : v.mem = s.mem := mem
  have subT : Table e (·-·) v A.sub := by intro x y; rw [vMem]; exact M.sub x y
  have mulT : Table e (·*·) v A.mul := by intro x y; rw [vMem]; exact M.mul x y
  obtain ⟨ua,hs,scalar,symbol,frame⟩ := UStore.exec vArgs subT mulT (by have := R.rows; omega)
    (i.isLt.trans R.rows) R.one R.q
    (by have hl := (raw_range R f.isLt).2; have hr := (plane_range R f.isLt).1; rw [fx] at hl hr; omega)
    (by have ht := (plane_range R f.isLt).2; rw [fx] at ht; obtain ⟨_,_,_,_,_,_,_,_⟩ := bounds R; omega)
  let t := execute move ua
  have patch : UStore.value x i.val (C.eval f j) (C.eval i j)⁻¹ = (C.prepare i j).u f := by
    change UStore.value f.val i.val _ _ = _
    simp only [UStore.value,Cache.prepare,Fin.val_inj,div_eq_mul_inv]
  have oldRegisters (z : Reg) (hz : 180 ≤ z.val) : ua.reg z = s.reg z :=
    ((Rows.saved hs z (UStore.saves _ _ (by omega))).trans
      (Rows.saved (block_exec (locate q) u) z (loc_saves q z hz))).trans (save z hz)
  have run : Exec (row q) s (perRow q C.history.length-2) t := by
    rw [show perRow q C.history.length-2 =
        (15*C.history.length+12)+(locate q).length+((29+8*q)+move.length) by
          simp [perRow,locate,move]; omega]
    have h₀ := Exec.seq hq (.seq (block_exec (locate q) _) (.seq hs (block_exec move _)))
    simpa only [row,t,Nat.add_assoc] using h₀
  have G' := args_copy G (fun z hz he hf _ => Rows.saved run z (row_saves q z hz he hf))
  have hRec : Recip e t C i j := (Rows.saved run 198 (row_saves q 198 (by decide) (by decide) (by decide))).trans rv
  have cursor : Cursor t (x+1) rem := by
    constructor
    · change Bin.eval .add (ua.reg 192) (ua.reg 195) = _
      rw [(oldRegisters 192 (by decide)).trans X.1,(oldRegisters 195 (by decide)).trans G.one,wAdd]
    · change Bin.eval .sub (ua.reg 194) (ua.reg 195) = _
      rw [(oldRegisters 194 (by decide)).trans X.2,(oldRegisters 195 (by decide)).trans G.one,
        wSub (by have := R.rows; omega) (by omega)]; rfl
  have hf : Frame s t A r q C.history.length :=
    fun z zr zp => (frame z (zr x f.isLt) (zp x f.isLt)).trans (congrFun vMem z)
  have smaller (g : Fin r) (hne : g ≠ f) (hh : g.val < x+1) : g.val<x := by
    have he : g.val≠x := fun he => hne (Fin.ext he)
    omega
  have rsep (k : Fin r) (hk : k.val < x) : raw A k.val C.history.length ≠ raw A x C.history.length := by
    have hh := Nat.mul_le_mul_right A.cap (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at hh
    unfold raw
    have := R.active
    omega
  have psep (k : Fin r) (hk : k.val < x) :
      packed A q k.val C.history.length + q ≤ packed A q x C.history.length := by
    have hh := Nat.mul_le_mul_right A.stride (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at hh
    have hh' := Nat.mul_le_mul_right q (Nat.succ_le_of_lt R.active)
    rw [Nat.succ_mul] at hh'
    have := R.size
    unfold packed
    omega
  refine ⟨t,run,G',mem_next M R hf,hRec,cursor,?_,?_,hf⟩
  · intro g hg
    change ua.mem _ = _
    by_cases he : g=f
    · subst g; rw [scalar,patch]
    · have small := smaller g he hg
      have a := raw_range R g.isLt
      have d := plane_range R f.isLt
      rw [fx] at d
      have fit := word_exact (show raw A g.val C.history.length < 2^b by
        obtain ⟨_,_,_,_,_,_,_,_⟩ := bounds R; omega)
      rw [frame _ (by rw [fit]; exact rsep g small)
        (Or.inl (by rw [fit]; omega)),vMem]
      exact old g small
  · intro g hg l
    by_cases he : g=f
    · subst g
      change Enc _ ua _ _ _
      rw [← patch]
      exact symbol l
    · intro z
      have small := smaller g he hg
      have ps := psep g small
      have a := (raw_range R f.isLt).2
      rw [fx] at a
      have bg := plane_range R g.isLt
      have qz := (e z).isLt
      have fit : packed A q g.val C.history.length+(e z).val < 2^b := by
        obtain ⟨_,_,_,_,_,_,_,_⟩ := bounds R; omega
      have haddr : slot (Image.codec e) (word b (packed A q g.val C.history.length)) z =
          word b (packed A q g.val C.history.length+(e z).val) := wAdd _ _
      rw [hit,haddr]
      change (ua.mem _).val.testBit _ = true ↔ _
      rw [frame _ (by rw [word_exact fit]; omega) (Or.inl (by rw [word_exact fit]; omega)),vMem,← haddr]
      exact oldP g small l z

theorem exec (G : Args e A s C i) (M : Mem e A s C j) (R : Bounds A r q C.history.length b) :
    ∃ t, Exec (code q) s (ticks q r C.history.length) t ∧
      RawPrefix e t C i j A r ∧ PlanePrefix e t C i j A r ∧
      Mem e A t C j ∧ Frame s t A r q C.history.length := by
  obtain ⟨u,he,gu,inv,cur,mem⟩ := inverse_and_start G M R
  have mu : Mem e A u C j := mem_next M R (fun z _ _ => congrFun mem z)
  have go (m x : Nat) (hm : x+m=r) (s : State b) (ga : Args e A s C i) (ma : Mem e A s C j)
      (ri : Recip e s C i j) (cu : Cursor s x m)
      (pre : RawPrefix e s C i j A x) (prev : PlanePrefix e s C i j A x) :
      ∃ t, Exec (sweep q) s (1+m*perRow q C.history.length) t ∧
        RawPrefix e t C i j A r ∧ PlanePrefix e t C i j A r ∧
        Mem e A t C j ∧ Frame s t A r q C.history.length := by
    induction m generalizing s x with
    | zero =>
      have hx : x=r := by omega
      subst x
      exact ⟨s,by simpa [sweep] using (Exec.stop cu.2 : Exec (.loop 194 (row q)) s 1 s),pre,prev,ma,fun _ _ _ => rfl⟩
    | succ m ih =>
      obtain ⟨t,rt,gt,mt,it,ct,st,sp,sf⟩ := row_exec ga ma R ri (by omega) cu pre prev
      obtain ⟨z,rz,zr,zp,zm,zf⟩ := ih (x+1) (by omega) t gt mt it ct st sp
      have NZ : s.reg 194 ≠ word b 0 := cu.2 ▸ wNonzero (by have := R.rows; omega) (by omega)
      have eq : 1+(m+1)*perRow q C.history.length =
          1+(perRow q C.history.length-2)+1+(1+m*perRow q C.history.length) := by
        rw [Nat.succ_mul]
        have h : 2 ≤ perRow q C.history.length := by unfold perRow; omega
        omega
      exact ⟨z,eq ▸ (.more NZ rt rz : Exec (.loop 194 _) s _ z),zr,zp,zm,
        fun a ra rp => (zf a ra rp).trans (sf a ra rp)⟩
  obtain ⟨t,run,tr,tp,tm,tf⟩ := go r 0 (by omega) u gu mu inv cur
    (fun _ hh => False.elim (Nat.not_lt_zero _ hh))
    (fun _ hh => False.elim (Nat.not_lt_zero _ hh))
  have ht : Exec (code q) s ((16+15*C.history.length)+(1+r*perRow q C.history.length)) t := by
    exact .seq he run
  refine ⟨t,?_,tr,tp,tm,fun a ra rp => (tf a ra rp).trans (congrFun mem a)⟩
  convert ht using 1
  unfold ticks
  omega

end WMI.PivotCache.UWrite
