import WMI.PackedMorton
import WMI.PackedGrid
import WMI.PackedForm

/-!
# Runtime transfer between scalar-wire order and tensor digit order

The input transfer embeds an arbitrary subrectangle into a full
power-shaped slab and explicitly writes zero wherever padding is needed.
The inverse transfer returns the full product in ordinary row-major order.
Every transfer is generated without a supplied permutation or tape: one
ADD with literal zero is emitted per cell and charged on the RAM.
-/
namespace WMI.Packed.Permute
open WMI.RAM WMI.Packed.Tape WMI.Packed.Emit WMI.Packed.Walk WMI.Packed.Form
variable {F : Type} {b m src dst z u v h a c pc : ℕ} {forward : Bool} {s : State b}

abbrev Index (a c h : ℕ) := Fin (a^h) × Fin (c^h)
def total (a c h : ℕ) := a^h*c^h

def image (forward : Bool) (x : Index a c h) :=
  if forward then (Digits.addr a c h x).val else x.1.val*c^h + x.2.val

def input (forward : Bool) (src z u v : ℕ) (x : Index a c h) :=
  if forward then
    if x.1.val < u ∧ x.2.val < v then src + (x.1.val*v+x.2.val) else z
  else src + (Digits.addr a c h x).val

def extent (forward : Bool) (a c h u v : ℕ) :=
  if forward then u*v else total a c h

structure Room (forward : Bool) (m src dst z u v a c h : ℕ) : Prop where
  row : u ≤ a^h
  col : v ≤ c^h
  source : src+extent forward a c h u v ≤ m
  target : dst+total a c h ≤ m
  literal : z < m
  outside : z < dst ∨ dst+total a c h ≤ z
  split : src+extent forward a c h u v ≤ dst ∨ dst+total a c h ≤ src

private theorem row_bound {i j p q : ℕ} (hi : i < p) (hj : j < q) : i*q+j < p*q := by
  have ht := Nat.mul_le_mul_right q (show i+1 ≤ p from hi)
  rw [Nat.succ_mul] at ht
  omega

private theorem dig_bound (x : Index a c h) : (Digits.addr a c h x).val < total a c h := by
  unfold total
  rw [← Nat.mul_pow]
  exact (Digits.addr a c h x).isLt

theorem image_bound (forward : Bool) (x : Index a c h) : image forward x < total a c h := by
  unfold image
  split
  · exact dig_bound x
  · exact row_bound x.1.isLt x.2.isLt

theorem image_inj (forward : Bool) : Function.Injective (image (a:=a) (c:=c) (h:=h) forward) := by
  intro x y he
  unfold image at he
  split at he
  · exact (Digits.addr a c h).injective (Fin.ext he)
  · apply finProdFinEquiv.injective
    apply Fin.ext
    change x.2.val+c^h*x.1.val = y.2.val+c^h*y.1.val
    rw [Nat.mul_comm (c^h) x.1.val,Nat.mul_comm (c^h) y.1.val]
    omega

variable (H : Room forward m src dst z u v a c h)

private theorem input_bound (forward : Bool) (src z u v : ℕ) (x : Index a c h) :
    src ≤ input forward src z u v x ∧ input forward src z u v x < src+extent forward a c h u v ∨
      input forward src z u v x = z := by
  unfold input extent
  split
  · split
    · next hx => have := row_bound hx.1 hx.2; omega
    · exact Or.inr rfl
  · have := dig_bound x; omega

def gate (H : Room forward m src dst z u v a c h) (x : Index a c h) : Gate m where
  isMul := false
  left := ⟨input forward src z u v x,by
    have := input_bound forward src z u v x; have := H.literal; have := H.source; omega⟩
  right := ⟨z,H.literal⟩
  dst := ⟨dst+image forward x,by have := image_bound forward x; have := H.target; omega⟩
  left_ne := Fin.ne_of_val_ne (by
    change input forward src z u v x ≠ dst+image forward x
    have := input_bound forward src z u v x; have := image_bound forward x; have := H.outside; have := H.split; omega)
  right_ne := Fin.ne_of_val_ne (by
    change z ≠ dst+image forward x
    have := image_bound forward x; have := H.outside; omega)

def tape := (Grid.cells (a^h) (c^h)).map (gate H)
@[simp] theorem tape_length : (tape H).length = total a c h := by simp [tape,total]

theorem effect [Semiring F] (data : Values F m) (X : Index a c h → F)
    (hx : ∀ i, At data (input forward src z u v i) (X i)) (hz : At data z 0) :
    let w := Form.exec (tape H) data
    (∀ i : Fin m, i.val < dst ∨ dst+total a c h ≤ i.val → w i = data i) ∧
      ∀ x, At w (dst+image forward x) (X x) := by
  have sep (x y : Index a c h) : (gate H x).left ≠ (gate H y).dst ∧
      (gate H x).right ≠ (gate H y).dst := by
    have h₀ := input_bound forward src z u v x
    have h₁ := image_bound forward y
    have h₂ := H.outside
    have h₃ := H.split
    exact ⟨Fin.ne_of_val_ne (by change input forward src z u v x ≠ dst+image forward y; omega),
      Fin.ne_of_val_ne (by change z ≠ dst+image forward y; omega)⟩
  have go (xs : List (Index a c h)) (w : Values F m)
      (hl : ∀ i, w (gate H i).left = some (X i)) (hr : ∀ i, w (gate H i).right = some 0) :
      let t := Form.exec (xs.map (gate H)) w
      (∀ i ∈ xs, t (gate H i).dst = some (X i)) ∧
      ∀ z, (∀ i ∈ xs, z ≠ (gate H i).dst) → t z = w z := by
    induction xs generalizing w with
    | nil => exact ⟨fun i h => False.elim (List.not_mem_nil h),fun _ _ => rfl⟩
    | cons i xs ih =>
      let p := (gate H i).step (· + ·) (· * ·) w
      have pl (j) : p (gate H j).left = some (X j) := by
        simp [p,Gate.step,(sep j i).1,hl]
      have pr (j) : p (gate H j).right = some 0 := by
        simp [p,Gate.step,(sep j i).2,hr]
      obtain ⟨ht,hf⟩ := ih p pl pr
      refine ⟨?_,?_⟩
      · intro j hj
        by_cases hm : j ∈ xs
        · exact ht j hm
        have eq := (List.mem_cons.mp hj).resolve_right hm
        subst j
        have hne (j) (hj : j ∈ xs) : (gate H i).dst ≠ (gate H j).dst := by
          intro he
          have hh : dst+image forward i = dst+image forward j := congrArg Fin.val he
          have hp := image_inj forward (Nat.add_left_cancel hh)
          exact hm (hp.symm ▸ hj)
        refine (hf _ hne).trans ?_
        have hi : (gate H i).isMul = false := rfl
        simp [p,Gate.step,Gate.op,hl,hr,hi]
      · intro x hx
        exact (hf x (fun j hj => hx j (List.mem_cons_of_mem _ hj))).trans
          (by simp [p,Gate.step,hx i List.mem_cons_self])
  obtain ⟨ht,hf⟩ := go (Grid.cells (a^h) (c^h)) data
    (fun i => hx i _ rfl) (fun _ => hz _ rfl)
  refine ⟨?_,?_⟩
  · intro i hi
    apply hf
    intro j _
    exact Fin.ne_of_val_ne (by change i.val ≠ dst+image forward j; have := image_bound forward j; omega)
  · intro i j hj
    rw [show j = (gate H i).dst from Fin.ext hj]
    exact ht i (Grid.all i)

def before : List Op := [.mov 106 116,.mov 107 117,.mov 108 61]

def locate (forward : Bool) : List Op :=
  [.lit 21 0,.mov 23 56] ++
    if forward then
      [.alu .mul 120 116 115,.alu .add 120 120 117,.alu .add 120 112 120,
       .alu .lt 121 116 114,.alu .lt 122 117 115,.alu .mul 121 121 122,
       .alu .sub 122 118 121,.alu .mul 120 120 121,.alu .mul 122 56 122,
       .alu .add 22 120 122,.alu .add 24 113 103]
    else
      [.alu .add 22 112 103,.alu .mul 24 116 119,.alu .add 24 24 117,.alu .add 24 113 24]

private theorem less {x y : ℕ} (hx : x < 2^b) (hy : y < 2^b) :
    Bin.eval .lt (word b x) (word b y) = word b (if x < y then 1 else 0) := by
  rw [Bin.eval,word_exact hx,word_exact hy]

private theorem loc (x : Index a c h) (P : Grid.Parameters s src dst z u v h (c^h))
    (hx : s.reg 116 = word b x.1.val) (hy : s.reg 117 = word b x.2.val)
    (hd : s.reg 103 = word b (Digits.addr a c h x).val)
    (hp : s.reg 20 = word b pc) (ha : a^h < 2^b) (hc : c^h < 2^b) (hb : 1 < 2^b) :
    Ready (execute (locate forward) s) pc (gate H x) := by
  cases forward
  · refine ⟨hp,rfl,?_,P.zero,?_⟩
    · change Bin.eval .add (s.reg 112) (s.reg 103) = _
      rw [P.src,hd,wAdd]; rfl
    · change Bin.eval .add (s.reg 113)
        (Bin.eval .add (Bin.eval .mul (s.reg 116) (s.reg 119)) (s.reg 117)) = _
      rw [P.dst,hx,P.count,hy,wMul,wAdd,wAdd]; rfl
  · refine ⟨hp,rfl,?_,P.zero,?_⟩
    · let outside := Bin.eval .mul (Bin.eval .lt (s.reg 116) (s.reg 114))
        (Bin.eval .lt (s.reg 117) (s.reg 115))
      let linear := Bin.eval .add (s.reg 112)
        (Bin.eval .add (Bin.eval .mul (s.reg 116) (s.reg 115)) (s.reg 117))
      change Bin.eval .add (Bin.eval .mul linear outside)
        (Bin.eval .mul (s.reg 56) (Bin.eval .sub (s.reg 118) outside)) =
        word b (input true src z u v x)
      have hl : linear = word b (src+(x.1.val*v+x.2.val)) := by
        unfold linear; rw [P.src,hx,P.cols,hy,wMul,wAdd,wAdd]
      have hm : outside = word b (if x.1.val < u ∧ x.2.val < v then 1 else 0) := by
        unfold outside
        rw [hx,hy,P.rows,P.cols,less (x.1.isLt.trans ha) (H.row.trans_lt ha),
          less (x.2.isLt.trans hc) (H.col.trans_lt hc),wMul]
        by_cases h₁ : x.1.val < u <;> by_cases h₂ : x.2.val < v <;> simp [h₁,h₂]
      rw [hl,hm,P.zero,P.one,wMul]
      simp only [input,ite_true]
      split
      · rw [wSub hb (by decide),wMul,wAdd]; simp
      · rw [wSub hb (by decide),wMul,wAdd]; simp
    · change Bin.eval .add (s.reg 113) (s.reg 103) = _
      rw [P.dst,hd,wAdd]; rfl

def cell (forward : Bool) (q a c : ℕ) : Cmd :=
  .seq (block before) (.seq (Morton.code a c)
    (.seq (block (locate forward)) (block (emit q))))

def cost (a c h : ℕ) := 29+Morton.charge a c h

theorem call (codec : Codec F) (ha : a^h < 2^b) (hc : c^h < 2^b)
    (hd : h < 2^b) (hb : 1 < 2^b) :
    Grid.Call codec (cell forward codec.symbols.length a c) (gate H) src dst z u v h (cost a c h) b := by
  intro s pc i j P hp hx hy fit
  let p := execute before s
  obtain ⟨t,n,he,hn,ht,hm⟩ := Morton.exec i j (s:=p) hx hy P.depth ha hc hd
  have pt : Grid.Parameters t src dst z u v h (c^h) :=
    ⟨(Rows.saved he 112 rfl).trans P.src,(Rows.saved he 113 rfl).trans P.dst,
      (Rows.saved he 56 rfl).trans P.zero,(Rows.saved he 114 rfl).trans P.rows,
      (Rows.saved he 115 rfl).trans P.cols,(Rows.saved he 61 rfl).trans P.depth,
      (Rows.saved he 118 rfl).trans P.one,(Rows.saved he 119 rfl).trans P.count⟩
  have hr := loc H (i,j) pt ((Rows.saved he 116 rfl).trans hx)
    ((Rows.saved he 117 rfl).trans hy) ht ((Rows.saved he 20 rfl).trans hp) ha hc hb
  obtain ⟨ew,hw⟩ := Emit.write codec hr fit
  let w := execute (emit codec.symbols.length) (execute (locate forward) t)
  have ex : Exec (cell forward codec.symbols.length a c) s
      (before.length+(n+((locate forward).length+13))) w :=
    .seq (block_exec _ _) (.seq he (.seq (block_exec _ _) ew))
  refine ⟨w,_,ex,?_,⟨hw.fit,hw.data,?_,hw.cursor⟩,?_,?_,?_⟩
  · have h₀ : before.length = 3 := rfl
    have h₁ : (locate forward).length ≤ 13 := by cases forward <;> decide
    unfold cost; omega
  · cases forward <;> exact fun y hy => (hw.frame y hy).trans (congrFun hm y)
  · cases forward <;> exact ⟨pt.src,pt.dst,pt.zero,pt.rows,pt.cols,pt.depth,pt.one,pt.count⟩
  · cases forward <;> exact (Rows.saved he 116 rfl).trans hx
  · cases forward <;> exact (Rows.saved he 117 rfl).trans hy

def start (a c : ℕ) : Cmd :=
  .seq (powInto a 61 116) (.seq (powInto c 61 119) (.op (.lit 118 1)))

def code (forward : Bool) (q a c : ℕ) : Cmd :=
  .seq (start a c) (Grid.code (cell forward q a c))

def charge (a c h : ℕ) :=
  13+8*h+Grid.bound (cost a c h) (a^h) (c^h)

structure Ready (s : State b) (src dst z u v h : ℕ) : Prop where
  source : s.reg 112 = word b src
  target : s.reg 113 = word b dst
  zero : s.reg 56 = word b z
  rows : s.reg 114 = word b u
  cols : s.reg 115 = word b v
  depth : s.reg 61 = word b h

theorem exec (codec : Codec F) (P : Ready s src dst z u v h) (hp : s.reg 20 = word b pc)
    (ha : a^h < 2^b) (hc : c^h < 2^b) (hd : h < 2^b) (hb : 1 < 2^b)
    (fit : pc+4*total a c h ≤ 2^b) :
    ∃ t n, Exec (code forward codec.symbols.length a c) s n t ∧
      n ≤ charge a c h ∧ Written codec s t pc (tape H) ∧ Ready t src dst z u v h := by
  obtain ⟨p,ep,hp',mp⟩ := powInto_exec a h 61 116 (by decide) P.depth hd
  obtain ⟨t,et,ht,mt⟩ := powInto_exec c h 61 119 (by decide)
    ((Rows.saved ep 61 rfl).trans P.depth) hd
  let w := t.put 118 (word b 1)
  have ew : Exec (start a c) s (13+8*h) w := by
    rw [show 13+8*h = 6+4*h+(6+4*h+1) by omega]
    exact .seq ep (.seq et .op)
  have pw : Grid.Parameters w src dst z u v h (c^h) :=
    ⟨(Rows.saved ew 112 rfl).trans P.source,(Rows.saved ew 113 rfl).trans P.target,
      (Rows.saved ew 56 rfl).trans P.zero,(Rows.saved ew 114 rfl).trans P.rows,
      (Rows.saved ew 115 rfl).trans P.cols,(Rows.saved ew 61 rfl).trans P.depth,rfl,ht⟩
  have hcount : w.reg 116 = word b (a^h) := (Rows.saved et 116 rfl).trans hp'
  obtain ⟨u',n,eu,hn,hw,pu⟩ := Grid.exec (call H codec ha hc hd hb) pw
    ((Rows.saved ew 20 rfl).trans hp) hcount ha hc fit
  exact ⟨u',_,.seq ew eu,Nat.add_le_add_left hn _,
    ⟨hw.fit,hw.data,fun y hy => (hw.frame y hy).trans (congrFun (mt.trans mp) y),hw.cursor⟩,
    ⟨pu.src,pu.dst,pu.zero,pu.rows,pu.cols,pu.depth⟩⟩

theorem anchor_saves (forward : Bool) (q a c : ℕ) (j : Reg)
    (hz : j = 50 ∨ j = 56 ∨ j = 61 ∨ j = 86 ∨ j = 90 ∨ j = 91 ∨ j = 92 ∨ j = 93) :
    Rows.saves j (code forward q a c) = true := by
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases forward <;> rfl

end WMI.Packed.Permute
