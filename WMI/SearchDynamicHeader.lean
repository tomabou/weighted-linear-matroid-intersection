import WMI.SearchDynamicShape

/-! Execute the address formula on genuine resident dimensions. The program
may be used before and after classification; the latter variant deliberately
never writes the classifier's output registers. -/
namespace WMI.Search.Build.Rebase.DynamicLayout
open WMI.RAM WMI.Cost WMI.Search WMI.Packed.Rows WMI.Packed.Walk
open WMI.GX.Net.Lane WMI.PivotCache.Seed
variable {b r n base H h : ℕ} {s : State b}

def extentBase : List Op :=
  [.alu .add 203 130 136,.lit 202 2,.alu .add 203 203 202]
def panelGeom (g : ℕ) : Cmd := .seq (block extentBase)
  (.seq (block (AspectGate.power g)) (.seq (.op (.mov 139 185))
    (.seq (block (AspectGate.power (g+3))) (.op (.mov 140 185)))))

def scalars : List Op :=
  [.lit 180 110,.alu .mul 150 180 130,.alu .add 181 130 131,.alu .mul 181 181 135,
   .alu .add 150 150 181,
   .lit 180 2,.alu .add 181 130 136,.alu .mul 181 180 181,.alu .add 184 135 201,
   .alu .mul 184 130 184,.alu .add 181 181 184,.alu .mul 181 180 181,
   .lit 184 105,.alu .add 151 184 181,
   .alu .mul 152 151 39,.alu .add 152 150 152,.lit 184 200,.alu .add 152 152 184,
   .lit 180 32,.alu .mul 153 180 130,.alu .add 153 153 201,.alu .mul 153 153 39,
   .lit 180 6,.alu .mul 154 180 39,.lit 181 5,.alu .sub 154 154 181]

def addresses : List Op :=
  [.lit 180 8,.alu .mul 155 180 154,.lit 181 16,.alu .add 155 155 181,
   .alu .mul 156 130 180,.lit 181 12,.alu .mul 180 181 153,.alu .add 156 180 156,
   .lit 181 4,.alu .mul 180 181 130,.alu .mul 180 180 136,.alu .add 156 156 180,
   .alu .add 180 140 140,.alu .add 156 156 180,.lit 181 2,.alu .add 156 156 181,
   .alu .add 157 154 201,.alu .mul 157 157 156,.alu .add 157 155 157,
   .alu .add 157 152 157,.alu .add 180 153 153,.alu .add 157 157 180,
   .lit 181 8,.alu .add 157 157 181,
   .alu .mul 158 157 170,.alu .add 158 133 158]

def postlude : List Op := [.alu .add 36 158 152,.alu .add 36 36 155,.mov 37 156]
def prelude : List Op := [.mov 220 158,.alu .add 222 158 150,.mov 223 151]

def geo (g : ℕ) : Cmd := .seq shape (.seq (panelGeom g) (.seq (block scalars) (block addresses)))
def pre (g : ℕ) : Cmd := .seq (geo g) (block prelude)
def post (g : ℕ) : Cmd := .seq (geo g) (block postlude)

def geoTicks (r b g : ℕ) := shapeTicks r b + 2*g + 62

structure Scalars (s : State b) (r C : ℕ) : Prop where
  one : s.reg 201=word b 1
  width : s.reg 130=word b C
  bits : s.reg 136=word b b
  delta : s.reg 150=word b (headerDelta r C)
  interval : s.reg 151=word b (headerStride r C b)
  count : s.reg 152=word b (count r C b)
  mass : s.reg 153=word b (mass r C)
  span : s.reg 154=word b (Build.span (Cuts.height r))

structure Geometry (s : State b) (r C N g base h : ℕ) : Prop extends Scalars s r C where
  dist : s.reg 155=word b (dist r)
  step : s.reg 156=word b (step r C b N g)
  stride : s.reg 157=word b (stride r C b N g)
  lo : s.reg 158=word b (base+DynamicLayout.stride r C b N g*h)

private theorem encode_add (x y : ℕ) : Bin.eval .add (word b x) (word b y)=word b (x+y) := wAdd _ _
private theorem encode_mul (x y : ℕ) : Bin.eval .mul (word b x) (word b y)=word b (x*y) := wMul _ _

theorem scalars_exact (W : Shape s r n base H) (one : s.reg 201=word b 1)
    (fit : 6*Cuts.total r<2^b) :
    Scalars (execute scalars s) r (cols r n) := by
  refine ⟨one,W.keys,W.bits,?_,?_,?_,?_,?_⟩
  · change Bin.eval .add (Bin.eval .mul (word b 110) (s.reg 130))
      (Bin.eval .mul (Bin.eval .add (s.reg 130) (s.reg 131)) (s.reg 135))=_
    simp only [W.keys,W.rows,W.planes,encode_add,encode_mul,headerDelta]
  · change Bin.eval .add (word b 105) (Bin.eval .mul (word b 2)
      (Bin.eval .add (Bin.eval .mul (word b 2) (Bin.eval .add (s.reg 130) (s.reg 136)))
        (Bin.eval .mul (s.reg 130) (Bin.eval .add (s.reg 135) (s.reg 201)))))=_
    simp only [W.keys,W.bits,W.planes,one,encode_add,encode_mul,headerStride]
  · unfold count
    let t := execute scalars s
    have h₀ : t.reg 150=word b (headerDelta r (cols r n)) := by
      change Bin.eval .add (Bin.eval .mul (word b 110) (s.reg 130))
        (Bin.eval .mul (Bin.eval .add (s.reg 130) (s.reg 131)) (s.reg 135))=_
      simp only [W.keys,W.rows,W.planes,encode_add,encode_mul,headerDelta]
    have h₁ : t.reg 151=word b (headerStride r (cols r n) b) := by
      change Bin.eval .add (word b 105) (Bin.eval .mul (word b 2)
        (Bin.eval .add (Bin.eval .mul (word b 2) (Bin.eval .add (s.reg 130) (s.reg 136)))
          (Bin.eval .mul (s.reg 130) (Bin.eval .add (s.reg 135) (s.reg 201)))))=_
      simp only [W.keys,W.bits,W.planes,one,encode_add,encode_mul,headerStride]
    change Bin.eval .add (Bin.eval .add (t.reg 150) (Bin.eval .mul (t.reg 151) (s.reg 39))) (word b 200)=_
    rw [h₀,h₁,W.total,encode_mul,encode_add,encode_add]
  · change Bin.eval .mul (Bin.eval .add (Bin.eval .mul (word b 32) (s.reg 130)) (s.reg 201)) (s.reg 39)=_
    simp only [W.keys,W.total,one,encode_add,encode_mul,mass]
  · change Bin.eval .sub (Bin.eval .mul (word b 6) (s.reg 39)) (word b 5)=_
    rw [W.total,encode_mul,wSub fit (by have : 0<Cuts.total r:=Nat.two_pow_pos _;omega)]
    rfl

theorem addresses_exact {C N g : ℕ} (S : Scalars s r C)
    (ext : s.reg 140=word b (PanelLease.extent N g))
    (loc : s.reg 133=word b base) (cap : s.reg 170=word b h) :
    Geometry (execute addresses s) r C N g base h := by
  let t := execute addresses s
  have D : t.reg 155=word b (dist r) := by
    change Bin.eval .add (Bin.eval .mul (word b 8) (s.reg 154)) (word b 16)=_
    rw [S.span,encode_mul,encode_add,dist]
  have T : t.reg 156=word b (step r C b N g) := by
    change Bin.eval .add (Bin.eval .add
      (Bin.eval .add (Bin.eval .add (Bin.eval .mul (word b 12) (s.reg 153))
        (Bin.eval .mul (s.reg 130) (word b 8)))
        (Bin.eval .mul (Bin.eval .mul (word b 4) (s.reg 130)) (s.reg 136)))
      (Bin.eval .add (s.reg 140) (s.reg 140))) (word b 2)=_
    simp only [S.mass,S.width,S.bits,ext,encode_add,encode_mul,step,offset]
    congr 1
    rw [Nat.mul_comm C 8,Nat.two_mul]
  have P : t.reg 157=word b (stride r C b N g) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (s.reg 152)
       (Bin.eval .add (t.reg 155) (Bin.eval .mul (Bin.eval .add (s.reg 154) (s.reg 201)) (t.reg 156))))
       (Bin.eval .add (s.reg 153) (s.reg 153))) (word b 8)=_
    simp only [D,T,S.span,S.one,S.count,S.mass,encode_add,encode_mul,stride,extent,Nat.two_mul,Nat.add_assoc]
  refine ⟨⟨S.one,S.width,S.bits,S.delta,S.interval,S.count,S.mass,S.span⟩,D,T,P,?_⟩
  change Bin.eval .add (s.reg 133) (Bin.eval .mul (t.reg 157) (s.reg 170))=_
  rw [loc,cap,P,encode_mul,encode_add]

theorem panel_exact {g C : ℕ} (width : s.reg 130=word b C)
    (bits : s.reg 136=word b b) :
    ∃ t, Exec (panelGeom g) s (2*g+10) t ∧ t.reg 139=word b (PanelLease.slab (C+b) g) ∧
      t.reg 140=word b (PanelLease.extent (C+b) g) ∧ t.mem=s.mem := by
  let v := execute extentBase s
  let u := execute (AspectGate.power g) v
  let w := u.put 139 (u.reg 185)
  let x := execute (AspectGate.power (g+3)) w
  let t := x.put 140 (x.reg 185)
  have V : v.reg 203=word b (C+b+2) := by
    change Bin.eval .add (Bin.eval .add (s.reg 130) (s.reg 136)) (word b 2)=_
    rw [width,bits,encode_add,encode_add]
  have W : w.reg 203=word b (C+b+2) := (AspectGate.power_frame _ (by decide)).trans V
  have AA : t.reg 139=word b (PanelLease.slab (C+b) g) :=
    (AspectGate.power_frame _ (by decide)).trans (AspectGate.power_exact _ V)
  have BB : t.reg 140=word b (PanelLease.extent (C+b) g) := AspectGate.power_exact _ W
  have p₁ := block_exec (AspectGate.power g) v
  have p₂ := block_exec (AspectGate.power (g+3)) w
  rw [AspectGate.power_length] at p₁ p₂
  refine ⟨t,?_,AA,BB,(AspectGate.power_mem _).trans (AspectGate.power_mem _)⟩
  rw [show 2*g+10=3+((g+1)+(1+((g+3+1)+1))) by omega]
  exact .seq (block_exec _ _) (.seq p₁ (.seq .op (.seq p₂ .op)))

theorem panel_saved (g : ℕ) (x : Reg) (a : x≠203) (b : x≠202) (c : x≠185)
    (d : x≠139) (e : x≠140) :
    saves x (panelGeom g)=true := by
  simp [panelGeom,extentBase,block,saves,silent,power_saved _ c,a,b,d,e]

end WMI.Search.Build.Rebase.DynamicLayout

