import WMI.SearchTallExact

/-!
# Reusing the native 16-word numerical header on tall right-hand cuts

Here the optional fields at offsets 13, 14, 15 supply the Vᵀ stride,
dyadic depth and post-multiply buffer respectively. The low address
of the compact U slab already includes the actual target displacement.
-/
namespace WMI.Search.Gather.Tall
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {b q H k a x y src stride line table d tile buf p : ℕ} {s t u : State b}
variable {K : Type} {enc : K ≃ Fin q} {ids : ℕ → ℕ} {hb : 2^H≤b}
variable {X : Fin a → Fin k → K}
variable [Field K] {r n y₀ lease up bank steps : ℕ} {C : Cache K r n} {R : Fin a → Fin n}
variable {A : Matrix (Fin y) (Fin k) K} {Y : Matrix (Fin k) (Fin a) K}
variable {T : Config} {inner : Cmd} {α time : ℝ} {N space : ℕ}
variable {quota : ℝ}
open WMI.PivotCache.CrossBlock
variable {off before valid base upL raw vt h fee L : ℕ} {W : Numeric.Warp} {M : Meta}
variable {origin : State b}

def lift (W : Numeric.Warp) (M : Meta) (q H : ℕ) : Config :=
  ⟨W.lp,W.ls,W.rp,W.vp,M.line,W.table,W.scratch+q+2^H,W.radix,W.scratch+q,W.lease,
    W.radix+(W.radix-W.lease),W.up⟩

def store : List Op :=
  [.mov 160 212,.mov 161 223,.mov 162 215,.mov 163 224,.mov 164 226,
   .mov 165 232,.mov 166 228,.mov 167 227,.mov 168 221,.mov 169 231,
   .alu .sub 170 181 230,.alu .add 170 181 170,.mov 171 234,.mov 172 225]

def shift (q : ℕ) : List Op :=
  [.mov 212 216,.mov 215 217,.mov 216 218,.mov 217 176,.mov 218 181,
   .mov 219 170,.mov 222 177,.mov 226 233,.lit 220 q,
   .alu .mul 213 221 85,.alu .mul 213 213 220,.alu .add 213 230 213,
   .alu .add 220 231 220,.alu .add 214 220 227]

structure Stash (s : State b) (W : Numeric.Warp) (M : Meta) (a y p L : ℕ) : Prop where
  zp : s.reg 160=word b W.zp
  line : s.reg 161=word b M.line
  zs : s.reg 162=word b W.rs
  rows : s.reg 163=word b a
  count : s.reg 164=word b p
  dst : s.reg 165=word b W.dst
  off : s.reg 166=word b W.off
  lanes : s.reg 167=word b L
  tail : s.reg 168=word b y
  scratch : s.reg 169=word b W.scratch
  corr : s.reg 170=word b (W.radix+(W.radix-W.lease))
  out : s.reg 171=word b W.out
  table : s.reg 172=word b W.table

theorem Stash.stable (S : Stash s W M a y p L) (fr : Hold s t) :
    Stash t W M a y p L := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := S
  constructor <;> rwa [fr _ (by decide)]

theorem prepare (A : Numeric.Pins s M W a k p (2^H) y ids) (depth : W.vs=H)
    (fit : W.radix<2^b) (lo : W.lease≤W.radix) :
    let t := execute (store++shift q) s
    Regs (lift W M q H) q a k y H t ∧ Stash t W M a y p (2^H) ∧
      t.mem=s.mem ∧ t.reg 211=s.reg 211 := by
  have B := A.plan
  have depth' := A.rev.stride.trans (congrArg (word b) depth)
  have sum : Bin.eval .add (s.reg 181) (Bin.eval .sub (s.reg 181) (s.reg 230))=word b (W.radix+(W.radix-W.lease)) := by
    rw [A.rev.coordinates,B.lease,wSub fit lo,wAdd]
  have start : Bin.eval .add (s.reg 231) (word b q)=word b (W.scratch+q) := by rw [B.scratch,wAdd]
  refine ⟨⟨B.left,B.leftStride,A.rev.coordinates,sum,A.tail,B.scale,B.lease,
    A.plan.right,A.rev.input,B.rowList,B.termList,?_,?_,start,B.lanes,depth',B.rows,B.history⟩,
    ⟨B.base,B.rowList,B.baseStride,B.rows,B.packets,B.dest,B.shift,B.lanes,A.tail,B.scratch,
      sum,A.stripe.dest,B.termList⟩,rfl,rfl⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 231) (word b q)) (s.reg 227)=_
    rw [start,B.lanes,wAdd];rfl
  · change Bin.eval .add (s.reg 230)
      (Bin.eval .mul (Bin.eval .mul (s.reg 221) (s.reg 85)) (word b q))=_
    rw [B.lease,A.tail,B.history,wMul,wMul,wAdd];rfl

def pullBase (q : ℕ) : List Op :=
  [.lit 193 q,.lit 186 1,.mov 183 166,.alu .sub 184 167 166,.mov 203 164,
   .mov 199 160,.mov 200 161,.mov 201 162,.mov 202 163,.mov 205 165,.mov 210 168]

theorem Stash.load (A : Stash s W M a y p L) (hL : L≤b) (lt : W.off<L) :
    let t := execute (pullBase q) s
    Slice.GatherArgs t q W.zp M.line W.rs W.dst W.off L a p ∧ t.reg 210=word b y ∧
      Stash t W M a y p L ∧ t.reg 211=s.reg 211 := by
  refine ⟨⟨A.zp,A.line,A.zs,A.rows,A.count,A.dst,rfl,rfl,A.off,?_⟩,A.tail,
    ⟨A.zp,A.line,A.zs,A.rows,A.count,A.dst,A.off,A.lanes,A.tail,A.scratch,A.corr,A.out,A.table⟩,rfl⟩
  change Bin.eval .sub (s.reg 167) (s.reg 166)=_
  rw [A.lanes,A.off,wSub (hL.trans_lt Nat.lt_two_pow_self) lt.le]

def addSetup (q : ℕ) : List Op :=
  [.mov 140 165,.mov 141 170,.lit 142 q,.alu .mul 142 164 142,.mov 143 142,
   .mov 144 163,.mov 145 164,.mov 146 169,.lit 147 1,
   .mov 232 165,.mov 234 171,.mov 235 172,.mov 224 163,.mov 226 164]

theorem Stash.add (A : Stash s W M a y p L) :
    let t := execute (addSetup q) s
    PlaneRect.Registers t W.dst (W.radix+(W.radix-W.lease)) W.scratch a p (p*q) (p*q) ∧
      StripeArgs t a p W.dst W.out W.table ∧ t.reg 211=s.reg 211 := by
  have step : Bin.eval .mul (s.reg 164) (word b q)=word b (p*q) := by rw [A.count,wMul]
  exact ⟨⟨A.dst,A.corr,step,step,A.rows,A.count,A.scratch,rfl⟩,
    ⟨A.dst,A.out,A.table,A.rows,A.count⟩,rfl⟩

end WMI.Search.Gather.Tall
