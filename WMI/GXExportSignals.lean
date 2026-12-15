import WMI.GXExportSafe

/-! # Initialization of the transposition and dense-lane headers -/
namespace WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

def extentE := Form.size + Form.rank + (5 : Form.Expr)
def amountE (q : ℕ) := (extentE*extentE*extentE)*Form.Expr.lit (2*q+2)
def schedule (q : ℕ) : Form.Script :=
  [(70,Form.arena q),(71,Form.arena q+amountE q),
   (72,Form.arena q+amountE q+amountE q),
   (73,Form.support q false),(74,Form.support q true),
   (75,Form.pitch q false),(76,Form.pitch q true),(77,Form.Expr.lit q)]

theorem script (q : ℕ) : Form.valid (schedule q)=true := by rw [←Form.fast_ok];rfl

def setup : List Op :=
  [.lit 48 1,.load 78 48,.lit 49 2,.alu .add 78 78 49,.alu .mul 78 78 78,
   .alu .mul 78 78 78,.alu .mul 78 78 78,.alu .add 48 78 48,.load 48 48,
   .lit 49 21,.alu .add 49 48 49,.load 79 49,
   .lit 49 24,.alu .add 49 48 49,.load 80 49]

structure Pins (P : Engines e η g h) (r n H : ℕ) (s : State b) : Prop where
  gather : s.reg 70=word b (plan P r n b).base
  transposed : s.reg 71=word b (middle P r n b)
  work : s.reg 72=word b (tile P r n b)
  left : s.reg 73=word b ((plan P r n b).support false)
  right : s.reg 74=word b ((plan P r n b).support true)
  pitch₀ : s.reg 75=word b (Rows.stride (n+r) q b)
  pitch₁ : s.reg 76=word b (Rows.stride r q b)
  field : s.reg 77=word b q
  map : s.reg 78=word b (ptr 8 n)
  lanes : s.reg 79=word b (2^H)
  depth : s.reg 80=word b H
  rank : s.reg 102=word b r
  count : s.reg 140=word b (n+r)
  bits : s.reg 136=word b b
  index : ∀ side : Bool, s.reg (if side then 233 else 232)=word b (SlotsInit.index side r n)

theorem setup_base (I : Present P Z B s H hb) :
    (execute setup s).reg 78=word b (ptr 8 n) := by
  let a := Bin.eval .add (s.mem (word b 1)) (word b 2)
  let c := Bin.eval .mul a a
  let d := Bin.eval .mul c c
  change Bin.eval .mul d d=_
  unfold d c a
  rw [I.cols,wAdd,wMul,wMul,wMul]
  unfold ptr
  congr 1
  ring

theorem gather_ready (I : Present P Z B s H hb) (key : Z.keys=ptr 8 n)
    (hd : Form.Header t r (n+r) (space P r n) (keybase r n) (First.layout r n).wt
      (Atlas.sources r n) k)
    (res : Form.Written s t (schedule q)
      (Form.env r (n+r) b (space P r n) (keybase r n) (First.layout r n).wt (Atlas.sources r n))) :
    Pins P r n H (execute setup t) := by
  have addr : (execute setup t).reg 78=word b (ptr 8 n) :=
    setup_base (keep_below I (fun j _ => congrFun res.mem j))
  have load : t.mem (Bin.eval .add ((execute setup t).reg 78) (word b 1))=
      word b (Z.data false).headerAddr := by
    rw [addr,wAdd,res.mem,←key];exact (I.keys false).2
  have amt : (amountE q).eval
      (Form.env r (n+r) b (space P r n) (keybase r n) (First.layout r n).wt (Atlas.sources r n)) =
      pad r n q := by
    change scale r n * scale r n * scale r n * (2*q+2) = _
    unfold pad
    rw [pow_succ,sq]
  refine ⟨res.get 0 _ _ rfl,?_,?_,res.get 3 _ _ rfl,res.get 4 _ _ rfl,res.get 5 _ _ rfl,
    res.get 6 _ _ rfl,res.get 7 _ _ rfl,addr,?_,?_,hd.args .rank,hd.args .labels,
    hd.args .bits,?_⟩
  · let ρ := Form.env r (n+r) b (space P r n) (keybase r n) (First.layout r n).wt (Atlas.sources r n)
    have eq : (Form.arena q).eval ρ+(amountE q).eval ρ=middle P r n b :=
      congrArg ((plan P r n b).base+·) amt
    exact (res.get 1 _ _ rfl).trans (congrArg (word b) eq)
  · have eq := congrArg (fun v => (plan P r n b).base+v+v) amt
    exact (res.get 2 _ _ rfl).trans (congrArg (word b) eq)
  · change t.mem (Bin.eval .add (t.mem (Bin.eval .add ((execute setup t).reg 78)
      (word b 1))) (word b 21))=_
    rw [load,wAdd,res.mem];exact (I.one false).append.laneWord
  · change t.mem (Bin.eval .add (t.mem (Bin.eval .add ((execute setup t).reg 78)
      (word b 1))) (word b 24))=_
    rw [load,wAdd,res.mem];exact (I.one false).refresh.depth
  · intro side;cases side
    · exact hd.args .left
    · exact hd.args .right

end WMI.PivotCache.Rebase.Register.Export
