import WMI.CostReducedExportGrid
import WMI.TwinDualPlace
import WMI.CostReducedBankView

/-! Native launch of the canonical row-major export from the resident
dyadic-width-one cache. The source base is the archived physical
dictionary anchor, not an address inferred from the logical permutation. -/
namespace WMI.Cost.WideOuter.Reduced.ExportGrid
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.PivotCache
open WMI.PivotCache.TwinDual.PlaceFixed
open ExportLane
noncomputable section

variable {F : Type} [Field F] {b q r k g h : ℕ} {s : State b}
variable {e : F ≃ Fin q} {C : Cache F r (Seed.cols r k)}
variable {P : Fin (Seed.cols r k) ≃ Fin (Seed.cols r k)} {hb : 1≤b} {x : Bool}

def savedDest (x : Bool) : List Op := [.mov 184 (if x then 96 else 95)]
def start (q : ℕ) (x : Bool) : List Op :=
  [.lit 180 0,.mov 181 92,.lit 182 0,.mov 183 91,.lit 185 q,.alu .mul 185 185 91,
    .mov 186 91,.lit 187 1,.mov 230 212,.lit 99 (if x then 29 else 4),.alu .add 99 90 99] ++
    (if x then [.alu .add 99 99 91] else [])
def fromBank (q g : ℕ) (x : Bool) :=
  Cmd.seq (block (Seed.start ++ savedDest x)) (.seq (block (Bank.restore g))
    (.seq (block (Bank.position 8)) (.seq (block (start q x)) (grid q))))
def launchTicks (g : ℕ) (x : Bool) := 25+((g+32)+(14+(if x then 12 else 11)))
def fee (q g r k : ℕ) (x : Bool) := 25+((g+32)+(14+((if x then 12 else 11)+(((16+7*q)*Seed.cols r k+8)*r+1))))

theorem export_exec (H : Bank.Suspended e (CrossBlock.permute P C) s (Nat.zero_lt_succ 0) hb g k)
    (M : Position.Image s (lowMap r k x) P) (h₀ : s.mem (word b 0)=word b r) (h₁ : Bank.Header s k)
    (Room : Seed.limit r k≤lowMap r k x) (upper : Seed.limit r k≤Bank.ptr g k)
    (count : r<2^b ∧ Seed.cols r k<2^b) :
    ∃ t, Exec (fromBank q g x) s (fee q g r k x) t ∧
      Written e C s t (Bank.src x r k) (r*Seed.cols r k) := by
  let v := execute (Seed.start ++ savedDest x) s
  have seed := seed_cursor h₀ h₁
  have dst : v.reg 184=word b (Bank.src x r k) := by
    unfold v
    rw [execute_append]
    cases x
    · change (execute Seed.start s).reg 95=_
      simpa only [Bank.src,Bool.false_eq_true,ite_false,Seed.loc,Nat.zero_mul,Nat.add_zero] using seed.lhs
    · change (execute Seed.start s).reg 96=_
      simpa only [Bank.src,ite_true,Seed.loc,Nat.zero_mul,Nat.add_zero] using seed.rhs
  have W : v.mem=s.mem := by cases x <;> rfl
  have row : v.reg 92=word b r := by cases x <;> exact seed.rows
  have col : v.reg 91=word b (Seed.cols r k) := by cases x <;> exact seed.width
  have Hv := H.frame (t:=v) (fun j _ _=>congrFun W j)
  have head : Bank.Header v k := (congrFun W _).trans h₁
  obtain ⟨w,E,Umem,Z,keep⟩ := Bank.resume Hv head
  have row' := (keep 92 (by decide) (by decide) (by decide) (by decide) (by decide)).trans row
  have col' := (keep 91 (by decide) (by decide) (by decide) (by decide) (by decide)).trans col
  have dst' := (keep 184 (by decide) (by decide) (by decide) (by decide) (by decide)).trans dst
  let y := execute (Bank.position 8) w
  obtain ⟨pos,ymem,kk⟩ := Bank.position_exec 8 ((congrFun Umem _).trans head)
  let a := execute (start q x) y
  have base : y.reg 212=word b (bankAddr (Bank.raw g k) q r (Seed.cols r k)) :=
    (kk 212 (by decide) (by decide) (by decide) (by decide)).trans Z.ready.packed.anchors.dest
  have put : y.reg 184=word b (Bank.src x r k) :=
    (kk 184 (by decide) (by decide) (by decide) (by decide)).trans dst'
  have rnum : y.reg 92=word b r :=
    (kk 92 (by decide) (by decide) (by decide) (by decide)).trans row'
  have cnum : y.reg 91=word b (Seed.cols r k) :=
    (kk 91 (by decide) (by decide) (by decide) (by decide)).trans col'
  have room : Bank.src x r k+r*Seed.cols r k≤Seed.limit r k := by
    unfold Bank.src Seed.limit Seed.second
    cases x <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have A : Cursor a (lowMap r k x) (Bank.raw g k) (Bank.src x r k) r (Seed.cols r k) q 0 0 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · cases x <;> rfl
    · cases x <;> exact rnum
    · cases x <;> rfl
    · cases x <;> exact cnum
    · simp only [Nat.zero_mul,Nat.add_zero]
      cases x <;> exact put
    · cases x <;> change Bin.eval .mul (word b q) (y.reg 91)=_ <;> rw [cnum,wMul,Nat.mul_comm]
    · cases x <;> exact cnum
    · cases x <;> rfl
    · simp only [rowAddr,Nat.zero_mul,Nat.add_zero]
      cases x <;> exact base
    · have K : y.reg 90=word b (lowKeys k) := pos.2
      cases x
      · change Bin.eval .add (y.reg 90) (word b 4)=_
        rw [K,wAdd];simp [lowMap]
      · change Bin.eval .add (Bin.eval .add (y.reg 90) (word b 29)) (y.reg 91)=_
        rw [K,cnum,wAdd,wAdd]
        unfold lowMap
        simp only [ite_true]
        congr 1;omega
  have aa : a.mem=s.mem := by
    have eq : a.mem=y.mem := by cases x <;> rfl
    exact eq.trans (ymem.trans (Umem.trans W))
  have bits : 0<b := Nat.lt_of_lt_of_le (by decide : 0<1) hb
  have bl : Bank.ptr g k≤bankAddr (Bank.raw g k) q r (Seed.cols r k) := by
    unfold bankAddr Start.address Start.right Mirror.head Bank.raw
    omega
  have Ready' : Ready e s C P (lowMap r k x) (Bank.raw g k) (Bank.src x r k) bits :=
    ⟨room.trans Room,M,room.trans (upper.trans bl),fun i j=>(canonical H i j).1,
      fun i j=>(canonical H i j).2,count⟩
  obtain ⟨t,R,post⟩ := all Ready' A ⟨fun z _=>congrFun aa z,fun _ _ hh=>False.elim (by omega)⟩ (Nat.zero_add _)
  have S : Exec (block (start q x)) y (if x then 12 else 11) a := by cases x <;> exact block_exec _ _
  refine ⟨t,?_,post⟩
  have position : Exec (block (Bank.position 8)) w 14 y := by
    rw [←(show (Bank.position 8).length=14 from by decide)]
    exact block_exec _ _
  exact .seq (block_exec _ _) (.seq E (.seq position (.seq S R)))

end
end WMI.Cost.WideOuter.Reduced.ExportGrid
