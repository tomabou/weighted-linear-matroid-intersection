import WMI.TensorSchurCoefficients
import WMI.TensorAugmentBridge
import WMI.PackedBroadcast

/-! Physical ABI from native Gauss inversion to the scalar Schur factor.
The factor goes above the augmented inverse AND its 2k-word working row.
The source, selected-row tape, inverse and field tables are not copied. -/
namespace WMI.TensorPrune.SchurCoeffBridge
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
open WMI.TensorPrune.GatherSetup WMI.TensorPrune.AugmentBridge
open WMI.PivotCache.FieldInit (span)
variable {F : Type} [Field F] {b q w m k : ℕ} {s : State b} {e : F ≃ Fin q}

def leftAt (w m k : ℕ) := sourceAt w k+m*k
def targetAt (q w m k : ℕ) := augmentedAt q w m k+k*(2*k)+2*k

def setup : List Op :=
  [.mov 124 163,.mov 123 239,.mov 121 162,.alu .add 143 124 124,
   .alu .mul 120 123 124,.alu .add 120 120 143,.alu .add 120 238 120,
   .alu .mul 122 124 143,.alu .add 122 122 143,.alu .add 122 121 122]

def command (e : F ≃ Fin q) : Cmd := .seq (block setup) (SchurCoefficients.command e)

def ticks (m k : ℕ) := 10+SchurCoefficients.ticks m k

theorem bound (m k : ℕ) : ticks m k≤21+37*m*k*k := by
  unfold ticks
  have := SchurCoefficients.bound m k
  omega

theorem setup_entry (A : Pointers s q w m k) :
    let t := execute setup s
    SchurCoefficients.Entry t (leftAt w m k) (augmentedAt q w m k) (targetAt q w m k) m k
      (geo q w m k).times (geo q w m k).minus ∧ t.mem=s.mem := by
  intro t
  have h143 : t.reg 143=word b (2*k) := by
    change Bin.eval .add (s.reg 163) (s.reg 163)=_
    rw [A.width,wAdd,Nat.two_mul]
  have x : t.reg 120=word b (leftAt w m k) := by
    change Bin.eval .add (s.reg 238) (Bin.eval .add
      (Bin.eval .mul (s.reg 239) (s.reg 163)) (t.reg 143))=_
    rw [A.work,A.height,A.width,h143,wMul,wAdd,wAdd]
    simp only [leftAt,sourceAt,Nat.add_comm,Nat.add_left_comm]
  have dst : t.reg 122=word b (targetAt q w m k) := by
    change Bin.eval .add (s.reg 162) (Bin.eval .add
      (Bin.eval .mul (s.reg 163) (t.reg 143)) (t.reg 143))=_
    rw [A.matrix,A.width,h143,wMul,wAdd,wAdd,targetAt,Nat.add_assoc]
  exact ⟨⟨x,A.matrix,dst,A.height,A.width,A.mul,A.sub⟩,rfl⟩

theorem room (hm : m<2^b) (hk : k<2^b) (fit : targetAt q w m k+m*k≤2^b) :
    SchurCoefficients.Room b q (leftAt w m k) (augmentedAt q w m k) (targetAt q w m k)
      m k (geo q w m k).times (geo q w m k).minus := by
  refine ⟨?_,?_,fit,hm,hk,?_,?_⟩
  all_goals
    simp only [targetAt,leftAt,augmentedAt,span,geo,WMI.PivotCache.FieldInit.times,sourceAt,
      romAt,outputAt,indexAt,pivotAt,scratchAt,Nat.two_mul,Nat.add_mul]
    omega

theorem saves (e : F ≃ Fin q) (z : Reg) (hz : z.val<120 ∨ 143<z.val) :
    Rows.saves z (command e)=true := by
  have hn (r : Reg) (hr : 120≤r.val∧r.val≤143) : z≠r := by
    intro h; subst r;omega
  simp [command,setup,Rows.saves,Rows.silent,block,
    SchurCoefficients.saves e z (by omega),hn 120 (by decide),hn 121 (by decide),
    hn 122 (by decide),hn 123 (by decide),hn 124 (by decide),hn 143 (by decide)]

omit [Field F] in
theorem raw {p : ℕ} {A : Matrix (Fin m) (Fin k) F}
    (H : SchurCoefficients.Image e s p A) : Broadcast.Raw e s p A := by
  intro i j
  simpa only [Nat.add_assoc,enc] using H i j

theorem exec (e : F ≃ Fin q) (A : Pointers s q w m k) (T : ROM e s w m k)
    (hm : m<2^b) (hk : k<2^b) (fit : targetAt q w m k+m*k≤2^b)
    (V : Matrix (Fin m) (Fin k) F) (J : Matrix (Fin k) (Fin k) F)
    (HV : SchurCoefficients.Image e s (leftAt w m k) V)
    (HJ : GaussImage.Holds e s (augmentedAt q w m k) 1 J) :
    ∃ t, Exec (command e) s (ticks m k) t ∧
      Broadcast.Raw e t (targetAt q w m k) (V*J) ∧
      t.reg 122=word b (targetAt q w m k) ∧ t.reg 123=word b m ∧ t.reg 124=word b k ∧
      Row.Frame s t (targetAt q w m k) (m*k) := by
  let u := execute setup s
  obtain ⟨U,um⟩ := setup_entry A
  change u.mem=s.mem at um
  have Tbl : SchurDot.Tables e s (geo q w m k).times (geo q w m k).minus := ⟨T.mul,T.sub⟩
  obtain ⟨t,he,fr,img⟩ := SchurCoefficients.exec e U (room hm hk fit) (Tbl.keep um) V J
    (fun i j => (congrFun um _).trans (HV i j))
    (fun i j => (congrFun um _).trans (SchurCoefficients.of_augmented HJ i j))
  refine ⟨t,.seq (block_exec _ _) he,raw img,?_,?_,?_,fun z hz => (fr z hz).trans (congrFun um _)⟩
  · exact (Rows.saved he 122 (SchurCoefficients.saves e 122 (by decide))).trans U.destination
  · exact (Rows.saved he 123 (SchurCoefficients.saves e 123 (by decide))).trans U.height
  · exact (Rows.saved he 124 (SchurCoefficients.saves e 124 (by decide))).trans U.width

theorem read_frame {u : State b} (fit : targetAt q w m k+m*k≤2^b)
    (H : Row.Frame s u (targetAt q w m k) (m*k))
    {sel : Fin k → Fin m} (T : Augment.Tape s (outputAt w m k) sel) :
    Augment.Tape u (outputAt w m k) sel := by
  intro j
  have hj := j.isLt
  have haddr : outputAt w m k+j.val<targetAt q w m k := by
    unfold targetAt augmentedAt romAt
    omega
  exact (SchurRows.read_before (by omega) haddr H).trans (T j)

theorem compiled (e : F ≃ Fin q) (A : Pointers s q w m k) (T : ROM e s w m k)
    (hm : m<2^b) (hk : k<2^b) (fit : targetAt q w m k+m*k≤2^b)
    (V : Matrix (Fin m) (Fin k) F) (J : Matrix (Fin k) (Fin k) F)
    (HV : SchurCoefficients.Image e s (leftAt w m k) V)
    (HJ : GaussImage.Holds e s (augmentedAt q w m k) 1 J)
    (pc : (command e).span<2^b) :
    ∃ t, RAM.run (compile (command e)) (ticks m k+1) (word b 0) s=some t ∧
      Broadcast.Raw e t (targetAt q w m k) (V*J) ∧
      Row.Frame s t (targetAt q w m k) (m*k) ∧
      (∀ z : Reg, z.val<120 ∨ 143<z.val → t.reg z=s.reg z) := by
  obtain ⟨t,h,img,_,_,_,fr⟩ := exec e A T hm hk fit V J HV HJ
  exact ⟨t,h.run_compile pc,img,fr,fun z hz => Rows.saved h z (saves e z hz)⟩

end WMI.TensorPrune.SchurCoeffBridge
