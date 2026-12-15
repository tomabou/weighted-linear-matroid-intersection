import WMI.PackedTileRoom
import WMI.PackedTileInvariant

/-! One real clipped tile issue: live coordinate registers → operand
addresses → native gather/product/accumulate. The whole lease and the
current result slice are the only writable intervals. -/
namespace WMI.Packed.Tile
open WMI.RAM WMI.PivotCache
variable {F : Type} [Field F] {b q p k w U V C tmp tile lease i j h a d c u : ℕ}
variable {s t : State b} {enc : F ≃ Fin q} {inner : Cmd} {α time : ℝ}

def issue (e : F ≃ Fin q) (inner : Cmd) : Cmd :=
  .seq (block (bind q)) (accumulateCode e inner)

def innerBank (a d c : ℕ) := a*d+d*c

def LocalFamily (e : F ≃ Fin q) (inner : Cmd) (b u tile lease : ℕ) (α time : ℝ) :=
  ∀ {a d c : ℕ} {s : State b}, a≤u → d≤Nat.sqrt (u-1)+1 → c≤u →
    Call.Args s (word b tile) (innerBank a d c) u 0 (a*d) a d c →
    ∃ t n ptr step, Exec inner s n t ∧ ((n+1:ℕ):ℝ)≤time*(u:ℝ)^α ∧
      Call.Product e s t (word b tile) lease 0 (a*d) a d c ptr step

theorem bind_saves {z : Reg} (hz : 214≤z.val) (a : z≠230) (b' : z≠231)
    (c' : z≠232) (d' : z≠233) (e' : z≠255) : Rows.saves z (block (bind q))=true := by
  have ne (i : Reg) (hi : i.val<214) : z≠i := by rintro rfl;omega
  simp [bind,block,Rows.saves,Rows.silent,a,b',c',d',e',
    ne 90 (by decide),ne 91 (by decide),ne 140 (by decide),ne 142 (by decide),ne 144 (by decide),
    ne 145 (by decide),ne 146 (by decide),ne 147 (by decide),ne 120 (by decide),ne 124 (by decide),
    ne 125 (by decide),ne 50 (by decide),ne 127 (by decide),ne 128 (by decide),ne 129 (by decide)]

theorem issue_saves (high : PanelKernel.High inner) {z : Reg} (hz : 214≤z.val)
    (a : z≠230) (b' : z≠231) (c' : z≠232) (d' : z≠233) (e' : z≠255) (f' : z≠254) :
    Rows.saves z (issue enc inner)=true :=
  (Bool.and_eq_true _ _).mpr ⟨bind_saves hz a b' c' d' e',
    accumulate_saves (e:=enc) high z (by omega) f'⟩

def Kept (s t : State b) := ∀ z : Reg, (214≤z.val ∧ z.val≤228 ∨ 240≤z.val ∧ z.val≤248) →
  t.reg z=s.reg z

def Foot (s t : State b) (i j a c w q C tmp tile lease : ℕ) :=
  ∀ z : Word b,
    (∀ x<a, z.val<dest C i j w q+x*(w*q) ∨ dest C i j w q+x*(w*q)+c*q≤z.val) →
    (z.val<tmp ∨ tmp+q≤z.val) →
    (z.val<tile ∨ tile+lease≤z.val) → t.mem z=s.mem z

theorem issue_exec (high : PanelKernel.High inner) (family : LocalFamily enc inner b u tile lease α time)
    (st : Static s p k w U V C tmp tile) (curr : Current s i j h a d c u)
    (R : WholeRoom b q p k w U V C tmp tile lease)
    (geom : Slice p k w i j h a d c) (ua : a≤u) (uc : c≤u) (ud : d≤depth u) (hu : 0<u)
    (kd : d*q<2^b) (wc : c*q<2^b)
    (text : (accumulateCode enc inner).span<2^b) :
    ∃ t n, Exec (issue enc inner) s n t ∧
      ((n+1:ℕ):ℝ) ≤ time*(u:ℝ)^α + (28+inputTicks q a d c+2+PlaneRect.rectCost q a c:ℕ) ∧
      Kept s t ∧ Foot s t i j a c w q C tmp tile lease ∧
      (∀ (l : Fin b) (A : Matrix (Fin a) (Fin d) F) (B : Matrix (Fin d) (Fin c) F)
        (D : Matrix (Fin a) (Fin c) F),
        Call.RowsAt enc s l (lhs U i h k q) (k*q) A →
        Call.RowsAt enc s l (rhs V h j w q) (w*q) B →
        Call.RowsAt enc s l (dest C i j w q) (w*q) D →
        Call.RowsAt enc t l (dest C i j w q) (w*q) (D+A*B)) := by
  let v := execute (bind q) s
  have offEq : (word b tile).val=tile := word_exact (by have := R.space;omega)
  obtain ⟨A,P,D⟩ := bind_args st curr (q:=q)
  have Q := room_for_slice R geom kd wc
  have slice := thin hu ua ud uc
  have loX : (0+a*d)*q≤lease := by
    rw [Nat.zero_add]
    exact (Nat.mul_le_mul_right q (Nat.le_add_right _ _)).trans Q.tileFit
  have loY : (a*d+d*c)*q≤lease := Q.tileFit
  have rwX : (word b tile).val+0*q=tile := by rw [offEq,Nat.zero_mul,Nat.add_zero]
  have rwY : (word b tile).val+a*d*q=tile+a*d*q := by rw [offEq]
  have wfit : c*q≤w*q := Nat.mul_le_mul_right _ (by have := geom.cols;omega)
  have fitQ : tmp+q≤(word b tile).val := by rw [offEq];exact R.padding
  obtain ⟨t,n,E,_,bound,output,fr⟩ := accumulate_exec A P
    (by rw [rwX];exact Q.left) (by rw [rwY];exact Q.right)
    (by rw [rwX,rwY];exact Q.apart) loX loY D wfit Q.accum fitQ
    (fun st A => family slice.1 slice.2.1 slice.2.2 A) text
  have go : Exec (issue enc inner) s (28+n) t := .seq (block_exec _ _) E
  refine ⟨t,28+n,go,?_,?_,?_,?_⟩
  · push_cast at bound ⊢
    linarith
  · intro z hz
    exact Rows.saved go z (issue_saves high (by omega)
      (by rintro rfl;omega) (by rintro rfl;omega) (by rintro rfl;omega) (by rintro rfl;omega)
      (by rintro rfl;omega) (by rintro rfl;omega))
  · intro z h0 h1 h2
    exact fr z h0 h1 (by rwa [offEq])
  · intro l A B D a b c
    exact output l A B D a b c

end WMI.Packed.Tile
