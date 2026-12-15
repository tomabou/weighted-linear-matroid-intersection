import WMI.PivotCrossReverseBase
import WMI.PivotCrossReverseLeft
import WMI.PivotCrossCompactCost

/-! An exact native reverse cut on the same packed rectangular arithmetic kernel. -/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Contract WMI.Packed WMI.PivotCache.PlaneFlush
variable {F : Type} [Field F] {b q rows p L valid off lease scratch dst up lp ls rp rs zp zs rowList terms out table : ℕ}
  {s : State b} {ids : ℕ → ℕ} {D : Cache F rows ((p+1)*L)} {e : F ≃ Fin q}


def extendV {r n : ℕ} (C : Cache F r n) (i j : ℕ) : F :=
  if hn : i<n then if hk : j<C.history.length then C.right ⟨j,hk⟩ ⟨i,hn⟩ else 0 else 0

theorem native_v {r n pL sL pR sR : ℕ} {C : Cache F r n}
    {hL : 0<L} {hb : L≤b}
    (V : PanelCallback.Source e C s L (Rows.parts n L) pL sL pR sR) :
    ReverseGather.VImage e s n L pR sR C.history.length hL hb (extendV C) := by
  intro i hi j hj
  let pos : Fin n := ⟨i,hi⟩
  let k : Fin C.history.length := ⟨j,hj⟩
  let bpos : Fin (Rows.parts n L) := ⟨i/L,
    (Nat.div_lt_iff_lt_mul hL).mpr (hi.trans_le (WMI.StepTranspose.Rect.cover n _ hL))⟩
  let lane : Fin b := ⟨i%L,(Nat.mod_lt _ hL).trans_le hb⟩
  have val := V.right k bpos lane (Nat.mod_lt _ hL)
  have E : (bpos.val*L+lane.val)=i := by
    change (i/L)*L+i%L=i
    rw [Nat.mul_comm (i/L) L,Nat.div_add_mod]
  rw [show Gather.rightOperand C 0 L (Rows.parts n L) lane k bpos = C.right k pos by
    unfold Gather.rightOperand Gather.packetIndex
    simp only [Matrix.of_apply,Nat.zero_add,E,dite_eq_left hi]
    rfl] at val
  simpa only [extendV,dite_eq_left hi,dite_eq_left hj] using val

def reverseCommand (e : F ≃ Fin q) (inner : Cmd) : Cmd :=
  preparedCommand e (reverseLeft q) inner

def reverseOverhead (q rows k p : ℕ) :=
  reverseLeftTicks q rows k+suffixTicks q rows k p+
    (2+PlaneRect.rectCost q rows p)+stripeCost q rows p

theorem reverseOverhead_le {q rows k p u v : ℕ}
    (hu : 0<u) (huv : u≤v) (hr : rows≤u) (hk : k≤u) (hp : p≤v) :
    reverseOverhead q rows k p+72 ≤ (316+66*q+12*q*q)*(u*v) := by
  have H := compactOverhead_le hu huv hr hk hp (q:=q)
  have eq : compactOverhead q rows k p =
      (10+IndexCopy.rectCost q rows k)+suffixTicks q rows k p+
       (2+PlaneRect.rectCost q rows p)+stripeCost q rows p := by
    unfold compactOverhead compactTicks suffixTicks
    omega
  have K : reverseLeftTicks q rows k ≤ (10+IndexCopy.rectCost q rows k)+8*rows+3*q*(rows*k) := by
    unfold reverseLeftTicks ReverseGather.ticks ReverseTerms.ticks IndexCopy.rectCost IndexCopy.lineCost
    have a := Nat.mul_le_mul_right (rows*k) (show (7:ℕ)≤11 by decide)
    nlinarith only [a]
  have a := Nat.le_mul_of_pos_right u (hu.trans_le huv)
  have a' := Nat.mul_le_mul_left 8 (hr.trans a)
  have b := Nat.mul_le_mul_left (3*q) (Nat.mul_le_mul hr (hk.trans huv))
  unfold reverseOverhead
  rw [eq] at H
  rw [show (316+66*q+12*q*q)*(u*v)=(308+63*q+12*q*q)*(u*v)+8*(u*v)+3*q*(u*v) by ring]
  omega

theorem native_reverse {N space r n before vbase vstep radix ubase bbase pL sL : ℕ}
    {α time : ℝ} {inner : Cmd} {C : Cache F r n} (R : Fin rows→Fin n)
    (D : Cache F rows ((p+1)*L)) (eqD : D=reverseD C R before off L p valid)
    (high : PanelKernel.High inner)
    (kern : ∀ v : State b, Call.Args v (word b lease)
      (rows*D.history.length+D.history.length*(p+1)) up 0 (rows*D.history.length)
        rows D.history.length (p+1) →
      ∃ w ticks ptr step, Exec inner v ticks w ∧ ((ticks+1:ℕ):ℝ)≤time*(up:ℝ)^α ∧
        Call.Product e v w (word b lease) ((N+2)^space) 0 (rows*D.history.length)
          rows D.history.length (p+1) ptr step)
    (A : Plan s rows D.history.length (p+1) L off lease scratch dst up lp ls
      (ubase+before*q) (Rows.stride r q L) (bbase+before*q) (Rows.stride r q L) rowList terms)
    (hL : 0<L) (hb : L≤b)
    (termLow : terms+D.history.length≤lease)
    (rightRoom : Slice.GatherRoom b q (ubase+before*q) terms (Rows.stride r q L) (lease+rows*D.history.length*q) off L D.history.length (p+1) id)
    (baseRoom : Slice.GatherRoom b q (bbase+before*q) rowList (Rows.stride r q L) dst off L rows (p+1) ids)
    (IR : IndexCopy.Index s rowList rows ids) (IK : IndexCopy.Index s terms D.history.length id)
    (sep : dst+rows*((p+1)*q)≤scratch) (hs : scratch+q≤lease) (fit : lease<2^b)
    (bankFit : (rows*D.history.length+D.history.length*(p+1))*q≤(N+2)^space)
    (lowRight : ∀ j<D.history.length, ubase+before*q+j*Rows.stride r q L+(p+2)*q≤lease)
    (amount : s.reg 221=word b (p*L+valid)) (amountFit : p*L+valid<2^b) (hvalid : valid≤L)
    (extraR : lease+rows*D.history.length*q+p*q+D.history.length*((p+1)*q)≤2^b)
    (extraB : dst+p*q+rows*((p+1)*q)≤2^b)
    (V : PanelCallback.Source e C s L (Rows.parts n L) pL sL vbase vstep)
    (U : ReverseU.Image e C s ubase L hL hb)
    (B : BaseTranspose e C s bbase L hL hb)
    (map : ∀ i : Fin rows, ids i.val=(R i).val)
    (interval : before*L+off+(p*L+valid)≤r)
    (port : ReversePort s vbase vstep radix)
    (vRoom : ReverseGather.Room b q n L vbase vstep radix rowList lease rows D.history.length ids)
    (coord : Slice.Coordinate s radix n L 0)
    (Aσ : StripeArgs s rows (p+1) dst out table)
    (Rσ : IndexCopy.RectRoom b q dst table table q ((p+1)*q) out (p+1) rows id id)
    (I₀ : IndexCopy.Index s table (p+1) id) (I₁ : IndexCopy.Index s table rows id)
    (table₀ : table+(p+1)≤dst) (table₁ : table+rows≤dst)
    (text : (reverseCommand e inner).span<2^b) :
    ∃ t ticks, Exec (reverseCommand e inner) s ticks t ∧
      RAM.run (compile (reverseCommand e inner)) (ticks+1) (word b 0) s=some t ∧
      ((ticks+1:ℕ):ℝ)≤time*(up:ℝ)^α+(reverseOverhead q rows D.history.length (p+1):ℕ) ∧
      StripeResult e D t out ∧ t.reg 211=s.reg 211 ∧
      (∀ a : Word b, (a.val<dst ∨ dst+rows*((p+1)*q)≤a.val) →
        (a.val<scratch ∨ scratch+q≤a.val) →
        (a.val<lease ∨ lease+(N+2)^space≤a.val) →
        (a.val<out ∨ out+(p+1)*(rows*q)≤a.val) → t.mem a=s.mem a) := by
  subst D
  let D := reverseD C R before off L p valid
  let S := shortEmbed (p:=p) (targetOrder r) before off (p*L+valid) L
  have len : D.history.length=C.history.length := (pull_length R S).trans (transposed_length C)
  have V' : ReverseGather.VImage e s n L vbase vstep D.history.length hL hb (extendV C) := by
    rw [len]
    exact native_v V
  have logical (i : Fin rows) (k : Fin D.history.length) :
      extendV C (ids i.val) k.val=D.left i k := by
    have hk : k.val<C.history.length := by rw [← len];exact k.isLt
    rw [map,extendV,dite_eq_left (R i).isLt,dite_eq_left hk]
    have eq := pull_left (C:=transposed C) R S i k
    have et := transposed_left C (R i) (Fin.cast (pull_length R S) k)
    exact (eq.trans et).symm
  have left := reverseLeft_exec A port vRoom hL hb fit IR coord V' logical
  have data := suffix_of_reverse (p:=p) U B R ids map interval
  obtain ⟨t,ticks,E,run,cost,result,keep,frame⟩ := prepared_complete high kern A hL hb termLow
    rightRoom baseRoom IR IK sep hs fit bankFit lowRight amount amountFit hvalid extraR extraB data left
    Aσ Rσ I₀ I₁ table₀ table₁ text
  refine ⟨t,ticks,E,run,?_,result,keep,frame⟩
  unfold reverseOverhead
  push_cast at cost ⊢
  linarith only [cost]

end WMI.PivotCache.CrossBlock
