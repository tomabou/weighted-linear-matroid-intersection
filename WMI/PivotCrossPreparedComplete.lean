import WMI.PivotCrossPrepared
import WMI.PivotCrossCaller

/-! # A complete numerical terminal cut with compact source storage -/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Contract WMI.Packed WMI.PivotCache.PlaneFlush
variable {F : Type} [Field F] {b q rows p L valid off lease scratch dst up lp ls rp rs zp zs rowList terms out table : ℕ}
  {s : State b} {ids : ℕ → ℕ} {D : Cache F rows ((p+1)*L)} {e : F ≃ Fin q}

def preparedCommand (e : F ≃ Fin q) (left inner : Cmd) : Cmd :=
  .seq (preparedCode e left) (.seq (.seq inner (afterProduct e)) (stripeOutput q))

theorem prepared_complete {N space : ℕ} {α time : ℝ} {left inner : Cmd} {leftTicks : ℕ}
    {RF : Fin D.history.length → ℕ → F} {BF : Fin rows → ℕ → F}
    (high : PanelKernel.High inner)
    (kern : ∀ v : State b, Call.Args v (word b lease)
      (rows*D.history.length+D.history.length*(p+1)) up 0 (rows*D.history.length)
        rows D.history.length (p+1) →
      ∃ w ticks ptr step, Exec inner v ticks w ∧ ((ticks+1:ℕ):ℝ)≤time*(up:ℝ)^α ∧
        Call.Product e v w (word b lease) ((N+2)^space) 0 (rows*D.history.length)
          rows D.history.length (p+1) ptr step)
    (A : Plan s rows D.history.length (p+1) L off lease scratch dst up lp ls rp rs zp zs rowList terms)
    (hL : 0<L) (hb : L≤b)
    (termLow : terms+D.history.length≤lease)
    (rightRoom : Slice.GatherRoom b q rp terms rs (lease+rows*D.history.length*q) off L D.history.length (p+1) id)
    (baseRoom : Slice.GatherRoom b q zp rowList zs dst off L rows (p+1) ids)
    (IR : IndexCopy.Index s rowList rows ids) (IK : IndexCopy.Index s terms D.history.length id)
    (sep : dst+rows*((p+1)*q)≤scratch) (hs : scratch+q≤lease) (fit : lease<2^b)
    (bankFit : (rows*D.history.length+D.history.length*(p+1))*q≤(N+2)^space)
    (lowRight : ∀ j<D.history.length, rp+j*rs+(p+2)*q≤lease)
    (amount : s.reg 221=word b (p*L+valid)) (amountFit : p*L+valid<2^b) (hvalid : valid≤L)
    (extraR : lease+rows*D.history.length*q+p*q+D.history.length*((p+1)*q)≤2^b)
    (extraB : dst+p*q+rows*((p+1)*q)≤2^b)
    (values : SuffixData e L valid D s off rp rs zp zs ids RF BF)
    (loadLeft : ∃ u, Exec left s leftTicks u ∧
      (∀ z : Reg, (PlanReg z ∨ z=221 ∨ (211≤z.val ∧ z.val<236)) → u.reg z=s.reg z) ∧
      Gather.Outside s u lease (rows*D.history.length*q) ∧
      ∀ lane : Fin b, lane.val<L → Call.InMatrix e u (word b lease) lane 0 D.left)
    (Aσ : StripeArgs s rows (p+1) dst out table)
    (Rσ : IndexCopy.RectRoom b q dst table table q ((p+1)*q) out (p+1) rows id id)
    (I₀ : IndexCopy.Index s table (p+1) id) (I₁ : IndexCopy.Index s table rows id)
    (table₀ : table+(p+1)≤dst) (table₁ : table+rows≤dst)
    (text : (preparedCommand e left inner).span<2^b) :
    ∃ t ticks, Exec (preparedCommand e left inner) s ticks t ∧
      RAM.run (compile (preparedCommand e left inner)) (ticks+1) (word b 0) s=some t ∧
      ((ticks+1:ℕ):ℝ)≤time*(up:ℝ)^α+(leftTicks+suffixTicks q rows D.history.length (p+1):ℕ)+
        (2+PlaneRect.rectCost q rows (p+1))+stripeCost q rows (p+1) ∧
      StripeResult e D t out ∧ t.reg 211=s.reg 211 ∧
      (∀ a : Word b, (a.val<dst ∨ dst+rows*((p+1)*q)≤a.val) →
        (a.val<scratch ∨ scratch+q≤a.val) →
        (a.val<lease ∨ lease+(N+2)^space≤a.val) →
        (a.val<out ∨ out+(p+1)*(rows*q)≤a.val) → t.mem a=s.mem a) := by
  obtain ⟨v,he,C,P,first,second,B,fV,kV⟩ := prepared_exec (hL:=hL) (hb:=hb)
    A termLow rightRoom baseRoom IR IK (sep.trans (by omega))
    fit lowRight amount amountFit hvalid extraR extraB values loadLeft
  obtain ⟨w,j,ptr,step,heK,toll,K⟩ := kern v C
  obtain ⟨x,heX,fX,V⟩ := finish heK hL hb (le_rfl : (p+1)*q≤(p+1)*q) sep
    (by rw [word_exact fit]; exact hs) P B first second K
  have saveX (z : Reg) (h1 : 211≤z.val) (h2 : z.val<236) : x.reg z=s.reg z := by
    have hA : Rows.saves z (.seq inner (afterProduct e))=true := by
      rw [Rows.saves,Bool.and_eq_true]
      exact ⟨high z (by omega) (by intro eq;subst z;omega),
        PanelKernel.patch_high e z (by omega) (by intro eq;subst z;omega)⟩
    exact (Rows.saved heX z hA).trans (kV z h1 h2)
  have Bσ : StripeArgs x rows (p+1) dst out table := by
    constructor
    all_goals
      rw [saveX _ (by decide) (by decide)]
      first | exact Aσ.source | exact Aσ.dest | exact Aσ.table | exact Aσ.rows | exact Aσ.columns
  have outsideFocus (a : Word b) (h : a.val<dst) : x.mem a=s.mem a :=
    (fX a (Or.inl h) (Or.inl (by omega)) (Or.inl (by rw [word_exact fit];omega))).trans
      (fV a (Or.inl h) (Or.inl (by omega)))
  have keepI {count : ℕ} (I : IndexCopy.Index s table count id) (lo : table+count≤dst) :
      IndexCopy.Index x table count id := by
    intro z hz
    rw [outsideFocus _ (by rw [word_exact (by omega)];omega)]
    exact I _ hz
  obtain ⟨t,heO,fO,S⟩ := stripe_exec Bσ Rσ (keepI I₀ table₀) (keepI I₁ table₁)
    (fun i j z hz => in_packet V i j z hz)
  have tE : Exec (preparedCommand e left inner) s
      (leftTicks+suffixTicks q rows D.history.length (p+1)+(j+(2+PlaneRect.rectCost q rows (p+1))+stripeCost q rows (p+1))) t := .seq he (.seq heX heO)
  refine ⟨t,_,tE,tE.run_compile text,?_,S,
    (Rows.saved heO _ (stripe_high _ (by decide))).trans (saveX _ (by decide) (by decide)),?_⟩
  · push_cast at toll ⊢
    linarith
  · intro a hB hS hK hO
    exact (fO a hO).trans ((fX a hB hS (by rw [word_exact fit];exact hK)).trans
      (fV a hB (hK.imp id (fun h => by omega))))

end WMI.PivotCache.CrossBlock

