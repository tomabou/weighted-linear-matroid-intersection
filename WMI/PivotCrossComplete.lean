import WMI.PivotCrossRun
import WMI.PivotCrossStripe

/-! # A corrected stripe-major crossing block in one counted machine run -/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Contract WMI.Packed WMI.PivotCache.PlaneFlush
variable {F : Type} [Field F] {b q rows p L off lease scratch dst up lp ls rp rs zp zs rowList terms out table : ℕ}
  {s t : State b} {ids : ℕ → ℕ} {D : Cache F rows (p*L)} {e : F ≃ Fin q}

theorem prep_high (z : Reg) (hz : 210<z.val) (hn : z≠255) : Rows.saves z (prepare q)=true := by
  have ne (x : Reg) (hx : x.val≤206) : z≠x := by intro eq;subst x;omega
  have hL := IndexCopy.rect_saves z (Or.inr (Or.inr hz))
  have hS := Slice.gather_saves z (Or.inr (by omega))
  simp [prepare,leftCmd,rightCmd,baseCmd,leftBoot,rightBoot,baseBoot,productBoot,segmentBoot,
    block,Rows.saves,Rows.silent,hn,hL,hS,
    ne 185 (by decide),ne 186 (by decide),ne 199 (by decide),ne 200 (by decide),ne 201 (by decide),
    ne 202 (by decide),ne 203 (by decide),ne 204 (by decide),ne 205 (by decide),ne 206 (by decide),
    ne 193 (by decide),ne 183 (by decide),ne 184 (by decide),ne 120 (by decide),
    ne 124 (by decide),ne 125 (by decide),ne 50 (by decide),ne 127 (by decide),
    ne 128 (by decide),ne 129 (by decide),ne 140 (by decide),ne 142 (by decide),
    ne 144 (by decide),ne 145 (by decide),ne 146 (by decide),ne 147 (by decide)]

theorem command_high {inner : Cmd} (H : PanelKernel.High inner)
    (z : Reg) (hz : 210<z.val) (h₀ : z≠254) (h₁ : z≠255) :
    Rows.saves z (command e inner)=true := by
  simp [command,Rows.saves,prep_high z hz h₁,H z (by omega) h₀,
    PanelKernel.patch_high e z (by omega) h₀]

def complete (e : F ≃ Fin q) (inner : Cmd) : Cmd :=
  .seq (command e inner) (stripeOutput q)

theorem complete_run {N space : ℕ} {α time : ℝ} {inner : Cmd}
    {RF : Fin D.history.length → ℕ → F} {BF : Fin rows → ℕ → F}
    (high : PanelKernel.High inner)
    (kern : ∀ v : State b, Call.Args v (word b lease)
      (rows*D.history.length+D.history.length*p) up 0 (rows*D.history.length) rows D.history.length p →
      ∃ w ticks ptr step, Exec inner v ticks w ∧ ((ticks+1:ℕ):ℝ)≤time*(up:ℝ)^α ∧
        Call.Product e v w (word b lease) ((N+2)^space) 0 (rows*D.history.length) rows D.history.length p ptr step)
    (Ap : Plan s rows D.history.length p L off lease scratch dst up lp ls rp rs zp zs rowList terms)
    (hL : 0<L) (hb : L≤b)
    (leftRoom : IndexCopy.RectRoom b q lp rowList terms ls q lease rows D.history.length ids id)
    (rightRoom : Slice.GatherRoom b q rp terms rs (lease+rows*D.history.length*q) off L D.history.length p id)
    (baseRoom : Slice.GatherRoom b q zp rowList zs dst off L rows p ids)
    (IR : IndexCopy.Index s rowList rows ids) (IK : IndexCopy.Index s terms D.history.length id)
    (sep : dst+rows*(p*q)≤scratch) (hs : scratch+q≤lease) (hf : lease<2^b)
    (bankFit : (rows*D.history.length+D.history.length*p)*q≤(N+2)^space)
    (lowRight : ∀ j<D.history.length, rp+j*rs+(p+1)*q≤lease)
    (values : SourceData e L D s off lp ls rp rs zp zs ids RF BF)
    (Aσ : StripeArgs s rows p dst out table)
    (Rσ : IndexCopy.RectRoom b q dst table table q (p*q) out p rows id id)
    (I₀ : IndexCopy.Index s table p id) (I₁ : IndexCopy.Index s table rows id)
    (table₀ : table+p≤dst) (table₁ : table+rows≤dst)
    (text : (complete e inner).span<2^b) :
    ∃ t ticks, Exec (complete e inner) s ticks t ∧
      RAM.run (compile (complete e inner)) (ticks+1) (word b 0) s=some t ∧
      ((ticks+1:ℕ):ℝ)≤time*(up:ℝ)^α+(prepTicks q rows D.history.length p:ℝ)+
        (2+PlaneRect.rectCost q rows p)+stripeCost q rows p ∧
      StripeResult e D t out ∧
      (∀ a : Word b, (a.val<dst ∨ dst+rows*(p*q)≤a.val) →
        (a.val<scratch ∨ scratch+q≤a.val) →
        (a.val<lease ∨ lease+(N+2)^space≤a.val) →
        (a.val<out ∨ out+p*(rows*q)≤a.val) → t.mem a=s.mem a) := by
  obtain ⟨v,k,he,hc,V,fr⟩ := run kern Ap hL hb leftRoom rightRoom baseRoom IR IK sep hs hf bankFit lowRight values
  have hk (z : Reg) (hz : 210<z.val) (ha : z≠254) (hv : z≠255) : v.reg z=s.reg z :=
    Rows.saved he z (command_high high z hz ha hv)
  have σ : StripeArgs v rows p dst out table := by
    constructor
    all_goals
      rw [hk _ (by decide) (by decide) (by decide)]
      first | exact Aσ.source | exact Aσ.dest | exact Aσ.table | exact Aσ.rows | exact Aσ.columns
  have hd : dst≤scratch := (Nat.le_add_right _ _).trans sep
  have hds : dst≤lease := hd.trans (by omega)
  have preserveIndex {count : ℕ} (I : IndexCopy.Index s table count id) (hT : table+count≤dst) :
      IndexCopy.Index v table count id := by
    intro i hi
    have lt : table+i<dst := by omega
    have H := word_exact (b:=b) ((lt.trans_le hds).trans hf)
    rw [fr _ (Or.inl (by rw [H];exact lt)) (Or.inl (by rw [H];omega))
      (Or.inl (by rw [H];omega))]
    exact I _ hi
  obtain ⟨t,hr,fs,exactOut⟩ := stripe_exec σ Rσ (preserveIndex I₀ table₀) (preserveIndex I₁ table₁)
    (fun i j z hz => in_packet V i j z hz)
  have tot : Exec (complete e inner) s (k+stripeCost q rows p) t := .seq he hr
  refine ⟨t,_,tot,tot.run_compile text,?_,exactOut,?_⟩
  · push_cast at hc ⊢
    linarith
  · intro a h₀ h₁ h₂ h₃
    exact (fs a h₃).trans (fr a h₀ h₁ h₂)

end WMI.PivotCache.CrossBlock

