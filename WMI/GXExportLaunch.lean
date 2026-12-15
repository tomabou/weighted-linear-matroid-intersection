import WMI.GXExportOps

/-! # Load all inputs to the physical export from the native restart ABI -/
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

def prepare (q : ℕ) := Cmd.seq Physical.RackCount.code
  (.seq (Form.prep (schedule q)) (block setup))
def prepFee (q b r n : ℕ) := 42*b+5*(n+r)+5*r+49 +
    ((Form.code (schedule q)).length+setup.length)

theorem launch (J : Jumped P Z H hb u z es B s) (R : Safe P Z b H) (stamp : Stamp u) :
    ∃ t k, Exec (prepare q) s k t ∧ k≤prepFee q b r n ∧ t.mem=s.mem ∧ Controls s t ∧
      Pins P r n H t ∧ Jumped P Z H hb u z es B t := by
  obtain ⟨nd,S,h,digits⟩ := J.geometry stamp R.width'
  obtain ⟨f,W⟩ := J.setup stamp
  obtain ⟨v,k,ex,bound,hd,mem,ctl⟩:= Form.openHeader h W.pins
  change Form.Header v r u.q.labels.length _ _ _ _ _ at hd
  change k ≤ 42*b+5*u.q.labels.length+5*r+49 at bound
  rw [stamp.labels,Solver.length] at hd bound
  obtain ⟨t,run,res,hd'⟩ := Form.setup hd (script q)
  have iv := keep_below (t:=v) J.packed (fun j _ => congrFun mem j)
  have pins := gather_ready iv R.key hd' res
  let w := execute setup t
  have same : w.mem=s.mem:=res.mem.trans mem
  have control : Controls s w := by
    have ex₂ : Exec (block setup) t setup.length w:=block_exec _ _
    have hold := Rank.frame ex₂ (show Rank.check (fun j => decide (j.val<81)) (block setup)=true by decide)
    intro j hj
    refine (hold _ ?_).trans ((res.stable.controls _ hj).trans (ctl _ hj))
    simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have time : w.reg 226=s.reg 226 := hd'.high.trans J.top.symm
  have prices : w.reg 230=s.reg 230 := (hd'.args .key).trans J.prices.symm
  have restored := J.toPaused.copy same time pins.count prices
    ((control _ (by decide)).trans J.cleared) (control _ (by decide))
  exact ⟨w,_,.seq ex (.seq run (block_exec setup t)),Nat.add_le_add_right bound _,same,control,
    pins,restored,pins.rank,hd'.args .coord,hd'.args .left,hd'.args .right,hd'.args .weight⟩


end WMI.PivotCache.Rebase.Register.Export
