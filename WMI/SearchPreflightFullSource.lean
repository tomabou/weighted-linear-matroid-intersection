import WMI.SearchPreflightSource
import WMI.GXCompactSource

/-! Ordinary live states supply the same seed ABI as the retained page
after deriving the journal from the word width. -/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.Search.Cut WMI.GX.Net.Priority WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Bank WMI.PivotCache.TwinDual
variable {K : Type} [Field K] {q r n b γ γ' d i H y j : ℕ}
variable {enc : K ≃ Fin q} {η : ℝ} {P : Engines enc η γ γ'} {hb : 2^H≤b}
variable {A : WMI.Contract.Problem K r n} {m : Match A d (i+1)}
variable {u : WMI.GX.Solver.Phase m} {Z : TwinDual.Layout r n} {s t : State b}
variable {Bk : Twin.Book K r n}

theorem Ready.high_source (W : Ready P Z H hb y j u Bk s)
    (ar : Generic.QueueStart P Z s t)
    (hr : 0<r) (bits : 1<b)
    (room : Generic.highQueue b+Stage.eventMax r u.q.labels.length<2^b) :
    Generic.Source u t n (s.reg 141).val (ptr y n) := by
  have src := W.live
  have keep (z : Reg) (h : 92≤z.val) (a : z≠179) (c : z≠185) (d : z≠203) (e : z≠163) :
      t.reg z=s.reg z := (ar.aligned.reg z h a c d).trans (Generic.lift_saved _ z h e)
  refine ⟨(keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans src.pins.head,
    ar.queue bits,src.cursor,src.bound,room,bits,hr,src.width,src.fit,src.tags,src.clock,?_,?_⟩
  · constructor
    all_goals rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    all_goals first | exact src.args.labels | exact src.args.rows | exact src.args.limit |
      exact src.args.low | exact src.args.dest | exact src.args.deficit | exact src.args.top |
      exact src.args.keys | exact src.args.cut
  · have ms : t.mem=s.mem := ar.aligned.mem
    constructor
    · intro a ha; rw [ms];exact src.resident.basis a ha
    · intro a k ha hk; rw [ms];exact src.resident.left a k ha hk

end WMI.PivotCache.Rebase.Register
