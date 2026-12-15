import WMI.CostReducedMarkGeneric

/-!
# Inserting the slot update between journal capture and the parser

An accepted suffix has its actual numerical footprint charged once.
A miss will discard the Step marks altogether; a hit obtains the new
active-slot image, independent of the slots' successor labels.
-/
namespace WMI.PivotCache.Rebase.Mark.Generic
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost.Trace WMI.PivotCache.Seed WMI.PivotCache.Rebase.Mark
open WMI.PivotCache.Twin WMI.PivotCache.Twin.Journal
variable {E F : Type} [Field F] {b r n a p cap lo q g h : ℕ} {s t v : State b}
  {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {u z : Stage c E E} {es : List Event}
  {σ : E ≃ Fin (n+r)} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B : Twin.Book F r n}

theorem Image.frame (U : Image (σ:=σ) s a u) (high : a+(n+r+r)≤2^b)
    (fr : ∀ x : Word b, a≤x.val → x.val<a+(n+r+r) → t.mem x=s.mem x) :
    Image (σ:=σ) t a u := by
  constructor
  · intro j
    have := (σ j).isLt
    exact (fr _ (by rw [word_exact (by omega)];omega)
      (by rw [word_exact (by omega)];omega)).trans (U.left j)
  · intro j
    exact (fr _ (by rw [word_exact (by omega)];omega)
      (by rw [word_exact (by omega)];omega)).trans (U.right j)

theorem maps (H : Twin.Aligned π σ σ B u)
    (bank : ∀ x, PivotCache.Labels.Image s (SlotsInit.index x r n)
      (SlotsInit.inv x r n) (B.layout x).labels)
    (low : SlotsInit.stop r n ≤ a) :
    leftMap (σ:=σ) s a u ∧ rightMap (σ:=σ) s a u := by
  have lo (x : Bool) : SlotsInit.inv x r n + (r+(n+r)) ≤ a := by
    have h := (SlotsInit.bounds x r n).2.trans low
    unfold SlotsInit.inv
    change SlotsInit.index x r n + cols r n + cols r n ≤ a
    omega
  constructor
  · apply Parser.Bank.of_labels (bank false) (lo _)
    · intro i; exact (congrArg Fin.val (H.left.basic i)).trans (H.tags _).symm
    · intro j; exact (congrArg Fin.val (H.left.free j)).trans (H.tags _).symm
  · apply Parser.Bank.of_labels (bank true) (lo _)
    · intro i; exact (congrArg Fin.val (H.right.basic i)).trans (H.tags _).symm
    · intro j; exact (congrArg Fin.val (H.right.free j)).trans (H.tags _).symm

variable [DecidableEq F] [DecidableEq E]

theorem pulse (D : Delivery (n:=n) P probe s u)
    (col : v.mem (word b 1)=word b n) (row : v.reg 102=word b r)
    (lhs : v.reg 178=word b (SlotsInit.inv false r n))
    (rhs : v.reg 179=word b (SlotsInit.inv true r n))
    (inp : Parser.Input v D.tape D.queue (answer (u.liveEntry D.lo).tape))
    (gap : P.cell n+5+(n+r+r)≤D.first) (hr : 0<r) (run : u.dispatch=some (cap,es))
    (L : leftMap (σ:=σ) v (P.cell n+5) u) (R : rightMap (σ:=σ) v (P.cell n+5) u)
    (K : Ticket D v) (I : Image (σ:=σ) v (P.cell n+5) u) :
    let live := answer (u.liveEntry D.lo).tape
    ∃ t k, Exec (code P.reserve) v k t ∧ k ≤ P.reserve+16+18*live.length ∧
      Parser.Frame v t (P.cell n+5) (n+r+r) ∧
      (∀ z : Reg, 93≤z.val → z≠185 → z≠203 → t.reg z=v.reg z) ∧
      Ticket D t ∧ Parser.Input t D.tape D.queue live ∧
      (∀ z, u.Commit z cap es → Image (σ:=σ) t (P.cell n+5) z) := by
  intro live
  have high : D.tape+2*live.length<2^b := Kept.high K
  have start := D.start
  obtain ⟨t,k,go,cost,update,pins⟩ := applyTape (j:=P.reserve) col row lhs rhs
    inp.tape inp.ptr inp.todo (trusted run hr D.cur L R) (gap.trans start) inp.width high
  have f : Parser.Frame v t (P.cell n+5) (n+r+r) := update.1
  have old (j : ℕ) (hx : j < P.cell n+5) : t.mem (word b j)=v.mem (word b j) :=
    f _ (.inl (by rw [word_exact (by omega)];exact hx))
  have tape := agree (t:=t) inp.tape high (fun x h _ => f x (.inr (by omega)))
  refine ⟨t,k,go,cost,f,pins,
    ⟨(old _ (by omega)).trans (Kept.clock K),(old _ (by omega)).trans (Kept.loc K),
      (old _ (by omega)).trans (Kept.count K),tape,Kept.low K,high⟩,
    ⟨tape,(pins 162 (by decide) (by decide) (by decide)).trans inp.ptr,
      (pins 163 (by decide) (by decide) (by decide)).trans inp.base,
      (pins 164 (by decide) (by decide) (by decide)).trans inp.todo,inp.low,inp.high,inp.width⟩,
    fun _ hit => shifted hit hr D.cur I update⟩

end WMI.PivotCache.Rebase.Mark.Generic

