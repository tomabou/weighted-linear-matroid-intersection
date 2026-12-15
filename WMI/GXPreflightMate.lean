import WMI.GXPreflightChamber

/-! # Physical signed mate and predecessor sweep inputs -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Search WMI.Search.Cut WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd N ℓ : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B : Twin.Book F r n}
  {f : V E r → Bool} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}
set_option maxHeartbeats 1800000

variable {start stride : ℕ}

open WMI.Search.LeafCursor WMI.Search.Nested.Dispatch
open WMI.Search.Build (Grid Breaks ModeImage)
open WMI.Search.Build.ModeInput
variable [DecidableEq E] [DecidableEq F] {arc hh : ℕ} {G : Search.Build.Grid b} {xs : List Cuts.Key}

def Graph (u : Stage c E E) (s : State b) (lo n : ℕ) : Prop :=
  ∀ (side : Bool) z, s.mem (word b (lease lo (Seed.cols r n)+2*u.p.tag z+side.toNat))=
    word b ((u.q.graph.mate side (u.p.tag z)).toNat)

structure Recorded (u : Stage c E E) (B : Twin.Book F r n) (s : State b) (G : Search.Build.Grid b)
    (lo arc start stride : ℕ) (f : V E r → Bool) (xs : List Cuts.Key) (pts : List Native.Point) : Prop where
  stored : Stored u B s f
  board : Board u s lo n start stride f xs
  graph : Graph u s lo n
  args : Setup s lo arc r n (keybase r n+1) (Cuts.cuts r xs).length
  count : pts.length=2*Seed.cols r n
  ready : WMI.Search.Build.ModeInput.Ready u s (sorted lo (Seed.cols r n)) (keybase r n) (lease lo (Seed.cols r n)) pts
  breaks : Breaks G (Cuts.cuts r xs) (2*u.q.top+2)

theorem mates (M : Resident u B f π σ s)
    (X : Evidence u B f xs) (D : Board u s lo n start stride f xs)
    (R : Envelope lo r n b) (Z : Place G lo n r arc)
    (cut : G.cut=fun i => ((canonical u B f M.stored.labels)[i]?).getD (2*u.q.top+2))
    (A : Setup s lo arc r n (keybase r n+1) (Cuts.cuts r xs).length)
    (base : s.reg 234=word b (lease lo (Seed.cols r n))) :
    ∃ t k pts, Exec MateTape.native s k t ∧ k≤37+36*Seed.cols r n ∧
      Recorded u B t G lo arc start stride f xs pts ∧
      MateTape.Frame s t (lease lo (Seed.cols r n)) (2*Seed.cols r n) ∧
      (∀ j, MateTape.Protected j → t.reg j=s.reg j) := by
  let C := Seed.cols r n
  have low := R.low
  have lim : lo+94*C<2^b := Z.limit
  have ptr : SlotsInit.stop r n≤lease lo C := low.trans (Nat.le_add_right _ _)
  have hptr : lease lo C+2*C<2^b := by unfold lease;omega
  obtain ⟨t,k,E,K,Q,F,regs⟩ := MateTape.run M.stored.rows M.stored.cols base M.input
    (MateTape.room_of ptr hptr M.stored.pos)
  have g : Graph u t lo n := by
    intro i v
    rw [WMI.Search.Build.gate_exact]
    exact MateTape.Generic.bits M.tags M.align Q i v
  have mem (x : Word b) (h : x.val<lease lo C) := F x (.inl h)
  have M' : Stored u B t f := M.stored.keep R.room (fun x hx => mem x (hx.trans_le ptr))
  have D' := D.keep M.stored X R mem
  have W : MateReads t u (lease lo C) := by
    apply mate_reads_of_graph
    intro i v
    rw [← Nat.add_assoc]
    exact g i v
  obtain ⟨pts,hpts,H⟩ := WMI.Search.Build.ModeInput.ready (A:=u) (mask:=f) (dist:=fun _=>0)
    M'.keys W M'.aligned D'.sortedOrder
  have L := Z.entry
  have bre := WMI.Search.Build.canonical_breaks (A:=u) (mask:=f) (dist:=fun _=>0)
    X.len (fun side =>(B.layout side).labels) X.selected X.ordered
    (G:=G) (by rw [X.unique M.stored.labels];exact cut) Z.height X.provenance
  refine ⟨t,k,pts,E,K,⟨M',D',g,?_,hpts.trans M'.length,H,bre⟩,F,regs⟩
  refine ⟨(regs _ (by left;rfl)).trans A.low,
    (regs _ (by unfold MateTape.Protected MateTape.Shield;simp)).trans A.archive,
    ?_,?_,(regs _ (by right;left;rfl)).trans A.keys,
    (regs _ (by right;right;left;rfl)).trans A.count⟩
  · rw [mem _ (by rw [word_exact (by omega)];unfold lease;omega)];exact A.rankWord
  · rw [mem _ (by rw [word_exact (by omega)];unfold lease;omega)];exact A.sizeWord

end WMI.PivotCache.Rebase.Register.Preflight
