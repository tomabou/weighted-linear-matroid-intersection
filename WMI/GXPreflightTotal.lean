import WMI.GXPreflightMode
import WMI.SearchTrialCaps

/-! # Complete native classification, including both signed dictionaries -/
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

/-- Output of a full placement, independent of the sort's choices on ties.
The cap-specific register pins and parser headers survive the classifier. -/
structure Done (u : Stage c E E) (s : State b) (G : Search.Build.Grid b)
    (lo n start stride d : ℕ) (cs : List ℕ) (pts : List Native.Point) : Prop where
  args : Args s lo start stride
  cuts : Cuts.Image s lo start stride cs
  breaks : Breaks G cs (2*u.q.top+2)
  coverage : ∀ side j, Cuts.scarce u.p u.state side j ∈ cs
  modes : ModeImage G s d u cs pts
  graph : Graph u s lo n
  values : ∀ side, Picture s u side (addr lo (Seed.cols r n) side)
  tokenLoc : s.reg 224=word b (tokens lo (Seed.cols r n))
  keyLoc : s.reg 225=word b (keybase r n+1)
  total : s.reg 52=word b (Cuts.total r)

theorem total (M : Resident u B f π σ s) (A : Args s lo start stride) (R : Envelope lo r n b)
    (hdr : Trials.Header s arc r (n+r) hh) (Z : Place G lo n r arc)
    (cut : G.cut=fun i => ((canonical u B f M.stored.labels)[i]?).getD (2*u.q.top+2))
    (finish : area lo r n≤d) :
    ∃ t k pts, Exec chamber s k t ∧ k≤bill r n b ∧
      Done u t G lo n start stride d (canonical u B f M.stored.labels) pts ∧
      Zone Trials.shield lo (area lo r n) s t ∧ t.reg 90=s.reg 90 ∧ t.reg 91=s.reg 91 := by
  let C := Seed.cols r n
  have low := R.low
  have lim : lo+94*C<2^b := Z.limit
  have ent := Z.entry
  obtain ⟨y,j,xs,E,K,X,H,D,keys,base,zone,h₉₀,h₉₁⟩ :=
    execution M.stored (π:=π) (fun z=>(M.align.tags z).symm) A R
  have M₁ : Resident u B f π σ (execute save y) :=
    M.keep R.room (fun x hx => zone.mem x (.inl (hx.trans_le low)))
  have D₁ : Board u (execute save y) lo n start stride f xs :=
    D.keep (M.keep (t:=y) R.room (fun x hx => zone.mem x (.inl (hx.trans_le low)))).stored
      X R (fun _ _ => rfl)
  have S : Setup (execute save y) lo arc r n (keybase r n+1) (Cuts.cuts r xs).length := by
    rw [Cuts.length X.selected]
    exact ⟨H.base,(zone.keep 165 (by decide) (by unfold Trials.shield;simp)).trans hdr.ptr,
      (zone.mem _ (.inl (by rw [word_exact (by omega)];omega))).trans hdr.size,
      (zone.mem _ (.inl (by rw [word_exact (by omega)];omega))).trans hdr.count,keys,H.num⟩
  obtain ⟨v,k,pts,F,L,M₂,fr₁,regs⟩ := mates M₁ X D₁ R Z cut S base
  obtain ⟨w,l,I,T,G',fr₂⟩ := mode M₂ X R Z finish
  let t := execute restore w
  have reg := registers F I regs
  have before (x : Word b) (h : x.val<plaque lo r n) : t.mem x=v.mem x := fr₂ x (.inl h)
  have D₂ : Board u t lo n start stride f xs :=
    M₂.board.keep M₂.stored X R (fun x hx => before x (by unfold plaque lease at *;omega))
  have G₂ : ModeImage G t d u (Cuts.cuts r xs) pts :=
    ⟨G'.written,G'.coverage,G'.tags,G'.small,G'.ranks,G'.modes⟩
  refine ⟨t,_,pts,.seq E (.seq (block_exec save y) (.seq F (.seq I (block_exec restore w)))),?_,
    ?_,⟨?_,fun i hi h=> (reg i (.inl (.inl h))).trans (zone.keep i hi h)⟩,
    (reg _ (.inl (.inr (.inl rfl)))).trans h₉₀,
    (reg _ (.inl (.inr (.inr (.inl rfl))))).trans h₉₁⟩
  · change j+(4+(k+(l+4)))≤_
    unfold bill;omega
  · rw [←X.unique M.stored.labels]
    refine ⟨⟨?_,?_,?_⟩,D₂.image,M₂.breaks,X.coverage,G₂,
      Board.graph_keep M₂.graph M₂.stored.tag Z before,D₂.values,
      (reg _ (.inr (.inr (.inl rfl)))).trans H.tokenLoc,
      (reg _ (.inr (.inr (.inr rfl)))).trans keys,
      (reg _ (.inr (.inl rfl))).trans H.num⟩
    · exact (reg _ (.inl (.inr (.inr (.inr (.inl rfl)))))).trans H.base
    · exact (reg _ (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))).trans H.head
    · exact (reg _ (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))).trans H.step
  · intro x hx
    change x.val<lo ∨ lo+94*Seed.cols r n≤x.val at hx
    exact (fr₂ x (by unfold plaque area;omega)).trans
      ((fr₁ x (by unfold lease;omega)).trans (zone.mem x (by unfold lease;omega)))

end WMI.PivotCache.Rebase.Register.Preflight
