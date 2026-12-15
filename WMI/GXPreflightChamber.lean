import WMI.GXPreflightRun
import WMI.SearchLeafMateGeneric
import WMI.SearchPriceCanonicalBreaks
import WMI.SearchPriceModeSetup
import WMI.SearchCanonicalCuts

/-! # Phase-local classifier: program, footprint, and canonical cuts -/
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

def save : List Op := [.mov 246 222,.mov 247 223,.mov 248 224,.mov 249 52]
def restore : List Op := [.mov 222 246,.mov 223 247,.mov 224 248,.mov 52 249]
def chamber := Cmd.seq program (.seq (block save) (.seq MateTape.native
  (.seq WMI.Search.Build.ModeInput.run (block restore))))

def bill (r n b : ℕ) := fee r n b +
  ((37+36*Seed.cols r n) + (WMI.Search.Build.ModeInput.setup.length+1+
    76*(2*Seed.cols r n)+9*Cuts.total r)) + 8

def area (lo r n : ℕ) := lo+94*Seed.cols r n
def plaque (lo r n : ℕ) := lo+30*Seed.cols r n

def canonical (u : Stage c E E) (B : Twin.Book F r n)
    (f : V E r → Bool) (h : u.q.labels.length=n+r) :=
  Cuts.canonicalCuts r (List.ofFn (Cuts.record (Cuts.entries_length u.p _ u.x u.y f (fun _=>0) h)
    (fun x => (B.layout x).labels)))

omit [DecidableEq E] [DecidableEq F] in
theorem Evidence.unique (X : Evidence u B f xs) (h : u.q.labels.length=n+r) :
    Cuts.cuts r xs=canonical u B f h :=
  Cuts.canonical_eq X.perm X.ordered

/-- A logical account of the arithmetic assumptions used by the live
mate pass. Its input consists only of resident physical cells. -/
structure Resident (u : Stage c E E) (B : Twin.Book F r n) (f : V E r → Bool)
    (π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)) (σ : E ≃ Fin (n+r)) (s : State b) : Prop where
  stored : Stored u B s f
  tags : MateTape.Generic.Tags π σ
  align : Twin.Aligned π σ σ B u
  input : MateTape.Input s 0 (Seed.cols r n) (SlotsInit.inv false r n)
    (First.layout r n).wt (keybase r n) (n+r) (MateTape.Generic.values B π σ u)

omit [DecidableEq E] [DecidableEq F] in
theorem nativeOf (U : Stored u B s f) (Y : Present P Z B s H hb)
    (T : MateTape.Generic.Tags π σ) (O : Twin.Aligned π σ σ B u)
    (wages : Generic.Wages u n s) (w₀ : ∀ j, Signed.Fits b (c.w j))
    (w₁ : ∀ j, Signed.Fits b (c.w j-1))
    (gap : ∀ j, Signed.Fits b (u.x (.inl j)-(-u.y (.inl j)))) :
    Resident u B f π σ s := by
  refine ⟨U,T,O,MateTape.Generic.reading Y T O U.aligned U.keys ?_ w₀ w₁ gap⟩
  intro j
  have wt := wages j
  rwa [O.tags,T.live] at wt

omit [DecidableEq E] [DecidableEq F] in
theorem Resident.keep (M : Resident u B f π σ s) (fits : SlotsInit.stop r n<2^b)
    (fr : ∀ x : Word b, x.val<SlotsInit.stop r n → t.mem x=s.mem x) : Resident u B f π σ t := by
  have below (j : ℕ) (hj : j<SlotsInit.stop r n) :=
    fr (word b j) (by rw [word_exact (hj.trans fits)];exact hj)
  refine ⟨M.stored.keep fits fr,M.tags,M.align,?_⟩
  intro i hi h
  have R := M.input i hi h
  have inv := (SlotsInit.bounds false r n).2
  have wt : (First.layout r n).wt+(n+r)≤SlotsInit.stop r n := by
    unfold First.layout SlotsInit.stop Seed.limit Seed.second Seed.first Slots.base;dsimp;omega
  have low := tape_low r n
  have hl : Seed.limit r n≤SlotsInit.stop r n := Nat.le_add_right _ _
  refine ⟨?_,?_,?_,?_,R.slotFit,R.gapFit,R.wtFit⟩
  · rw [below _ (by unfold SlotsInit.inv;omega)];exact R.slot
  · rw [below _ (by omega)];exact R.liveWt
  · rw [below _ (by omega)];exact R.liveLP
  · rw [below _ (by omega)];exact R.liveRP

omit [DecidableEq E] [DecidableEq F] in
theorem Stored.ceiling (S : Stored u B s f) (R : Envelope lo r n b) : 2*u.q.top+2<2^b := by
  have hr := S.pos
  have a := Stage.radix_range (D:=1) (w:=u.q.labels.length) hr (by omega)
  have c := S.clock.bound
  have bits : Radix.baseBits (2*(u.q.labels.length+r))*8≤b := by
    rw [S.labels, Nat.add_comm (n+r)]
    exact R.span
  have out := a.trans (show Radix.base (2*(u.q.labels.length+r))^8≤2^b by
    unfold Radix.base; rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) bits)
  unfold Stage.eventMax at out
  omega

/-- Parameters read from the trial archive, and the static envelope
allocated by the cap-shifting code. -/
structure Place (G : Search.Build.Grid b) (lo n r arc : ℕ) : Prop where
  shape : G.atoms=lo+30*Seed.cols r n ∧ G.ranks=lo+62*Seed.cols r n
  height : G.height=Cuts.height r
  size : G.n=Seed.cols r n
  entry : arc+2≤lo
  limit : area lo r n<2^b

end WMI.PivotCache.Rebase.Register.Preflight
