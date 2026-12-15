import WMI.GXPreflightBase

/-! # Native classifier output to split-directory survey -/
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

open WMI.Search.Build.Band WMI.GX.Net.Lane
variable {ρ : Equiv.Perm (Fin r)} {pts : List Native.Point} {cs : List ℕ}
set_option maxRecDepth 4096

omit [DecidableEq E] [DecidableEq F] in
theorem Envelope.planes (R : Envelope lo r n b) (hr : 0<r) : Lane.planes r≤b := by
  have hs := R.span
  have bound : (5*r+1).log2<(2*Seed.cols r n).log2+2 := by
    apply (Nat.log2_lt (by omega : 5*r+1≠0)).mpr
    rw [pow_succ]
    have ht := Nat.lt_log2_self (n:=2*Seed.cols r n)
    unfold Seed.cols at *;omega
  unfold Lane.planes
  unfold Radix.baseBits at hs
  omega

theorem Done.input (D : Done u s G lo n start stride d cs pts)
    (Z : Place G lo n r arc) (ceiling : 2*u.q.top+2<2^b)
    (mem : t.mem=s.mem) : Seek.Input t lo (Cuts.total r) G.cut := by
  have link : 2^G.height=Cuts.total r := by rw [Z.height];rfl
  refine ⟨?_,?_,D.breaks.mono⟩
  · intro j hj
    have h := hj.trans_eq link.symm
    rw [mem,D.breaks.at_index h]
    exact (D.cuts.index j (by rw [D.breaks.length];exact h)).1
  · intro j hj
    rw [D.breaks.at_index (hj.trans_eq link.symm)]
    exact (D.breaks.ceiling _ (List.getElem_mem _)).trans_lt ceiling

theorem Done.request (D : Done u s G lo n start stride (area lo r n) cs pts)
    (A : Base P H hb perm u B π σ ρ t) (Z : Place G lo n r arc)
    (R : Envelope lo r n b) (ceiling : 2*u.q.top+2<2^b)
    (hL : 2^H≤n+2) (low : P.cell n+5+(n+r+r)≤lo)
    (fit : Clinic.head lo r n<2^b) (mem : t.mem=s.mem) :
    Clinic.Request u π (VBank.Z P r n H perm) ρ B σ σ t lo (P.cell n+5)
      (ReverseMirror.Place.map P n) (Cuts.total r) G := by
  have I := A.live.primal.axes
  have hr := I.room.old.pos
  have big : 1<b := by have := R.span;unfold Radix.baseBits at this;omega
  refine ⟨A.space hL low fit big,A.aligned,(I.one false).labels,(I.one true).labels,
    A.live.selectors.forward,A.marks,?_,?_,(I.one false).pos,(I.one true).pos,
    D.input Z ceiling mem,?_,fit,A.active,Z.shape.2,?_,R.planes hr⟩
  · intro z
    have h := D.values false z
    rw [mem]
    simpa only [addr,tokens,Clinic.off,Bool.toNat_false,Nat.zero_mul,Nat.add_zero] using h
  · intro z
    have h := D.values true z
    rw [mem]
    rw [show Clinic.off lo r n 27=addr lo (Seed.cols r n) true by
      simp only [addr,tokens,Clinic.off,Bool.toNat_true,Nat.one_mul];omega]
    exact h
  · have := Cuts.small hr;unfold Seed.cols;omega
  · refine ⟨cs,pts,?_,D.modes.coverage,D.modes.tags,D.modes.small,D.modes.ranks,D.modes.modes⟩
    intro x hx
    obtain ⟨j,lt,hj,best,out⟩ := D.modes.written x hx
    refine ⟨j,lt,hj,best,?_⟩
    unfold ModeRAM.Out at *
    rw [mem]
    exact out

end WMI.PivotCache.Rebase.Register.Preflight
