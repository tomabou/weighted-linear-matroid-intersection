import WMI.GXPreflightLoaded
import WMI.SearchPreflightChain

/-! # One genuine cap supplier, with the frame expected by panel execution -/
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

open WMI.Search.Build.Rebase.DynamicLayout 
variable {w : ℕ}

open WMI.Search.Build.Rebase
variable {queue α : ℕ} {twins : ℕ→ℕ→WMI.Search.Dual.Twin b}
    {J : Trials.Job} {D : WMI.Search.Build.Rebase.Map b} {left right : Cmd}
    {fee₁ : ℕ→ℕ} {keys : ℕ→ℕ}

/-- Construct the cap prefix for the *same* job consumed by the
recursive search, preserving its seed archive and both cap bounds. -/
theorem supplier (A : Base P H hb perm u B π σ ρ s)
    (M : Resident u B f π σ s) (hL : 2^H≤n+2)
    (low : P.cell n+5+(n+r+r)≤p) (span : Radix.baseBits (2*Seed.cols r n)*8≤b)
    (ar : ArchiveStart P (VBank.Z P r n H perm) s t)
    (first : p+3*r=arc)
    (key : keys=cutAt u B f M.stored.labels)
    (geom : D=physical r (Keys r n) (Window b r n) w (arc+5) keys twins)
    (job : J=D.dynamic u α p (arc+5) queue e left right (fees (fun _=>cost P w r n b) fee₁))
    (fit : Fits D J (mass r (Keys r n))) :
    Chamber u D t e left right (prime P w) p (arc+5) queue α (fun _=> cost P w r n b) fee₁
      (Loaded P H hb w perm u B π σ ρ J p arc α keys twins) := by
  subst keys D J
  intro origin hdr old regs i _ le x live L R
  have lim : Limits b r n arc w i := Limits.from _ _ fit rfl le
  exact approach A M hL low span ar rfl rfl first first rfl lim twins hdr old regs live L R

theorem Loaded.dimensions (X : Loaded P H hb w perm u B π σ ρ J p arc α keys twins cap s) :
    s.mem (word b 0)=word b r ∧ s.mem (word b 1)=word b n :=
  ⟨X.resident.live.primal.axes.rows,X.resident.live.primal.axes.cols⟩

theorem Loaded.modes (X : Loaded P H hb w perm u B π σ ρ J p arc α keys twins cap s) :
    ∃ ds pts, ModeImage (mobile r n w arc cap keys twins) s (Clinic.beginSlots (entry b r n arc w cap) r n) u ds pts := by
  obtain ⟨_,pr⟩ := X.primed
  exact pr.request.mode

theorem Loaded.anchor (X : Loaded P H hb w perm u B π σ ρ J p arc α keys twins cap s) :
    Anchor s r n arc w cap := by
  obtain ⟨_,pr⟩ := X.primed
  exact pr.anchor rfl

theorem Loaded.directory (X : Loaded P H hb w perm u B π σ ρ J p arc α keys twins cap s)
    (adr : ∀ δ i, (twins δ i).addr=arc+5+δ+headerDelta r (Keys r n)+i*headerStride r (Keys r n) b) :
    let G := mobile r n w arc cap keys twins
    ∀ i < 2^G.height, s.mem (word b (G.geometry+2*i))=word b (G.cut i) ∧
      s.mem (word b (G.geometry+2*i+1))=word b (G.twin i).addr := by
  obtain ⟨cs,pr⟩ := X.primed
  exact native_directory (h:=cap) keys twins cs (2*u.q.top+2) pr.cuts pr.length
    (congrFun pr.breaks.index) adr

end WMI.PivotCache.Rebase.Register.Preflight

