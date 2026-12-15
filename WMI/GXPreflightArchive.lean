import WMI.GXPreflightRunAll
import WMI.PivotRegisterArchive

/-! # Cap relocation and archive-to-classifier execution -/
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

variable {origin after : State b} {J : Trials.Job} {twins : ℕ→ℕ→WMI.Search.Dual.Twin b}
    {ss : List Seed} {keys : ℕ→ℕ}

abbrev mobile (r n w arc cap : ℕ) (keys : ℕ→ℕ) (twins : ℕ→ℕ→WMI.Search.Dual.Twin b) :=
  (physical r (Keys r n) (Window b r n) w (arc+5) keys twins).mobile (arc+5) cap

def cutAt (u : Stage c E E) (B : Twin.Book F r n) (f : V E r → Bool)
    (len : u.q.labels.length=n+r) (j : ℕ) := ((canonical u B f len)[j]?).getD (2*u.q.top+2)

omit [DecidableEq E] [DecidableEq F] in
theorem slice (keys : ℕ→ℕ) (twins : ℕ→ℕ→WMI.Search.Dual.Twin b)
    (limit : Limits b r n arc w cap) :
    Place (mobile r n w arc cap keys twins) (entry b r n arc w cap) n r arc ∧
      Clinic.head (entry b r n arc w cap) r n < 2^b := by
  have f := limit.limit
  unfold WMI.Search.Build.Rebase.DynamicLayout.extent WMI.Search.Build.Rebase.DynamicLayout.count headerDelta at f
  change entry b r n arc w cap+
    (110*Seed.cols r n+(Seed.cols r n+r)*Lane.planes r+_+_+_+_)<2^b at f
  have fit : Clinic.head (entry b r n arc w cap) r n<2^b := by unfold Clinic.head;omega
  refine ⟨⟨⟨mobile_atoms keys twins,mobile_ranks keys twins⟩,rfl,rfl,?_,?_⟩,fit⟩
  · unfold entry;omega
  · unfold area;omega

theorem archived (A : Base P H hb perm u B π σ ρ s)
    (M : Resident u B f π σ s) (hL : 2^H≤n+2)
    (low : P.cell n+5+(n+r+r)≤p) (span : Radix.baseBits (2*Seed.cols r n)*8≤b)
    (ar : ArchiveStart P (VBank.Z P r n H perm) s after)
    (rank : J.r=r) (size : J.n=u.q.labels.length) (pointer : J.header=arc)
    (first : p+3*r=arc) (start : J.base=arc+5)
    (limit : Limits b r n arc w cap) (twins : ℕ→ℕ→WMI.Search.Dual.Twin b)
    (header : Trials.Archive J origin p ss)
    (old : ∀ x : Word b, x.val<p ∨ J.base≤x.val → origin.mem x=after.mem x)
    (regs : ∀ j : Reg, 92≤j.val → (j.val<150 ∨ 161<j.val) → origin.reg j=after.reg j)
    (live : Trials.Live J origin t cap) :
    ∃ v k, Exec (prime P w) t k v ∧ k≤cost P w r n b ∧
      Primed P H w perm u B π σ ρ v (mobile r n w arc cap (cutAt u B f M.stored.labels) twins)
        (entry b r n arc w cap) (canonical u B f M.stored.labels) ∧
      Zone Trials.shield (entry b r n arc w cap) (area (entry b r n arc w cap) r n) t v ∧
      v.reg 90=t.reg 90 ∧ v.reg 91=t.reg 91 := by
  let lo := entry b r n arc w cap
  obtain ⟨Z,fit⟩ := slice (cutAt u B f M.stored.labels) twins limit
  have lim : lo+94*Seed.cols r n<2^b := Z.limit
  have h₀ : arc+5≤lo := Nat.le_add_right _ _
  have stop : SlotsInit.stop r n≤P.cell n := by
    have I := A.live.primal.axes.room
    have H := I.slots_low.trans (VBank.axes_top I hL)
    have U := VBank.top_cell P I.old
    omega
  have before (x : Word b) (hx : x.val<p) : t.mem x=s.mem x :=
    (live.1.mem x (.inl (by omega))).trans ((old x (.inl hx)).trans (congrFun ar.mem x))
  have rr : Envelope lo r n b := ⟨by omega,by unfold lease;omega,span⟩
  have U : Base P H hb perm u B π σ ρ t :=
    A.keep hL (by omega) (fun x hx=>before x (hx.trans_le low))
  have W : Resident u B f π σ t := M.keep rr.room (fun x hx=>before x (by omega))
  have hdr : Trials.Header t arc r (n+r) J.top := by
    have h := header.header
    rw [pointer,rank,size,M.stored.labels] at h
    have r₀ (j) (hj : j<J.base) := live.1.mem (word b j) (.inl (by rw [word_exact (by omega)];exact hj))
    exact ⟨(live.1.keep 165 (by decide) ⟨by unfold Trials.shield;simp,by decide⟩).trans h.ptr,
      (r₀ _ (by omega)).trans h.size,(r₀ _ (by omega)).trans h.count,(r₀ _ (by omega)).trans h.top⟩
  exact prime_exec U W rr Z rfl hL (by omega) fit hdr live.2
    ((live.1.keep 178 (by decide) ⟨by unfold Trials.shield;simp,by decide⟩).trans
      ((regs 178 (by decide) (by decide)).trans ar.left))
    ((live.1.keep 179 (by decide) ⟨by unfold Trials.shield;simp,by decide⟩).trans
      ((regs 179 (by decide) (by decide)).trans ar.right)) rfl

end WMI.PivotCache.Rebase.Register.Preflight
