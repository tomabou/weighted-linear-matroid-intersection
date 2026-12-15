import WMI.GXPreflightArchive

/-! # Carry archive, immutable mirror and canonical directory across a bounded preflight -/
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
    {ss : List Seed} {keys : ℕ→ℕ} {α : ℕ}

omit [DecidableEq E] [DecidableEq F] in
theorem carry_archive (h : Trials.Archive J s p ss)
    (zone : Zone Trials.shield lo d s t) (low : J.base≤lo) (fit : J.base<2^b) :
    Trials.Archive J t p ss := by
  have last := h.endAt
  have read (a) (ha : a<J.base) := zone.mem (word b a)
    (.inl (by rw [word_exact (ha.trans fit)];exact ha.trans_le low))
  refine ⟨⟨(zone.keep 165 (by decide) (by unfold Trials.shield;simp)).trans h.header.ptr,
    (read _ (by omega)).trans h.header.size,
    (read _ (by omega)).trans h.header.count,(read _ (by omega)).trans h.header.top⟩,
    (read _ (by omega)).trans h.pos,(read _ (by omega)).trans h.count,?_,h.room,last⟩
  exact Trials.seed_low h.packed (a:=J.base) (by have := h.room;omega) fit
    (fun _ hz=>zone.mem _ (.inl (hz.trans_le low)))

/-- The physical output of the cap-local classifier. All of these
invariants refer to the same final RAM state. -/
structure Loaded (P : Engines e η g h) (H : ℕ) (hb : 2^H≤b) (w : ℕ) (perm : Shift r n)
    (u : Stage c E E) (B : Twin.Book F r n) (π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n))
    (σ : E ≃ Fin (n+r)) (ρ : Equiv.Perm (Fin r)) (J : Trials.Job)
    (p arc α : ℕ) (keys : ℕ→ℕ) (twins : ℕ→ℕ→WMI.Search.Dual.Twin b)
    (cap : ℕ) (v : State b) : Prop where
  primed : ∃ cs, Primed P H w perm u B π σ ρ v
    (mobile r n w arc cap keys twins) (entry b r n arc w cap) cs
  resident : Base P H hb perm u B π σ ρ v
  archive : Trials.Archive J v p (u.q.active α)
  leftCap : v.reg 90=word b (normal r u.q.labels.length cap false)
  rightCap : v.reg 91=word b (normal r u.q.labels.length cap true)
  trial : v.reg 170=word b cap
  left : v.reg 178=word b (SlotsInit.inv false r n)
  right : v.reg 179=word b ((VBank.Z P r n H perm).data true).map
  high : Limits b r n arc w cap

theorem approach (A : Base P H hb perm u B π σ ρ s)
    (M : Resident u B f π σ s) (hL : 2^H≤n+2)
    (low : P.cell n+5+(n+r+r)≤p) (span : Radix.baseBits (2*Seed.cols r n)*8≤b)
    (ar : ArchiveStart P (VBank.Z P r n H perm) s after)
    (rank : J.r=r) (size : J.n=u.q.labels.length) (pointer : J.header=arc)
    (first : p+3*r=arc) (start : J.base=arc+5)
    (limit : Limits b r n arc w cap) (twins : ℕ→ℕ→WMI.Search.Dual.Twin b)
    (header : Trials.Archive J origin p (u.q.active α))
    (old : ∀ x : Word b, x.val<p ∨ J.base≤x.val → origin.mem x=after.mem x)
    (regs : ∀ j : Reg, 92≤j.val → (j.val<150 ∨ 161<j.val) → origin.reg j=after.reg j)
    (live : Trials.Live J origin t cap)
    (L : t.reg 90=word b (normal r u.q.labels.length cap false))
    (R : t.reg 91=word b (normal r u.q.labels.length cap true)) :
    ∃ v k, Exec (prime P w) t k v ∧ k≤cost P w r n b ∧
      Zone Trials.shield (entry b r n arc w cap)
        (entry b r n arc w cap+count r (Seed.cols r n) b) t v ∧
      Loaded P H hb w perm u B π σ ρ J p arc α (cutAt u B f M.stored.labels) twins cap v := by
  obtain ⟨v,k,E,K,T,F,vl,vr⟩ := archived A M hL low span ar rank size pointer first start limit twins
    header old regs live
  let x := entry b r n arc w cap
  have lo : arc+5≤x := Nat.le_add_right _ _
  have high : x<2^b := lt_of_le_of_lt (Nat.le_add_right _ _) limit.limit
  have first' : J.base≤x := by omega
  have fit := first'.trans_lt high
  have held : Base P H hb perm u B π σ ρ v := by
    apply A.keep hL (by omega)
    intro z hz
    exact (F.mem z (.inl (hz.trans_le (by change _≤x;omega)))).trans
      ((live.1.mem z (.inl (by omega))).trans
        ((old z (.inl (by omega))).trans (congrFun ar.mem z)))
  refine ⟨v,k,E,K,F.widen le_rfl ?_,⟨_,T⟩,held,carry_archive (header.attempt live fit) F first' fit,
    vl.trans L,vr.trans R,
    (F.keep _ (by decide) (by unfold Trials.shield;simp)).trans live.2,?_,?_,limit⟩
  · unfold area WMI.Search.Build.Rebase.DynamicLayout.count headerDelta;omega
  · exact (F.keep _ (by decide) (by unfold Trials.shield;simp)).trans
      ((live.1.keep 178 (by decide) ⟨by unfold Trials.shield;simp,by decide⟩).trans
        ((regs _ (by decide) (by decide)).trans ar.left))
  · exact (F.keep _ (by decide) (by unfold Trials.shield;simp)).trans
      ((live.1.keep 179 (by decide) ⟨by unfold Trials.shield;simp,by decide⟩).trans
        ((regs _ (by decide) (by decide)).trans ar.right))

end WMI.PivotCache.Rebase.Register.Preflight
