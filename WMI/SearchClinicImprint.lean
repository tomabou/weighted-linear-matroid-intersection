import WMI.SearchClinicSeed

/-!
# Both numerical inputs and all stripe cells from one read-only view

The cursor supplies the measured interval bounds. The numerical deck
receives its true offset and all three factor pointers; the level and
active-bit passes receive the same start and length.
-/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Packed.Walk WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.PivotCache WMI.GX.Net.Lane
open WMI.Search.Gather
variable {b a p n l k q i j r d w g h o N H out start line target addr amount : ℕ}
variable {s t u v : State b} {side : Bool} {M : Meta} {B : Panel b}
variable {K : Type} [Field K] {enc : K ≃ Fin q} {C : Slots b} {T : Numeric.Warp}
variable {xs : ℕ → Stripe.Item} {charge : ℕ → ℕ → ℕ}

open WMI.PivotCache.Seed
variable {tags selectors prices active bankSrc width : ℕ}

variable {γ γ' io : ℕ} {η time : ℝ} {P : Twin.Engines enc η γ γ'}
variable {Bk : Twin.Book K r n} {perm : Bool → Equiv.Perm (Fin (cols r n))}
variable {hb : 2^H≤b}

def imprint (q zeroIdx : ℕ) (side : Bool) :=
  Cmd.seq (deck q side) (.seq (stamp q zeroIdx side) (Stripe.emit side))

def Gaps (s t : State b) (side : Bool) (addr d e : ℕ) :=
  ∀ z : Word b, (z.val<addr+beginAt side ∨ addr+beginAt side+48≤z.val) →
    (z.val<d ∨ e≤z.val) → t.mem z=s.mem z

set_option maxHeartbeats 1250000 in
theorem imprint_exec (Y : Fields P Bk s H perm)
    (read : Ports s side tags selectors prices active bankSrc)
    (m : Mark s addr r width H N g line start amount)
    (depth : s.reg 138=word b H) (table : s.reg 234=word b io)
    (lane : C.L=2^H) (hb : 2^H≤b) (lt : start<2^b)
    (mb : M=hmeta addr width b r N g line bankSrc side)
    (pb : B=panel enc C addr width r N g line side charge)
    (geo : Stripe.Geom M B side addr amount)
    (src : Stripe.Tape s (tags+start) (selectors+start) prices active d B.planes amount xs)
    (low : d≤addr) (gap : addr+beginAt side+48≤B.table) :
    ∃ t j, Exec (imprint q (enc 0).val side) s j t ∧
      j≤233+Stripe.cost B.planes amount B.slots.k ∧
      Single M B side addr amount (Bk.cache side).history.length
        (warp P perm H line N g io start side) xs t ∧
      (∀ i : Reg, survives i → t.reg i=s.reg i) ∧ Gaps s t side addr B.table (tail M B) := by
  have top := geo.top
  have mid := geo.mid
  obtain ⟨u,go,ws,fr,pins⟩ := deck_exec Y m.mark m.seam m.slab m.limit m.dyadic depth
    table m.first hb lt side (by omega)
  obtain ⟨v,step,seed,fr',pins'⟩ :=
    stamp_exec (charge:=charge) enc (read.keep pins) (m.keep pins) lane (by omega)
  rw [←mb,←pb] at seed
  have ws' := Cross.write_frame (t:=v) ws
    (by change addr+beginAt side+32+16<2^b;omega)
    (fun z hz _ => fr' _ (.inr (by omega)))
  have same (z : Word b) (hz : z.val<addr+beginAt side ∨ addr+beginAt side+48≤z.val) :
      v.mem z=s.mem z := by
    rw [fr' z (by omega),fr z (by omega)]
  have source : Stripe.Tape v (tags+start) (selectors+start) prices active B.table B.planes
      amount xs := fun i hi => (src i hi).keep (by omega) (by omega)
        (fun z hz => same _ (.inl (by omega)))
  have pre := ((m.keep pins).keep pins').mark
  obtain ⟨t,j,run,cost,single,keep,mem⟩ := masked geo pre seed ws' source gap
  refine ⟨_,_,.seq go (.seq step run),by omega,single,?_,?_⟩
  · intro i ok
    exact (keep _ (by unfold survives at ok;omega)).trans ((pins' i ok).trans (pins i ok))
  · intro z hz ht
    exact (mem _ (by omega) ht).trans (same _ hz)

end WMI.Search.Build.Band.Clinic
