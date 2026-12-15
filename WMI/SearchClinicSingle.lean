import WMI.SearchStripeReady
import WMI.SearchNumericPins

/-!
# Exact footprint of a single stripe emission

In addition to the previous public envelope, record that terms in the
intervening gap (notably the two numerical decks) cannot be modified.
-/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Packed.Walk WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.PivotCache WMI.GX.Net.Lane
open WMI.Search.Gather
variable {b a p n l k q i j r d w g h o N H out start line target addr amount : ℕ}
variable {s t u v : State b} {side : Bool} {M : Meta} {B : Panel b}
variable {K : Type} [Field K] {enc : K ≃ Fin q} {C : Slots b} {T : Numeric.Warp}
variable {xs : ℕ → Stripe.Item} {charge : ℕ → ℕ → ℕ}


open Stripe

def tail (M : Meta) (B : Panel b) := M.targets+B.slots.k*(B.planes+1)

structure Single (M : Meta) (B : Panel b) (side : Bool) (addr n k : ℕ)
    (T : Numeric.Warp) (xs : ℕ → Stripe.Item) (s : State b) : Prop where
  record : Lanes.Written s (addr+beginAt side) (M.header B)
  data : Tiled s side B.table M.targets B.planes B.slots.L n B.slots.k xs
  deck : Numeric.Deck s side addr k B.slots.L n T

theorem Single.keep
    (built : Single M B side addr n k T xs s)
    (mid : B.table+2*n≤M.targets) (low : addr+beginAt side+48≤B.table)
    (fit : tail M B<2^b)
    (fr : ∀ z : Word b, (addr+beginAt side≤z.val ∧ z.val<addr+beginAt side+48 ∨
      B.table≤z.val ∧ z.val<tail M B) → t.mem z=s.mem z) :
    Single M B side addr n k T xs t := by
  unfold tail at fit
  refine ⟨Cross.write_frame built.record
    (by change addr+beginAt side+13<2^b;omega)
    (fun z h₁ h₂ => fr z (.inl (by change z.val<addr+beginAt side+13 at h₂;omega))),
    built.data.keep mid fit (fun z h₁ h₂ => fr z (.inr ⟨h₁,h₂⟩)),?_,?_⟩
  · exact Cross.write_frame built.deck.interval
      (by change addr+beginAt side+18+2<2^b;omega)
      (fun z h₁ h₂ => fr z (.inl (by change z.val<addr+beginAt side+18+2 at h₂;omega)))
  · exact Cross.write_frame built.deck.base
      (by change addr+beginAt side+32+16<2^b;omega)
      (fun z h₁ h₂ => fr z (.inl (by change z.val<addr+beginAt side+32+16 at h₂;omega)))

theorem masked
    (geo : Geom M B side addr n) (pin : s.reg 92=word b addr)
    (src : Lanes.Written s (addr+beginAt side+13) (seed M B a p q h n))
    (deck : Lanes.Written s (addr+beginAt side+32) (T.words k))
    (tape : Tape s a p q h B.table B.planes n xs)
    (low : addr+beginAt side+48≤B.table) :
    ∃ t j, Exec (emit side) s j t ∧ j≤90+Stripe.cost B.planes n B.slots.k ∧
      Single M B side addr n k T xs t ∧
      (∀ i : Reg, i.val≤92 ∨ 134 < i.val → t.reg i=s.reg i) ∧
      ∀ z : Word b, (z.val<addr+beginAt side ∨ addr+beginAt side+13≤z.val) →
        (z.val<B.table ∨ tail M B≤z.val) → t.mem z=s.mem z := by
  let v := execute (init side) (execute (read side) s)
  obtain ⟨pre,payload,mem,keep⟩ := map_seed pin src
  have mid := geo.mid
  have high := geo.top
  have cells : Tape v a p q h B.table B.planes n xs :=
    fun i hi => (tape i hi).keep le_rfl (by omega) (fun z _ => congrFun mem z)
  obtain ⟨u,j,go,price,bank,frame,tile⟩ :=
    run pre cells geo.width geo.word geo.lane geo.size mid high geo.count
  obtain ⟨header,fr,pass⟩ := Stripe.materialize payload go
    (by rw [← Nat.zero_add B.slots.k];exact bank.done) bank.one (by omega)
  have prior := Numeric.deck_seed src deck
  let t := execute store u
  have same (z : Word b) (hz : z.val<addr+beginAt side ∨ addr+beginAt side+13≤z.val)
      (ht : z.val<B.table ∨ tail M B≤z.val) : t.mem z=s.mem z := by
    unfold tail at ht
    exact (fr _ hz).trans ((frame z (by omega) (by omega)).trans (congrFun mem z))
  refine ⟨_,_,.seq (block_exec _ _) (.seq (block_exec _ _) (.seq go (block_exec _ _))),
    ?_,⟨header,tile.keep mid high (fun z hz _ => fr z (.inr (by omega))),?_,?_⟩,?_,same⟩
  · change 57+(7+(j+26))≤_;omega
  · exact Cross.write_frame prior.interval (by change addr+beginAt side+18+2<2^b;omega)
      (fun z h₁ h₂ => same z (.inr (by omega)) (.inl
        (by change z.val<addr+beginAt side+18+2 at h₂;omega)))
  · exact Cross.write_frame prior.base (by change addr+beginAt side+32+16<2^b;omega)
      (fun z h₁ h₂ => same z (.inr (by omega)) (.inl
        (by change z.val<addr+beginAt side+32+16 at h₂;omega)))
  · intro i ok
    exact (pass _ (by rintro rfl;omega)).trans ((Stripe.saved go _ (by omega)).trans (keep _ ok))

end WMI.Search.Build.Band.Clinic
