import WMI.SearchSeekSweep
import WMI.SearchPriceBreaks
import WMI.SearchBandScan

/-! # A bounded footprint for the predecessor tables and the indexed cut stream -/
namespace WMI.Search.Build.Band.Seek
open WMI.RAM WMI.Search.Cut WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {b r n H k l x j : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache WMI.PivotCache.Seed
variable {side : Bool} {C : Slots b} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
variable {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
open WMI.GX.Net.Priority.Stage
variable {w : ℕ} {v₀ v₁ : Node}
variable {a p q h d e u g m cut best here old upper : ℕ} {s t : State b} {X : Axis A side w}
variable {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)} {Bk : Twin.Book K r n}
variable {hb : 2^H≤b}
open WMI.Search.Gather

open WMI.Search.LeafCursor
variable {G : Grid b} {ds : List ℕ} {pts : List Native.Point}

def trimmed (G : Grid b) (pts : List Native.Point) :=
  pts.filter (fun x => decide (x.tag<G.n))

omit [DecidableEq K] in
theorem transfer (mode : ModeImage G s d A ds pts)
    (fit : d≤2^b) (lo : d≤e)
    (fr : ∀ z : Word b, z.val<d → t.mem z=s.mem z) :
    ModeImage G t e A ds (trimmed G pts) := by
  have mr := mode.ranks
  have mm := mode.modes
  refine ⟨?_,?_,mode.tags,mode.small,by omega,by omega⟩
  · intro x hx
    obtain ⟨mem,lt⟩ := List.mem_filter.mp hx
    have sz := Nat.mul_le_mul_left 32 (Nat.succ_le_of_lt (of_decide_eq_true lt))
    obtain ⟨c,h₁,h₂,h₃,h₄⟩ := mode.written x mem
    have bit : x.side.toNat≤1 := by cases x.side <;> decide
    have eq (j : ℕ) (hj : j<d) := fr (word b j) (by rwa [word_exact (by omega)])
    refine ⟨c,h₁,h₂,h₃,?_⟩
    unfold ModeRAM.Out at h₄ ⊢
    rw [eq _ (by omega),eq _ (by omega),eq _ (by omega),eq _ (by omega),
      eq _ (by omega),eq _ (by omega),eq _ (by omega),eq _ (by omega)]
    exact h₄
  · intro i z; exact List.mem_filter.mpr ⟨mode.coverage _ _,decide_eq_true (mode.tags z)⟩

theorem ready (mode : ModeImage G s d A ds pts)
    (src : Stripe.Tape s a p q h d (planes r) w X.items)
    (lo : a+w≤d) (lo' : p+w≤d) :
    Tape X s a p h (G.ranks+17+side.toNat) d :=
  from_mode mode src lo lo' (fun i hi =>
    rank_high (in_supply.mpr (.inr (.inr (X.hits i hi).present))))

theorem input {top : ℕ} (cuts : Cuts.Image s a p h ds) (br : Breaks G ds top)
    (limit : top<2^b) : Input s a (2^G.height) G.cut := by
  refine ⟨?_,?_,br.mono⟩
  · intro i hi
    rw [br.at_index hi]
    exact (cuts.index i (by rwa [br.length])).1
  · intro i hi
    rw [br.at_index hi]
    exact (br.ceiling _ (List.getElem_mem _)).trans_lt limit

variable {count : ℕ} {keys : ℕ → ℕ}

theorem Input.keep (data : Input s a count keys) (fit : d≤2^b) (low : a+2*count≤d)
    (fr : ∀ z : Word b, z.val<d → t.mem z=s.mem z) :
    Input t a count keys := by
  refine ⟨?_,data.small,data.inc⟩
  intro i hi
  exact (fr _ (by rw [word_exact (by omega)];omega)).trans (data.atRank i hi)

end WMI.Search.Build.Band.Seek
