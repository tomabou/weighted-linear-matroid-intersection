import WMI.CostProfileOrder

/-!
# Profile producer reduces to the actual tensor selector only

The external selection contract is for physical indices in sorted-rank
coordinates, with the replacement proof on those very columns. Sorting,
original-label conversion, collision-free gather readiness and all
linear overhead are discharged by fixed native code.
-/
namespace WMI.Cost.ProfileOrder
open WMI.RAM WMI.Contract WMI.Cold WMI.TensorPrune
noncomputable section

variable {F : Type} [Field F] {b q r n d P G : ℕ} {a : Problem F r n}
variable {e : F → Fin q} {s t start : State b} {ord : Equiv.Perm (Fin n)} {keep : Finset (Fin n)}

structure Selection (start s : State b) (ord : Equiv.Perm (Fin n)) (keep : Finset (Fin n))
    (lab : Fin keep.card ≃ Wide.Kept keep) (r P G : ℕ) : Prop where
  chosen : Input s P ord (Subtype.val ∘ lab) r
  room : Room b r n keep.card P
  dest : s.reg 192 = word b G
  gather : Gather.Room b r n keep.card P G
  preserved : ∀ a : Word b, a.val < Radix.frameEnd r n → s.mem a = start.mem a

theorem selected_finish {lab : Fin keep.card ≃ Wide.Kept keep}
    (h : Selection start s ord keep lab r P G)
    (rows : start.mem (word b 0) = word b r) (cols : start.mem (word b 1) = word b n) :
    ∃ t, Exec code s (clocks keep.card) t ∧
      WideImage.Profiled (r:=r) start t P G (reorder ord lab) := by
  obtain ⟨t,ht,q⟩ := execution h.chosen h.room
  have hf := h.room.fit
  have hp := h.gather.original
  have hs : 1 < Radix.frameEnd r n := by unfold Radix.frameEnd scratch right left;omega
  have keepMem (z : Word b) (hz : z.val < Radix.frameEnd r n) : t.mem z = start.mem z :=
    (q.frame _ (.inl (by exact Nat.le_of_lt (hz.trans_le hp)))).trans (h.preserved z hz)
  have he := same_card ord keep
  refine ⟨t,ht,⟨⟨q.profileReg.trans h.chosen.profileReg,q.outputReg.trans h.dest,?_,?_,?_,?_⟩,?_,keepMem⟩⟩
  · rw [keepMem _ (by rw [word_exact (by omega)];omega),rows]
  · rw [keepMem _ (by rw [word_exact (by omega)];omega),cols]
  · rw [q.frame _ (.inl (by rw [word_exact (by omega)])),h.chosen.count,he]
  · intro j
    let j' := finCongr he j
    have hv : j'.val=j.val := rfl
    have hh := q.done j' j'.isLt
    change t.mem (word b (Gather.selected P j.val)) = word b ((reorder ord lab j).val)
    exact hh
  · rw [he]
    exact h.gather

/-- Selector sees the actual fixed order at the finished index tape.
It must leave the profile count/labels in resident scratch and prove
the replacement property in those sorted coordinates. Every other
producer step below is already implemented. -/
def Selector (e : F → Fin q) (a : Problem F r n) (d b : ℕ) (sieve : Cmd) (budget : ℝ) :=
  ∀ {start s : State b} {ord : Equiv.Perm (Fin n)},
    Prepare.Inv e a d (n+r) start →
    Radix.SortOutput start s a ord →
    ∃ t k keep P G, ∃ lab : Fin keep.card ≃ Wide.Kept keep,
      Exec sieve s k t ∧ (k:ℝ) ≤ budget ∧ keep.card ≤ r^2 ∧
      ReplacementProfile (columns a.left ord) (columns a.right ord) (a.weight ∘ ord) keep ∧
      Selection start t ord keep lab r P G

def producerCode (d : ℕ) (sieve : Cmd) :=
  Cmd.seq (Radix.sortCode d) (.seq sieve code)

/-- Exact linear sorting and compact relabel clocks are charged around
the parameterized selection command. The outer profile producer can
use this theorem directly; no extra Θ(n log n) sorting factor. -/
theorem producer (ha : a.admissible d) (Q : Program) (expo : ℕ)
    (he : Radix.sortExponent d ≤ expo) (hb : b = wordBits (Cold.factor Q q d expo) n)
    {sieve : Cmd} {budget : ℝ} (hs : Selector e a d b sieve budget) :
    WideOuter.Producer e a d b (producerCode d sieve)
      (budget + (Radix.sortClocks n d:ℝ) + (clocks (r^2):ℝ)) := by
  intro s h
  obtain ⟨u,ord,hu,hord⟩ := Radix.prepared_sort Q expo he ha h hb
  obtain ⟨v,steps,S,P,G,lab,hv,hd,hw,hprof,hSel⟩ := hs h hord
  have hsp : scratch r n < 2^b := by
    have h := hSel.gather.original
    have h' := hSel.room.fit
    omega
  have raw := Radix.prepared_input h ha.2.2.1 hsp
  obtain ⟨t,ht,img⟩ := selected_finish hSel raw.rows raw.cols
  refine ⟨t,_,S.map ord.toEmbedding,P,G,reorder ord lab,Exec.seq hu (Exec.seq hv ht),?_,?_,
    profile_pull hprof,img⟩
  · have hclock : (clocks S.card:ℝ) ≤ (clocks (r^2):ℝ) := by
      have : clocks S.card ≤ clocks (r^2) := by unfold clocks;omega
      exact_mod_cast this
    push_cast
    linarith
  · rw [same_card];exact hw

end
end WMI.Cost.ProfileOrder

