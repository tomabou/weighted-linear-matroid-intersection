import WMI.GXWaveRAM

/-!
# Restart entry and exit with explicit control register preservation

The rank comes from the same register as the paired pivot ABI.
Sentinel, fuel, threshold and guard are all computed by the command.
Registers 52..56 are the five backup cells for the duration of this
restart; the selector's 90..94 are intentionally not used here.
-/
namespace WMI.GX.Net.Physical.Book.Dispatch
open WMI.RAM WMI.GX.Bits WMI.GX.Dist Desc Lane Lane.Stream WMI.PivotCache.Bank

variable {E K : Type} {r b : ℕ} {g : Book E K r b} {s t : State b}

def boot : List Op := [
  .mov 52 100,.mov 53 101,.mov 54 102,.mov 55 103,.mov 56 104,.lit 88 0,
  .lit 59 5,.alu .mul 89 59 102,.lit 58 1,.alu .add 89 89 58,
  .alu .mul 57 59 89,.lit 58 4,.alu .mul 58 58 102,.alu .add 57 57 58,.mov 58 57]

def restore : List Op := [.mov 100 52,.mov 101 53,.mov 102 54,.mov 103 55,.mov 104 56]

def packed := Cmd.seq (block boot) (.seq programWave (block restore))

theorem boot_limit (rank : s.reg 102 = word b r) (bound : 29*r+5 < 2^b) :
    Limit (execute boot s) r (5*(5*r+1)+4*r) 0 := by
  have stop : ((execute boot s).reg 89).val = 5*r+1 := by
    change (Bin.eval .add (Bin.eval .mul (word b 5) (s.reg 102)) (word b 1)).val = _
    rw [Bin.eval,Bin.eval,rank,word_exact (by omega : 5 < 2^b),word_exact (by omega : r < 2^b),
      word_exact (by omega : 5*r < 2^b),word_exact (by omega : 1 < 2^b),word_exact (by omega)]
  have fuel : ((execute boot s).reg 57).val = 5*(5*r+1)+4*r := by
    change (Bin.eval .add (Bin.eval .mul (word b 5) ((execute boot s).reg 89))
      (Bin.eval .mul (word b 4) (s.reg 102))).val = _
    rw [Bin.eval,Bin.eval,Bin.eval,rank,stop,word_exact (by omega : 5 < 2^b),
      word_exact (by omega : 4 < 2^b),word_exact (by omega : r < 2^b),
      word_exact (by omega : 5*(5*r+1) < 2^b),word_exact (by omega : 4*r < 2^b),word_exact (by omega)]
  refine ⟨fuel,stop,?_⟩
  change (execute boot s).reg 57 ≠ _ ↔ _
  rw [ne_eq,Fin.ext_iff,fuel,word_val,Nat.zero_mod]
  omega

theorem boot_header (h : Select.Header g s) : Select.Header g (execute boot s) := by
  refine ⟨h.big,h.stride,?_,?_,?_,h.width,h.bits,h.time⟩
  · rintro ⟨i,j⟩; cases i <;> cases j <;> exact h.data _
  · rintro ⟨i,j⟩; cases i <;> cases j <;> exact h.start _
  · rintro ⟨i,j⟩; cases i <;> cases j <;> exact h.count _

theorem keep_pin (fr : Pinned (execute boot s) t) (u : Reg)
    (hu : 17 < u.val ∧ u.val < 52 ∨ 59 < u.val ∧ u.val < 63 ∨ 76 < u.val ∧ u.val < 88 ∨
      u.val = 99 ∨ 138 < u.val ∧ u.val < 220 ∨ 223 < u.val) :
    (execute restore t).reg u = s.reg u := by
  have ne (j : Reg) (hj : 52 ≤ j.val ∧ j.val ≤ 59 ∨ j.val = 88 ∨ j.val = 89 ∨
      100 ≤ j.val ∧ j.val ≤ 104) : u ≠ j := by rintro rfl;omega
  have pre : (execute boot s).reg u = s.reg u := by
    apply WMI.Packed.Rows.saved (block_exec _ _)
    simp [WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,block,boot,
      ne 52 (by decide),ne 53 (by decide),ne 54 (by decide),ne 55 (by decide),ne 56 (by decide),
      ne 57 (by decide),ne 58 (by decide),ne 59 (by decide),ne 88 (by decide),ne 89 (by decide)]
  have post : (execute restore t).reg u = t.reg u := by
    apply WMI.Packed.Rows.saved (block_exec _ _)
    simp [WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,block,restore,ne 100 (by decide),
      ne 101 (by decide),ne 102 (by decide),ne 103 (by decide),ne 104 (by decide)]
  rw [post,fr _ (by unfold CoreReg;omega),pre]

theorem controls (fr : Pinned (execute boot s) t) : Controls s (execute restore t) := by
  intro j hj
  simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|h
  · exact fr 52 (by unfold CoreReg;decide)
  · exact fr 53 (by unfold CoreReg;decide)
  · exact fr 54 (by unfold CoreReg;decide)
  · exact fr 55 (by unfold CoreReg;decide)
  · exact fr 56 (by unfold CoreReg;decide)
  · apply keep_pin fr
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

variable [Field K] [DecidableEq E] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {q : c.At} {X Y : Labels E r} {Δ : ℕ}

theorem boot_deck (h : Deck g q X Y s) : Deck g q X Y (execute boot s) := by
  have eq (a j) : addr (execute boot s) a j = addr s a j := by
    rcases a with ⟨i,k⟩;cases i <;> cases k <;> rfl
  refine ⟨?_,fun a j hj => ?_,?_⟩
  · rintro ⟨i,j⟩;cases i <;> cases j <;> exact h.output _
  · rw [eq]; exact h.low a j hj
  · intro a j v hv
    have hj : j < (g.group a).length := by
      by_contra! hn;rw [List.getElem?_eq_none hn] at hv;contradiction
    rw [eq]
    exact (h.cards _ _ _ hv).keep (Still.of_mem rfl) (h.low _ _ hj)

structure Prepared (g : Book E K r b) (q : c.At) (X Y : Labels E r)
    (s : State b) : Prop where
  fits : g.Fit
  header : Select.Header g s
  deck : Deck g q X Y s
  rank : s.reg 102 = word b r
  bound : 29*r+5 < 2^b
  dist : Mate.Image g.directory s (Net.initial q)
  pending : ∀ a, g.Live a s ∅

variable [DecidableEq K] [Fintype E]

def Result (g : Book E K r b) (q : c.At) (X Y : Labels E r) (s t : State b) :=
  Controls s t ∧ Outer g s t ∧
    (∀ u : Reg, 138 < u.val ∧ u.val < 220 ∨ 223 < u.val → t.reg u = s.reg u) ∧
    Mate.Image g.directory t (Dist.run (edges q X Y g.labels) (Net.initial q) (Fintype.card (V E r)))

theorem solve (net : Network g q X Y Δ) (h : Prepared g q X Y s) :
    let ws := (physicalWaves q X Y g.left g.right g.labels).1
    ∃ k t, Exec packed s k t ∧ k ≤ (ws.map (charge g q)).sum + 21 ∧ Result g q X Y s t := by
  intro ws
  have start : Running g q X Y (execute boot s) ⟨0,Net.initial q,∅⟩ :=
    ⟨h.fits,boot_header h.header,boot_deck h.deck,rfl,h.dist,h.pending⟩
  obtain ⟨k,t,e,hk,fr,st,img⟩ := searched net start (boot_limit h.rank h.bound)
  refine ⟨_,execute restore t,.seq (block_exec _ _) (.seq e (block_exec _ _)),?_,
    controls fr,st,fun j hj => keep_pin fr j (by omega),img⟩
  have l₁ : boot.length = 15 := rfl
  have l₂ : restore.length = 5 := rfl
  change k ≤ (ws.map (charge g q)).sum + 1 at hk
  omega

end WMI.GX.Net.Physical.Book.Dispatch
