import WMI.CostRadixSetup

/-!
# Stable descending radix sorting of all original signed weights

A single fixed program for each degree d, with 2d+2 passes at radix
B=2^(1+floor(log₂ n)). The original matrices and any prepared objective
tape are framed. The finished tape is at the initial source address;
output values are a bijective order of the original labels.
-/
namespace WMI.Cost.Radix
open WMI.RAM WMI.Contract WMI.Cold

variable {F : Type} {q r n d b : ℕ} {a : Problem F r n} {e : F → Fin q}
variable {s t : State b}

def sortCode (d : ℕ) := Cmd.seq (prepareCmd d) (.seq encodeCmd (.seq (block boot) (schedule (passes d))))
def sortClocks (n d : ℕ) := (d+23+4*n.log2)+(16*n+6)+2+(clocks n (base n)+4)*passes d

theorem sortClocks_le (hn : 0 < n) (d : ℕ) : sortClocks n d ≤ (150*d+200)*n := by
  have hbase := base_le hn
  have hl := Nat.log2_le_self n
  have hp := Nat.mul_le_mul_right n (show d ≤ 150*d by omega)
  have hw : clocks n (base n)+4 ≤ 71*n := by unfold clocks;omega
  have ht := Nat.mul_le_mul_right (passes d) hw
  unfold sortClocks passes at *
  nlinarith

def frameEnd (r n : ℕ) := scratch r n+n+r

structure SortInput (s : State b) (a : Problem F r n) (d : ℕ) : Prop where
  rows : s.mem (word b 0) = word b r
  cols : s.mem (word b 1) = word b n
  weights : ∀ j : Fin n, s.mem (word b (2+j.val)) = word b (encodeInt (a.weight j))
  fits : ∀ j, (a.weight j).natAbs ≤ (n+2)^d

structure SortOutput (start t : State b) (a : Problem F r n) (ord : Equiv.Perm (Fin n)) : Prop where
  order : ∀ j, t.mem (word b ((layout r n).src+j.val)) = word b (ord j).val
  antitone : Antitone (a.weight ∘ ord)
  stable : ∀ i j : Fin n, i ≤ j → a.weight (ord i) = a.weight (ord j) → ord i ≤ ord j
  pointer : t.reg 132 = word b (layout r n).src
  frame : ∀ z : Word b, z.val < frameEnd r n → t.mem z = start.mem z

theorem prepared_input (h : Prepare.Inv e a d (n+r) s) (fits : ∀ j, (a.weight j).natAbs ≤ (n+2)^d)
    (hcap : scratch r n < 2^b) :
    SortInput s a d := by
  have hscratch : 1 < scratch r n := by unfold scratch right left;omega
  refine ⟨?_,?_,?_,fits⟩
  · rw [h.frame _ (.inl (by rw [word_exact (by omega)];omega))]
    change word b ((inputWords e a)[(word b 0).val]?.getD 0) = _
    rw [word_exact (by omega),(header e a).1]
    rfl
  · rw [h.frame _ (.inl (by rw [word_exact (by omega)];omega))]
    change word b ((inputWords e a)[(word b 1).val]?.getD 0) = _
    rw [word_exact (by omega),(header e a).2]
    rfl
  · intro j
    have haddr : 2+j.val < scratch r n := by unfold scratch right left;omega
    rw [h.frame _ (.inl (by rw [word_exact (by omega)];omega))]
    change word b ((inputWords e a)[(word b (2+j.val)).val]?.getD 0) = _
    rw [word_exact (by omega),weight_cell e a j]
    rfl

theorem sort_execution (input : SortInput s a d) (hr : 0 < r) (hn : r ≤ n)
    (space : scratch r n+(n+2)^(d+6) < 2^b) (hspan : baseBits n*passes d ≤ b) :
    ∃ t ord, Exec (sortCode d) s (sortClocks n d) t ∧ SortOutput s t a ord := by
  have hK : n < 2^b := by unfold scratch right left at space;omega
  have hh : baseBits n < b := by
    have hl : 1 ≤ baseBits n := by unfold baseBits;omega
    have h := Nat.mul_le_mul_left (baseBits n) (show 2 ≤ passes d by unfold passes;omega)
    omega
  have hbits : 1 < b := by unfold baseBits at hh;omega
  let G := layout r n
  let W := (n+2)^d
  let key (i : Fin n) : Word b := word b (bias W (a.weight i))
  obtain ⟨room,kroom⟩ := layout_room (W:=W) (hr.trans_le hn) space hn rfl hbits
  obtain ⟨u,hu,ha,hbit,h1,hW,hm⟩ := prep input.rows input.cols (W:=W) (d:=d) rfl hK hh
  have seed : InputKeys u G W a :=
    ⟨h1,hW,ha.src,ha.keys,ha.rows,fun i => congrFun hm _ ▸ input.weights i,input.fits⟩
  obtain ⟨v,hv,enc⟩ := encode_execution seed kroom
  have g : ABI (execute boot v) G n (base n) (baseBits n*0) (base n-1) := by
    rw [Nat.mul_zero]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first
      | exact (preserved hv (by decide)).trans ha.radix
      | exact (preserved hv (by decide)).trans ha.rows
      | exact (preserved hv (by decide)).trans ha.src
      | exact (preserved hv (by decide)).trans ha.dst
      | exact (preserved hv (by decide)).trans ha.count
      | exact (preserved hv (by decide)).trans ha.keys
      | exact (preserved hv (by decide)).trans ha.shift
      | exact (preserved hv (by decide)).trans ha.mask
      | rfl
  have hbit' : (execute boot v).reg 190 = word b (baseBits n) := (preserved hv (by decide)).trans hbit
  have hres : StableResidue key id (base n) 0 := by intro i j hij;simp [Nat.mod_one]
  have htie : StableTies key id := fun _ _ h _ => h
  have hsp : baseBits n*(0+passes d) ≤ b := by rwa [Nat.zero_add]
  obtain ⟨t,y,ht,hA,_,sy,_,sorted,ties,bij,frame⟩ :=
    schedule_exec (j:=0) (h:=baseBits n) (xs:=id) (key:=key) g hbit' room
      (by unfold baseBits;omega) hsp (fun j => enc.labels j.val j.isLt) (fun j => enc.keys j j.isLt)
      hres htie Function.bijective_id
  have hlo : ∀ j, (key j).val < (base n)^(passes d) := by
    intro j
    have hf := kroom.fit
    have hh : bias W (a.weight j) ≤ 2*W := bias_bound (input.fits j)
    unfold key
    rw [word_exact (by omega)]
    exact hh.trans_lt (enoughDigits n d)
  have hy : Antitone (a.weight ∘ y) := by
    intro i j hij
    have hl := sorted hij
    rw [Nat.zero_add] at hl
    change (key (y i)).val % (base n)^passes d ≤ (key (y j)).val % (base n)^passes d at hl
    rw [Nat.mod_eq_of_lt (hlo (y i)),Nat.mod_eq_of_lt (hlo (y j))] at hl
    change a.weight (y j) ≤ a.weight (y i)
    have hᵢ : bias W (a.weight (y i)) ≤ 2*W := bias_bound (input.fits (y i))
    have hⱼ : bias W (a.weight (y j)) ≤ 2*W := bias_bound (input.fits (y j))
    have hf := kroom.fit
    change (word b (bias W (a.weight (y i)))).val ≤ (word b (bias W (a.weight (y j)))).val at hl
    rw [word_exact (by omega),word_exact (by omega)] at hl
    exact (bias_order (input.fits _) (input.fits _)).mp hl
  let ord := Equiv.ofBijective y bij
  have he : SortOutput s t a ord := by
    refine ⟨?_,hy,?_,?_,?_⟩
    · intro j
      change t.mem (word b ((layout r n).src+j.val)) = word b (y j).val
      simpa only [G,even_layout] using sy j
    · intro i j hij he
      exact ties i j hij (congrArg (fun w => word b (bias W w)) he)
    · simpa only [G,even_layout] using hA.src
    · intro z hz
      have hsrc : z.val < G.src := hz
      have hdst : z.val < G.dst := by simp only [G,layout,frameEnd] at *;omega
      have hcount : z.val < G.count := by simp only [G,layout,frameEnd] at *;omega
      have hkeys : z.val < G.keys := by simp only [G,layout,frameEnd] at *;omega
      exact (frame z (.inl hcount) (.inl hsrc) (.inl hdst)).trans
        ((enc.frame z (.inl hsrc) (.inl hkeys)).trans (congrFun hm _))
  rw [show sortClocks n d = (d+23+4*n.log2)+((16*n+6)+(2+(clocks n (base n)+4)*passes d)) by
    unfold sortClocks;omega]
  exact ⟨t,ord,Exec.seq hu (Exec.seq hv (Exec.seq (block_exec boot v) ht)),he⟩

/-- The sorter needs the degree of its radix schedule in the width
coefficient, not an input-adaptive bit length. -/
def sortExponent (d : ℕ) := 2*d+6

theorem common_span (P : Program) (q d expo n : ℕ) (hexp : sortExponent d ≤ expo) :
    baseBits n*passes d ≤ wordBits (Cold.factor P q d expo) n := by
  have hlog : baseBits n ≤ logUnit n := by
    unfold baseBits logUnit
    apply Nat.add_le_add_right
    by_cases hn : n=0
    · subst n; decide
    · by_contra! hc
      have ht := (Nat.log2_lt (by omega : n+2 ≠ 0)).mp hc
      exact (Nat.not_lt_of_ge (Nat.log2_self_le hn)) (by omega)
  have h₁ : passes d ≤ Cold.factor P q d expo := by
    unfold Cold.factor passes sortExponent at *
    have := Nat.le_max_right d expo
    omega
  unfold wordBits logUnit at *
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul h₁ hlog

variable [Field F]

theorem prepared_sort (P : Program) (expo : ℕ) (hExpo : sortExponent d ≤ expo)
    (ha : a.admissible d)
    (h : Prepare.Inv e a d (n+r) (s := s)) (hb : b = wordBits (Cold.factor P q d expo) n) :
    ∃ t ord, Exec (sortCode d) s (sortClocks n d) t ∧ SortOutput s t a ord := by
  obtain ⟨_,_,hspace,_,_⟩ := Cold.uniform e a P d expo ha.2.1 ha.2.2.1
  rw [←hb] at hspace
  have he : d+6≤expo := by unfold sortExponent at hExpo;omega
  have hcap : scratch r n+(n+2)^(d+6) < 2^b :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) he) _) hspace
  exact sort_execution (prepared_input h ha.2.2.1 ((Nat.le_add_right _ _).trans_lt hcap))
    ha.1 ha.2.1 hcap (hb ▸ common_span P q d expo n hExpo)

end WMI.Cost.Radix

