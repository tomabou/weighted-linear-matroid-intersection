import WMI.TensorGeometry
import WMI.CostWideFull

/-! End-to-end construction of sorted tensor input on the wide branch.
This stops at the input to ordered row elimination, not its output. -/
namespace WMI.TensorPrune.SortedInput

open WMI.RAM WMI.Packed WMI.Contract WMI.Cold
open WMI.Cost

variable {F : Type} [Field F] {b q r n d : ℕ}

def code (e : F ≃ Fin q) (d : ℕ) : Cmd :=
  .seq (Radix.sortCode d) (.seq (Setup.code q) (Input.code e))

structure Result (e : F ≃ Fin q) (a : Problem F r n) (s t : State b)
    (ord : Equiv.Perm (Fin n)) : Prop where
  ordered : Antitone (a.weight ∘ ord)
  stable : ∀ i j : Fin n, i ≤ j → a.weight (ord i) = a.weight (ord j) → ord i ≤ ord j
  labels : ∀ j : Fin n, t.mem (word b ((Radix.layout r n).src+j.val)) = word b (ord j).val
  frame : ∀ z : Word b, z.val < Radix.frameEnd r n → t.mem z=s.mem z
  tensors : let g := Setup.layout q r n
    ∀ i j : Fin r, ∀ p < Input.packets g n, ∀ lane : Fin b,
      lane.val<g.lanes → ∀ hp : p*g.lanes+lane.val<n,
      Enc (Image.codec e) t (word b (Input.tensorAddr g q r n i.val j.val p)) lane
        (a.left i (ord ⟨p*g.lanes+lane.val,hp⟩) * a.right j (ord ⟨p*g.lanes+lane.val,hp⟩))

theorem exec (e : F ≃ Fin q) (a : Problem F r n) (s : State b)
    (P : Program) (expo : ℕ) (he : Radix.sortExponent d ≤ expo)
    (ha : a.admissible d) (h : Prepare.Inv e a d (n+r) s)
    (hwidth : b = wordBits (Cold.factor P q d expo) n)
    (hwide : r ≤ n.log2*n.log2)
    (hspace : (q+8)*(n+2)^3 < 2^b) :
    ∃ t ord k, Exec (code e d) s k t ∧
      k+1 ≤ (150*d+355+40*q+12*(35+Tape.cost (Image.codec e)))*n*r*Nat.sqrt r ∧
      Result e a s t ord := by
  have hn : 0<n := ha.1.trans_le ha.2.1
  obtain ⟨_,_,hcap,_,hq⟩ := Cold.uniform e a P d expo ha.2.1 ha.2.2.1
  rw [←hwidth] at hcap hq
  have hs : scratch r n < 2^b := by omega
  have hR₂ : 2*r < 2^b := by
    have hr := ha.2.1
    unfold scratch right left at hs
    nlinarith
  have hn₂ : n<2^b := by unfold scratch right left at hs; omega
  have hproom : (n+1)*(n+1)<2^b := by
    have hh : (n+1)*(n+1)≤(q+8)*(n+2)^3 := calc
      _ ≤ (n+2)*(n+2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (n+2)^3 := by
        rw [← pow_two, pow_succ]
        exact Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    exact hh.trans_lt hspace
  have hb : 1<2^b := by omega
  have hwL : r.sqrt≤b := by
    have hlog := Radix.common_span P q d expo n he
    rw [←hwidth] at hlog
    have h1 : n.log2 ≤ Radix.baseBits n*Radix.passes d := by
      unfold Radix.baseBits Radix.passes
      nlinarith
    have h2 : r.sqrt≤n.log2 := by
      have hl := Nat.sqrt_le_sqrt hwide
      rwa [Nat.sqrt_eq] at hl
    exact h2.trans (h1.trans hlog)
  obtain ⟨u,ord,hu,ho⟩ := Radix.prepared_sort P expo he ha h hwidth
  have cold (p : ℕ) (hp : p<scratch r n) :
      u.mem (word b p) = (initial (b := b) (inputWords e a)).mem (word b p) := by
    have hp' : (word b p).val < scratch r n := by rw [word_exact (hp.trans hs)]; exact hp
    exact (ho.frame _ (by unfold Radix.frameEnd; omega)).trans (h.frame _ (Or.inl hp'))
  have hraw (p : ℕ) (hp : p<scratch r n) (x : ℕ) (hx : (inputWords e a)[p]? = some x) :
      u.mem (word b p) = word b x := by
    rw [cold p hp]
    change word b ((inputWords e a)[(word b p).val]?.getD 0) = _
    rw [word_exact (hp.trans hs),hx]
    rfl
  have hRows := hraw 0 (by unfold scratch right left; omega) r (header e a).1
  have hCols := hraw 1 (by unfold scratch right left; omega) n (header e a).2
  obtain ⟨k,v,hv,hk,gABI,hvMem⟩ :=
    Setup.setup_exec ha.1 ha.2.1 hRows hCols ho.pointer hproom hq
  let g := Setup.layout q r n
  have hleft (i : Fin r) (j : Fin n) :
      v.mem (word b (g.src+i.val*n+j.val)) = word b (e (a.left i j)).val := by
    rw [hvMem]
    have hc := cell_lt i j
    have hh : left n + cell i j < scratch r n := by
      unfold scratch right
      omega
    simpa [g,Setup.layout,cell,Nat.add_assoc] using hraw _ hh _ (left_cell e a i j)
  have hright (i : Fin r) (j : Fin n) :
      v.mem (word b (g.src+(r+i.val)*n+j.val)) = word b (e (a.right i j)).val := by
    rw [hvMem]
    have hc := cell_lt i j
    change u.mem (word b (left n+(r+i.val)*n+j.val)) = _
    rw [Nat.add_mul]
    have hh : right r n + cell i j < scratch r n := by unfold scratch; omega
    simpa [right,cell,Nat.add_assoc] using hraw _ hh _ (right_cell e a i j)
  have hroom : Input.Room b q r n g := by
    refine ⟨?_,?_,?_,?_,(Setup.size_upper (q := q) ha.1 ha.2.1).trans hspace.le,
      hn₂,hR₂,hq,Nat.sqrt_pos.mpr ha.1,hwL⟩
    · dsimp [g,Setup.layout,Input.packets,Radix.layout]
      unfold scratch right
      rw [Nat.two_mul,Nat.add_mul]
      omega
    · rfl
    · rfl
    · rfl
  obtain ⟨t,ht,hf,hT⟩ :=
    Input.construct_exec e a g v ord gABI hroom
      (fun j => hvMem ▸ ho.order j) hleft hright
  refine ⟨t,ord,Radix.sortClocks n d+(k+(Input.bill e g r n-1)),
    .seq hu (.seq hv ht),?_,⟨ho.antitone,ho.stable,?_,?_,hT⟩⟩
  · have hsrt := Radix.sortClocks_le hn d
    have hparts := Rows.parts_le (n := n) (Nat.sqrt_pos.mpr ha.1)
    have hsqrt := (Nat.sqrt_le_self r).trans ha.2.1
    have hK : k ≤ 45*n := by omega
    have hI := Input.wide_bill e (g := g) ha.1 ha.2.1 rfl
    have hbill : 0<Input.bill e g r n := by unfold Input.bill; omega
    have hbase : n ≤ n*r*Nat.sqrt r := by
      calc
        n ≤ n*r := Nat.le_mul_of_pos_right _ ha.1
        _ ≤ n*r*Nat.sqrt r := Nat.le_mul_of_pos_right _ (Nat.sqrt_pos.mpr ha.1)
    have hbase' := Nat.mul_le_mul_left (150*d+245) hbase
    rw [show Radix.sortClocks n d+(k+(Input.bill e g r n-1))+1 =
      Radix.sortClocks n d+k+Input.bill e g r n by omega]
    have hsum : Radix.sortClocks n d+k ≤ (150*d+245)*n := by
      rw [Nat.add_mul]
      nlinarith only [hsrt,hK]
    calc
      _ ≤ (150*d+245)*n + (110+40*q+12*(35+Tape.cost (Image.codec e)))*n*r*Nat.sqrt r :=
        Nat.add_le_add hsum hI
      _ ≤ (150*d+245)*(n*r*Nat.sqrt r) +
          (110+40*q+12*(35+Tape.cost (Image.codec e)))*n*r*Nat.sqrt r :=
        Nat.add_le_add_right hbase' _
      _ = _ := by ring
  · intro j
    rw [hf _ (Or.inl ?_),hvMem,ho.order]
    dsimp [g,Setup.layout]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by have := j.isLt; omega)
  · intro z hz
    rw [hf _ (Or.inl ?_),hvMem,ho.frame _ hz]
    dsimp [g,Setup.layout,Radix.frameEnd,Radix.layout] at *
    omega


private theorem q_bound (q : ℕ) : q+8 ≤ 2^(q+4) := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [Nat.succ_add,pow_succ]
    omega

/-- One fixed code on the prepared wide-branch ABI. Positions, floor square
root lane width, number of packets and all scratch geometry are computed by
that code, not passed as size-dependent advice. -/
theorem compiled (e : F ≃ Fin q) (a : Problem F r n) (s : State b)
    (P : Program) (expo : ℕ) (he : Radix.sortExponent d ≤ expo)
    (he' : q+7 ≤ expo)
    (ha : a.admissible d) (h : Prepare.Inv e a d (n+r) s)
    (hwidth : b = wordBits (Cold.factor P q d expo) n)
    (hwide : r ≤ n.log2*n.log2) (pc : (code e d).span < 2^b) :
    ∃ t ord k, RAM.run (compile (code e d)) k (word b 0) s = some t ∧
      k ≤ (150*d+355+40*q+12*(35+Tape.cost (Image.codec e)))*n*r*Nat.sqrt r ∧
      Result e a s t ord := by
  obtain ⟨_,_,hcap,_,_⟩ := Cold.uniform e a P d expo ha.2.1 ha.2.2.1
  rw [←hwidth] at hcap
  have hs : (q+8)*(n+2)^3 < 2^b := lt_of_le_of_lt (b := scratch r n+(n+2)^expo)
    (calc
      _ ≤ (n+2)^(q+4)*(n+2)^3 := Nat.mul_le_mul_right _ ((q_bound q).trans
        (Nat.pow_le_pow_left (by omega) _))
      _ = (n+2)^(q+7) := by rw [←pow_add]
      _ ≤ (n+2)^expo := Nat.pow_le_pow_right (by omega) he'
      _ ≤ _ := Nat.le_add_left _ _) hcap
  obtain ⟨t,ord,k,hE,hk,hR⟩ := exec e a s P expo he ha h hwidth hwide hs
  exact ⟨t,ord,k+1,hE.run_compile pc,hk,hR⟩

end WMI.TensorPrune.SortedInput
