import WMI.CostRadixStable

/-!
# Counting and exclusive-prefix bytecode for stable radix

The routines realize mathematical counts over the exact input sequence.
All recycled scratch data are cleared by the charged initial pass.
-/
namespace WMI.Cost.Radix
open WMI.RAM WMI.Contract

variable {b n B off mask : ℕ} {s t start : State b} {P : Layout}
variable {xs : Fin n → Fin n} {key : Fin n → Word b}

def digitAt (off mask : ℕ) (xs : Fin n → Fin n) (key : Fin n → Word b) (j : ℕ) : ℕ :=
  if h : j<n then dig off mask (key (xs ⟨j,h⟩)) else 0

def Tallies (s : State b) (P : Layout) (B : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ j < B, s.mem (word b (P.count+j)) = word b (c j)

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,←Nat.add_mod]

theorem read_by_index {i : ℕ} (h : ABI s P n B off mask)
    (room : Room P b n B) (g : Input s P off mask xs key B)
    (cur : Cursor s P.src n i) (hi : i<n) :
    let z := digitAt off mask xs key i
    let t := execute readDigit s
    t.reg 142 = word b (xs ⟨i,hi⟩).val ∧
    t.reg 144 = word b (P.count+z) ∧
    t.reg 145 = s.mem (word b (P.count+z)) ∧ t.mem=s.mem := by
  intro z t
  have he : z = dig off mask (key (xs ⟨i,hi⟩)) := by simp [z,digitAt,hi]
  rw [he]
  exact digit_exact h room g cur hi

theorem count_one {i : ℕ} (h : ABI s P n B off mask)
    (room : Room P b n B) (g : Input s P off mask xs key B)
    (cur : Cursor s P.src n i) (hi : i<n)
    (ct : Tallies s P B (hits (digitAt off mask xs key) i)) :
    let t := execute count s
    ABI t P n B off mask ∧ Cursor t P.src n (i+1) ∧
      Tallies t P B (hits (digitAt off mask xs key) (i+1)) ∧
      Interval s t P.count (P.count+B) := by
  intro t
  let f := digitAt off mask xs key
  let u := execute readDigit s
  let v := execute bump u
  have hf : f i < B := by simpa [f,digitAt,hi] using g.fits (xs ⟨i,hi⟩)
  have ht : Cursor t P.src n (i+1) := by
    have he : Cursor v P.src n i := ⟨cur.ptr,cur.rem⟩
    exact he.advance h.one (by have := room.keys;omega) hi
  obtain ⟨_,ha,hc,hm⟩ := read_by_index h room g cur hi
  have hc' : u.reg 145 = word b (hits f i (f i)) := hc.trans (ct _ hf)
  have hm' (z : Word b) :
      t.mem z = if z = word b (P.count+f i) then word b (hits f i (f i)+1) else s.mem z := by
    change (if z = u.reg 144 then Bin.eval .add (u.reg 145) (u.reg 138) else u.mem z) = _
    have h' : u.reg 138 = word b 1 := h.one
    rw [ha,hc',h',add,hm]
  have hr := room.count
  have hk := room.keys
  refine ⟨⟨h.radix,h.rows,h.src,h.dst,h.count,h.keys,h.shift,h.mask,h.one,h.zero⟩,ht,?_,?_⟩
  · intro j hj
    rw [hm',hits]
    have he : word b (P.count+j) = word b (P.count+f i) ↔ f i=j := by
      rw [Fin.ext_iff,word_exact (by omega),word_exact (by omega)]
      omega
    by_cases h : f i=j
    · rw [ite_eq_left (he.mpr h),ite_eq_left h,h]
    · rw [ite_eq_right (mt he.mp h),ite_eq_right h,Nat.add_zero,ct j hj]
  · intro z hz
    rw [hm',ite_eq_right]
    intro he
    rw [he,word_exact (by omega)] at hz
    omega

theorem counts (h : ABI s P n B off mask) (room : Room P b n B)
    (g : Input s P off mask xs key B) (hz : Tallies s P B (fun _ => 0)) :
    ∃ t, Exec countCmd s (13*n+3) t ∧ ABI t P n B off mask ∧
      Tallies t P B (hits (digitAt off mask xs key) n) ∧ Interval s t P.count (P.count+B) := by
  let Inv (u : State b) (i : ℕ) := ABI u P n B off mask ∧ Cursor u P.src n i ∧
    Tallies u P B (hits (digitAt off mask xs key) i) ∧ Interval s u P.count (P.count+B)
  have h₀ : Inv (execute indexSrc s) 0 :=
    ⟨⟨h.radix,h.rows,h.src,h.dst,h.count,h.keys,h.shift,h.mask,h.one,h.zero⟩,
      ⟨h.src,h.rows⟩,hz,fun _ _ => rfl⟩
  have hroom := room.keys
  have advance (u : State b) (i : ℕ) (h : Inv u i) (hi : i<n) :
      ∃ v, Exec (block count) u 11 v ∧ Inv v (i+1) := by
    obtain ⟨hABI,hc,ht,hf⟩ := h
    obtain ⟨hA,hC,hT,hF⟩ := count_one hABI room (g.frame room hf) hc hi ht
    exact ⟨_,block_exec count u,hA,hC,hT,fun z hz => (hF z hz).trans (hf z hz)⟩
  obtain ⟨t,ht,hA,_,hT,hF⟩ :=
    scan h₀ (Nat.zero_add n) (by omega) (fun _ _ h => h.2.1) advance
  rw [show 13*n+3=2+(13*n+1) by omega]
  exact ⟨t,Exec.seq (block_exec indexSrc s) ht,hA,hT,hF⟩

theorem prefix_one {i : ℕ} {f : ℕ → ℕ}
    (h : ABI s P n B off mask) (room : Room P b n B)
    (cur : Cursor s P.count B i) (hi : i<B)
    (ct : Tallies s P B (fun j => if j < i then before f n j else hits f n j))
    (hc : s.reg 146 = word b (before f n i)) :
    let t := execute prefixOps s
    ABI t P n B off mask ∧ Cursor t P.count B (i+1) ∧
      Tallies t P B (fun j => if j < i+1 then before f n j else hits f n j) ∧
      t.reg 146 = word b (before f n (i+1)) ∧ Interval s t P.count (P.count+B) := by
  intro t
  let u := execute [.load 145 140,.store 140 146,.alu .add 146 146 145] s
  have a : Cursor u P.count B i := ⟨cur.ptr,cur.rem⟩
  have hB := room.count
  have hK := room.keys
  have hcounter : t.reg 146 = word b (before f n (i+1)) := by
    change Bin.eval .add (s.reg 146) (s.mem (s.reg 140)) = _
    rw [hc,cur.ptr,ct i hi]
    simp only [Nat.lt_irrefl,ite_false,add,before_succ]
  have store (z : Word b) :
      t.mem z = if z=word b (P.count+i) then word b (before f n i) else s.mem z := by
    change (if z=s.reg 140 then s.reg 146 else s.mem z) = _
    rw [cur.ptr,hc]
  refine ⟨⟨h.radix,h.rows,h.src,h.dst,h.count,h.keys,h.shift,h.mask,h.one,h.zero⟩,
    a.advance h.one (by omega) hi,?_,hcounter,?_⟩
  · intro j hj
    rw [store]
    have he : word b (P.count+j) = word b (P.count+i) ↔ j=i := by
      rw [Fin.ext_iff,word_exact (by omega),word_exact (by omega)]
      omega
    by_cases h : j=i
    · subst j
      rw [ite_eq_left rfl]
      simp only [Nat.lt_succ_self,ite_true]
    · rw [ite_eq_right (mt he.mp h),ct j hj]
      have hj' : (j < i) = (j < i+1) := by apply propext;omega
      simp only [hj']
  · intro z hz
    rw [store,ite_eq_right]
    intro he
    rw [he,word_exact (by omega)] at hz
    omega

theorem prefixes {f : ℕ → ℕ} (h : ABI s P n B off mask) (room : Room P b n B)
    (ct : Tallies s P B (hits f n)) :
    ∃ t, Exec prefixCmd s (7*B+4) t ∧ ABI t P n B off mask ∧
      Tallies t P B (before f n) ∧ Interval s t P.count (P.count+B) := by
  let Inv (u : State b) (i : ℕ) := ABI u P n B off mask ∧ Cursor u P.count B i ∧
    Tallies u P B (fun j => if j < i then before f n j else hits f n j) ∧
    u.reg 146 = word b (before f n i) ∧ Interval s u P.count (P.count+B)
  have pre : Inv (execute (indexCount ++ [.lit 146 0]) s) 0 := by
    refine ⟨⟨h.radix,h.rows,h.src,h.dst,h.count,h.keys,h.shift,h.mask,h.one,h.zero⟩,
      ⟨h.count,h.radix⟩,?_,?_,fun _ _ => rfl⟩
    · intro j hj
      exact ct j hj
    · change word b 0 = word b (before f n 0)
      simp [before]
  have next (u : State b) (i : ℕ) (h : Inv u i) (hi : i<B) :
      ∃ v, Exec (block prefixOps) u 5 v ∧ Inv v (i+1) := by
    obtain ⟨hABI,hC,hT,hc,hF⟩ := h
    obtain ⟨hA,hC,hT,hc,hf⟩ := prefix_one hABI room hC hi hT hc
    exact ⟨_,block_exec prefixOps u,hA,hC,hT,hc,fun z hz => (hf z hz).trans (hF z hz)⟩
  have hB := room.count
  have hK := room.keys
  obtain ⟨t,ht,hA,_,hC,_,hF⟩ := scan pre (Nat.zero_add B) (by omega) (fun _ _ h => h.2.1) next
  rw [show 7*B+4=3+(7*B+1) by omega]
  refine ⟨t,Exec.seq (block_exec _ s) ht,hA,?_,hF⟩
  intro j hj
  simpa [hj] using hC j hj

end WMI.Cost.Radix

