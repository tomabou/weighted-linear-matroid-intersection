import WMI.CostRadixCounts

/-!
# Stable scatter and the complete physical counting pass

The scatter carries both the current exclusive bucket pointers and
the permutation of already copied records. Its next write is to a
provably unused position. Source/key arrays are framed throughout.
-/
namespace WMI.Cost.Radix
open WMI.RAM WMI.Contract
variable {b n B off mask : ℕ} {s t start : State b} {P : Layout}
variable {xs : Fin n → Fin n} {key : Fin n → Word b}

def Apart (s t : State b) (P : Layout) (n B : ℕ) : Prop :=
  ∀ a : Word b, (a.val < P.count ∨ P.count+B ≤ a.val) →
    (a.val < P.dst ∨ P.dst+n ≤ a.val) → t.mem a = s.mem a

theorem Apart.input (h : Apart s t P n B) (g : Input s P off mask xs key B)
    (room : Room P b n B) : Input t P off mask xs key B := by
  obtain ⟨ha,hs,hd,hc,hk,_,_⟩ := room
  refine ⟨?_,?_,g.fits⟩
  · intro j
    rw [h _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega),g.index]
  · intro j
    rw [h _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega),g.keys]

def Written (s : State b) (P : Layout) (off mask i : ℕ) (xs : Fin n → Fin n)
    (key : Fin n → Word b) :=
  ∀ j : Fin n, j.val < i →
    s.mem (word b (P.dst+place (digitAt off mask xs key) n j.val)) = word b (xs j).val

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,←Nat.add_mod]

theorem scatter_one {i : ℕ} (h : ABI s P n B off mask)
    (room : Room P b n B) (g : Input s P off mask xs key B)
    (cur : Cursor s P.src n i) (hi : i<n) (hw : Written s P off mask i xs key)
    (ct : Tallies s P B (fun j => before (digitAt off mask xs key) n j + hits (digitAt off mask xs key) i j)) :
    let t := execute scatter s
    ABI t P n B off mask ∧ Cursor t P.src n (i+1) ∧
      Written t P off mask (i+1) xs key ∧
      Tallies t P B (fun j => before (digitAt off mask xs key) n j + hits (digitAt off mask xs key) (i+1) j) ∧
      Apart s t P n B := by
  intro t
  let f := digitAt off mask xs key
  let u := execute readDigit s
  let v := execute [.alu .add 147 133 145,.store 147 142,.alu .add 145 145 138,.store 144 145] u
  have hf : f i < B := by simpa [f,digitAt,hi] using g.fits (xs ⟨i,hi⟩)
  have hpos : place f n i < n := place_lt hi
  have hB := room.count
  have hK := room.keys
  have hD := room.dst
  obtain ⟨hl,ha,hc,hm⟩ := read_by_index h room g cur hi
  have hc' : u.reg 145 = word b (place f n i) := hc.trans (ct _ hf)
  have hu : Bin.eval .add (u.reg 133) (u.reg 145) = word b (P.dst+place f n i) := by
    have hb : u.reg 133 = word b P.dst := h.dst
    rw [hb,hc',add]
  have store (z : Word b) :
      t.mem z = if z = word b (P.count+f i) then word b (place f n i+1) else
        if z = word b (P.dst+place f n i) then word b (xs ⟨i,hi⟩).val else s.mem z := by
    change (if z = u.reg 144 then Bin.eval .add (u.reg 145) (u.reg 138) else
      if z = Bin.eval .add (u.reg 133) (u.reg 145) then u.reg 142 else u.mem z) = _
    have h' : u.reg 138 = word b 1 := h.one
    rw [ha,hc',h',add,←hc',hu,hl,hm]
  have cur' : Cursor v P.src n i := ⟨cur.ptr,cur.rem⟩
  refine ⟨⟨h.radix,h.rows,h.src,h.dst,h.count,h.keys,h.shift,h.mask,h.one,h.zero⟩,
    cur'.advance h.one (by omega) hi,?_,?_,?_⟩
  · intro j hj
    have hp : place f n j.val < n := place_lt j.isLt
    rw [store]
    have hn : word b (P.dst+place f n j.val) ≠ word b (P.count+f i) := by
      intro he
      have hv := congrArg Fin.val he
      rw [word_exact (by omega),word_exact (by omega)] at hv
      omega
    rw [ite_eq_right hn]
    by_cases he : j.val=i
    · have h' : j=⟨i,hi⟩ := Fin.ext he
      subst j
      rw [ite_eq_left rfl]
    · have h' : word b (P.dst+place f n j.val) ≠ word b (P.dst+place f n i) := by
        intro heq
        have hh := congrArg Fin.val heq
        rw [word_exact (by omega),word_exact (by omega)] at hh
        have hne : place f n j.val = place f n i := by omega
        have hfin : (⟨place f n j.val,place_lt j.isLt⟩ : Fin n) = ⟨place f n i,place_lt hi⟩ :=
          Fin.ext hne
        have h := place_injective (f:=f) (a₁:=j) (a₂:=⟨i,hi⟩) hfin
        exact he (congrArg Fin.val h)
      rw [ite_eq_right h']
      exact hw j (by omega)
  · intro j hj
    change t.mem (word b (P.count+j)) = word b (before f n j+hits f (i+1) j)
    rw [store,hits]
    have hn : word b (P.count+j) ≠ word b (P.dst+place f n i) := by
      intro he
      have hv := congrArg Fin.val he
      rw [word_exact (by omega),word_exact (by omega)] at hv
      omega
    have he : word b (P.count+j) = word b (P.count+f i) ↔ f i=j := by
      rw [Fin.ext_iff,word_exact (by omega),word_exact (by omega)];omega
    by_cases hs' : f i=j
    · rw [ite_eq_left (he.mpr hs'),ite_eq_left hs',place,hs',Nat.add_assoc]
    · rw [ite_eq_right (mt he.mp hs'),ite_eq_right hn,ite_eq_right hs',Nat.add_zero,ct j hj]
  · intro z hz hd
    rw [store]
    have hn₀ : z ≠ word b (P.count+f i) := by
      intro he
      rw [he,word_exact (by omega)] at hz
      omega
    have hn₁ : z ≠ word b (P.dst+place f n i) := by
      intro he
      rw [he,word_exact (by omega)] at hd
      omega
    rw [ite_eq_right hn₀,ite_eq_right hn₁]

theorem scattering (h : ABI s P n B off mask) (room : Room P b n B)
    (g : Input s P off mask xs key B)
    (ct : Tallies s P B (before (digitAt off mask xs key) n)) :
    ∃ t, Exec scatterCmd s (15*n+3) t ∧ ABI t P n B off mask ∧
      Written t P off mask n xs key ∧ Apart s t P n B := by
  let f := digitAt off mask xs key
  let Inv (u : State b) (i : ℕ) :=
    ABI u P n B off mask ∧ Cursor u P.src n i ∧ Written u P off mask i xs key ∧
    Tallies u P B (fun j => before f n j+hits f i j) ∧ Apart s u P n B
  have pre : Inv (execute indexSrc s) 0 := by
    refine ⟨⟨h.radix,h.rows,h.src,h.dst,h.count,h.keys,h.shift,h.mask,h.one,h.zero⟩,
      ⟨h.src,h.rows⟩,fun j hj => False.elim (by omega),?_,fun _ _ _ => rfl⟩
    intro j hj
    change s.mem (word b (P.count+j)) = word b (before f n j+hits f 0 j)
    simpa only [hits,Nat.add_zero] using ct j hj
  have next (u : State b) (i : ℕ) (inv : Inv u i) (hi : i<n) :
      ∃ v, Exec (block scatter) u 13 v ∧ Inv v (i+1) := by
    obtain ⟨hA,hC,hw,hT,hF⟩ := inv
    obtain ⟨ha,hc,hw,ht,hf⟩ := scatter_one hA room (hF.input g room) hC hi hw hT
    exact ⟨_,block_exec scatter u,ha,hc,hw,ht,fun z hz hd => (hf z hz hd).trans (hF z hz hd)⟩
  have hroom := room.keys
  obtain ⟨t,ht,hA,_,hw,_,hf⟩ := scan pre (Nat.zero_add n) (by omega) (fun _ _ p => p.2.1) next
  rw [show 15*n+3=2+(15*n+1) by omega]
  exact ⟨t,Exec.seq (block_exec indexSrc s) ht,hA,hw,hf⟩

theorem execution (h : ABI (execute boot s) P n B off mask)
    (room : Room P b n B) (g : Input s P off mask xs key B) :
    ∃ t, Exec code s (clocks n B) t ∧ ABI t P n B off mask ∧
      Written t P off mask n xs key ∧ Apart s t P n B := by
  obtain ⟨u,hu,ha,hz,hf⟩ := clear h room
  have h₀ : Input (execute boot s) P off mask xs key B := ⟨g.index,g.keys,g.fits⟩
  have h₁ := h₀.frame room hf
  obtain ⟨v,hv,ha',ht,hf'⟩ := counts ha room h₁ hz
  obtain ⟨w,hw,hA,hT,hF⟩ := prefixes ha' room ht
  have in' := (h₁.frame room hf').frame room hF
  obtain ⟨t,ht,hAt,hW,hf''⟩ := scattering hA room in' hT
  rw [show clocks n B=2+((5*B+3)+((13*n+3)+((7*B+4)+(15*n+3)))) by unfold clocks;omega]
  exact ⟨t,Exec.seq (block_exec boot s) (Exec.seq hu (Exec.seq hv (Exec.seq hw ht))),hAt,hW,
    fun a h₁ h₂ => (hf'' a h₁ h₂).trans ((hF a h₁).trans ((hf' a h₁).trans (hf a h₁)))⟩

end WMI.Cost.Radix

