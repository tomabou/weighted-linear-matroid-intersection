import WMI.CostProfileLayout

namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed.Walk WMI.Packed.Rows WMI.TensorPrune.Order WMI.TensorPrune.Residual
open WMI.Cost.Merge (OrderedTape Frame)
variable {F : Type} [Field F] {b q i h p d m n cap bound : ℕ}
variable {s : State b} {g : Layout} {W : Word b → Prop} {S T : Finset (Fin n)}

theorem lefted_exec (H : Header g s) (A : Cursor s i h p d m)
    (R : Room b i h p d) (B : Arena g b cap bound)
    (hi : 2*i < bound) (hp : p≤g.ptr (2*i)) (hw : ∀ z : Word b, W z → z.val≠g.ptr (2*i)) :
    ∃ t, Exec lefted s 5 t ∧ Header g t ∧ Keep W p s t ∧
      t.mem (word b (g.ptr (2*i))) = s.mem (word b (g.ptr i)) ∧
      ∀ z : Word b, z.val≠g.ptr (2*i) → t.mem z=s.mem z := by
  let t := execute aliasOps s
  have hfit : g.ptr (2*i)<2^b := by have := B.ptrFit;unfold Layout.ptr;omega
  obtain ⟨run,hm⟩ := alias_effect H A R.word R.node_lt
  have outside (z : Word b) (hz : z.val≠g.ptr (2*i)) : t.mem z=s.mem z := by
    rw [hm,State.write_ne]
    intro he
    exact hz (by rw [he,word_exact hfit])
  refine ⟨t,run,H.saved run (fun z hz => alias_saved z (by omega)),⟨?_,?_,?_⟩,?_,outside⟩
  · intro z hz _
    exact saved run z (alias_saved z (by omega))
  · intro z hz
    exact outside z (by omega)
  · intro z hz
    exact outside _ (hw z hz)
  · rw [hm,State.write_eq]

theorem leafed_saved (e : F ≃ Fin q) (z : Reg) (h : 216<z.val) :
    saves z (leafed e) = true := by
  have ne (a : Reg) (ha : a.val≤216) : z ≠ a := fun he => by rw [he] at h;omega
  simp [leafed,leafOps,WMI.Cost.Leaf.packedCode,WMI.Cost.Leaf.prepare,WMI.Cost.Leaf.restart,
    WMI.Cost.Leaf.code,WMI.Cost.Leaf.emit,WMI.Cost.Leaf.hit,WMI.Cost.Leaf.noHit,block,saves,silent,
    WMI.Cost.Leaf.locate_saved z (by omega),WMI.Cost.Leaf.Mask.saved z (by omega),
    ne 205 (by decide),ne 206 (by decide),ne 207 (by decide),ne 208 (by decide),ne 209 (by decide),
    ne 210 (by decide),ne 216 (by decide),
    ne 198 (by decide),ne 199 (by decide),ne 193 (by decide),ne 194 (by decide),ne 195 (by decide),
    ne 196 (by decide),ne 197 (by decide),ne 90 (by decide),ne 91 (by decide),ne 1 (by decide),
    ne 211 (by decide),ne 212 (by decide),ne 213 (by decide),ne 214 (by decide),ne 215 (by decide)]

theorem leafed_exec (e : F ≃ Fin q) {src bits : ℕ}
    (M : Matrix (Fin 1) (Fin g.columns) F)
    (H : Header g s) (A : Cursor s i 0 p d 0)
    (P : WMI.Cost.Leaf.PackedRow e s src g.packets g.lanes M)
    (R : WMI.Cost.Leaf.PackedRoom e b src g.mask g.packets g.lanes g.columns (g.out i) bits)
    (ht : s.mem (word b (g.ptr i))=word b src) (hh : g.half=2^bits)
    (lo₀ : p≤g.mask) (lo₁ : p≤g.out i)
    (hw : ∀ z : Word b, W z → (z.val<g.mask ∨ g.mask+g.packets≤z.val) ∧ (z.val<g.out i ∨ g.out i+2≤z.val)) :
    ∃ (t : State b) (k : ℕ) (Y : Finset (Fin g.columns)), ∃ tape : OrderedTape t (g.out i) Y,
      Exec (leafed e) s k t ∧ k≤22*g.packets+9*(bits+1)+44 ∧
      Header g t ∧ Keep W p s t ∧ Plan 0 M Y ∧ tape.indices.length=Y.card ∧
      (∀ a : Word b, (a.val<g.mask ∨ g.mask+g.packets≤a.val) → (a.val<g.out i ∨ g.out i+2≤a.val) →
        t.mem a=s.mem a) := by
  let u := execute leafOps s
  obtain ⟨Au,um⟩ := leafOps_exact H A ht hh (R.half.trans Nat.lt_two_pow_self)
  have Pu : WMI.Cost.Leaf.PackedRow e u src g.packets g.lanes M := by
    intro j hj z hz h
    have ho := P j hj z hz h
    intro a
    unfold WMI.Packed.hit
    rw [um]
    exact ho a
  obtain ⟨t,k,Y,o,run,hk,hf,hB,hPlan,hL,hCard⟩ := WMI.Cost.Leaf.packed_exec e M Au R Pu
  have HE : Exec (leafed e) s (leafOps.length+k) t :=
    .seq (block_exec leafOps s) run
  have K0 : ∀ a : Word b, (a.val<g.mask ∨ g.mask+g.packets≤a.val) →
     (a.val<g.out i ∨ g.out i+2≤a.val) → t.mem a=s.mem a :=
    fun a h₁ h₂ => (hf a h₁ h₂).trans (congrFun um a)
  refine ⟨t,_,Y,o,HE,by simp [leafOps];omega,
    H.saved HE (fun z hz => leafed_saved e z (by omega)),
    ⟨?_,?_,?_⟩,hPlan,hL,K0⟩
  · intro z hz _
    exact saved HE z (leafed_saved e z (by omega))
  · intro z hz
    exact K0 z (Or.inl (by omega)) (Or.inl (by omega))
  · intro z hz
    obtain ⟨h₀,h₁⟩ := hw z hz
    exact K0 z h₀ h₁

def OrderedTape.keep_mem {u v : State b} {j : ℕ} {Y : Finset (Fin n)}
    (a : OrderedTape u j Y) (H : v.mem=u.mem) : OrderedTape v j Y :=
  ⟨a.indices,⟨(congrFun H _).trans a.counted.1,a.counted.2.mem_congr H⟩,a.ordered,a.represents⟩

theorem merged_exec (M : Matrix (Fin (height h+height h)) (Fin n) F)
    (L : (Fin (height h) → F) →ₗ[F] (Fin (height h) → F))
    (hp : ∀ j ∈ S, col (bottom M) j = L (col (top M) j))
    (P : Plan h (top M) S)
    (Q : Plan h (Matrix.of fun j e => lower (col (top M)) (col (bottom M)) L e j) T)
    (X : OrderedTape s (g.out (2*i)) S) (Y : OrderedTape s (g.out (2*i+1)) T)
    (H : Header g s) (A : Cursor s i (h+1) p d 1) (R : Room b i (h+1) p d)
    (B : Arena g b cap bound) (hi : 0 < i) (hj : 2*i+1 < bound) (ht : S.card+T.card≤cap)
    (hn : n≤2^b) (lo : p≤g.out i)
    (hw : ∀ z : Word b, W z → z.val<g.out i ∨ g.out i+S.card+T.card+1≤z.val) :
    ∃ (t : State b) (k : ℕ), ∃ Z : OrderedTape t (g.out i) (S∪T),
     Exec merged s k t ∧ k≤17*(S.card+T.card)+17 ∧
     Header g t ∧ Keep W p s t ∧ Plan (h+1) M (S∪T) ∧
     Z.indices.length=S.card+T.card ∧ Frame s t (g.out i) (S.card+T.card+1) := by
  let u := execute mergeOps s
  obtain ⟨l,r,z,um⟩ := mergeOps_exact H A R.word R.node_lt
  let x := OrderedTape.keep_mem X um
  let y := OrderedTape.keep_mem Y um
  have hu : 1<2^b := Nat.one_lt_two_pow (by have := R.word;omega)
  have house : WMI.Cost.Merge.CountedRoom b (g.out (2*i)) (g.out (2*i+1)) (g.out i) x.indices.length y.indices.length := by
    rw [x.length_eq,y.length_eq]
    exact B.merge_room hi hj ht hu
  obtain ⟨t,k,Z,run,hk,hf,hP,hLength⟩ := WMI.Cost.Merge.node_union M L hp P Q x y house l r z hn
  have HE : Exec merged s (mergeOps.length+k) t := .seq (block_exec mergeOps s) run
  have FR : Frame s t (g.out i) (S.card+T.card+1) :=
    fun z hz => (hf z hz).trans (congrFun um z)
  refine ⟨t,_,Z,HE,by simp [mergeOps];omega,
    H.saved HE (fun z hz => merged_saved z (by omega)),
    ⟨?_,?_,?_⟩,hP,hLength,FR⟩
  · intro z hz _
    exact saved HE z (merged_saved z (by omega))
  · intro z hz
    exact FR z (Or.inl (by omega))
  · intro z hz
    exact FR z (by have := hw z hz; omega)

end WMI.Cost.ProfileDriver

