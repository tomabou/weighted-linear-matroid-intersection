import WMI.SearchBandEndpoints
import WMI.SearchTallOrder

/-!
# A single packed interval is faithful to the actual ordered live target bank
-/
namespace WMI.Search.Build.Band
open WMI.RAM WMI.Search.Cut WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {b r n H k l x j : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache WMI.PivotCache.Seed
variable {side : Bool} {C : Slots b} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
variable {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
open WMI.GX.Net.Priority.Stage
variable {pos : Node → ℕ} {w : ℕ} {v₀ v₁ : Node}
open WMI.Packed WMI.Search.Gather

omit [DecidableEq E] [DecidableEq K] in
theorem column_unique {z : Node → ℕ} {xs : Seen}
    (inc : xs.Pairwise (fun v w => z v<z w))
    {v y : Node} (hv : v∈xs) (hy : y∈xs) (eq : z v=z y) : v=y := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp inc
    rcases List.mem_cons.mp hv with (rfl|hx) <;>
      rcases List.mem_cons.mp hy with (rfl|hz)
    · rfl
    · have := head y hz;omega
    · have := head v hx;omega
    · exact ih tail hx hz

noncomputable def lookup (xs : Seen) (z : Node → ℕ) (i : ℕ) : Node := by
  classical
  exact if h : ∃ v ∈ xs, z v=i then h.choose else .source false 0

omit [DecidableEq E] [DecidableEq K] in
theorem lookup_eq {z : Node → ℕ} {xs : Seen}
    (inc : xs.Pairwise (fun v w => z v<z w)) {v : Node} (hv : v∈xs) :
    lookup xs z (z v)=v := by
  classical
  have h : ∃ y∈xs, z y=z v := ⟨_,hv,rfl⟩
  rw [lookup,dite_eq_left h]
  exact column_unique inc h.choose_spec.1 hv h.choose_spec.2

omit [DecidableEq E] [DecidableEq K] in
theorem chunk_bound {i L y : ℕ} (hi : i<y) (hl : 0<L) :
    i/L<Rows.parts y L := by
  rw [Rows.parts,Nat.lt_div_iff_mul_lt hl]
  have := Nat.div_mul_le_self i L
  omega

def shifted (pos : Node → ℕ) (j : ℕ) (v : Node) := pos v-j

theorem Ascending.increasing (inc : Ascending A side w pos) :
    (targets A side l k).Pairwise (fun v y =>
      shifted pos (first A side w pos k) v<shifted pos (first A side w pos k) y) :=
  inc.order.imp_of_mem (fun {v _} hv _ ord => by
    have := ((inc.interval _).mp hv).2.1
    unfold shifted;omega)

noncomputable def slots (inc : Ascending A side w pos) (l k : ℕ) (hb : 2^H≤b) : Slots b :=
  let xs := targets A side l k
  let z := shifted pos (first A side w pos k)
  let old := first A side w pos l
  let offset := first A side w pos k
  let L := 2^H
  let hl := Nat.two_pow_pos H
  let decomp (v : Node) : z v/L*L+z v%L=z v := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  { L := L
    k := Rows.parts (old-offset) L
    cols := xs
    chunk := fun v => z v / L
    lane := fun v => ⟨z v % L,(Nat.mod_lt _ hl).trans_le hb⟩
    node := lookup xs z
    limit := by
      intro v hv
      apply chunk_bound _ hl
      obtain ⟨_,a,c⟩ := (inc.interval _).mp hv
      dsimp [old,offset,z,shifted];omega
    bounded := fun _ _ => Nat.mod_lt _ hl
    ordered := by
      apply (inc.increasing (l:=l) (k:=k)).imp
      intro v y h
      dsimp only
      rw [decomp,decomp]
      exact h
    inverse := by
      intro v hv
      dsimp only
      rw [decomp]
      exact lookup_eq inc.increasing hv }

variable {hb : 2^H≤b}

theorem slots_key (inc : Ascending A side w pos) (v : Node) :
    (slots inc l k hb).key v = pos v-first A side w pos k := by
  dsimp only [Slots.key,slots,shifted]
  rw [Nat.mul_comm,Nat.div_add_mod]

theorem slot_position (inc : Ascending A side w pos) {v : Node} (hv : v∈targets A side l k) :
    first A side w pos k + (slots inc l k hb).key v=pos v := by
  rw [slots_key,Nat.add_sub_of_le (((inc.interval _).mp hv).2.1)]

theorem slot_size (inc : Ascending A side w pos) {v : Node} (hv : v∈targets A side l k) :
    (slots inc l k hb).key v < first A side w pos l-first A side w pos k := by
  rw [slots_key]
  obtain ⟨_,a,d⟩ := (inc.interval _).mp hv;omega

theorem left_order (inc : Ascending A false (cols r n) pos)
    (matchL : ∀ e, pos (.target false (A.p.tag (.inl e)))=
      ((Z.data false).perm.symm (π (.inl e))).val) :
    Numeric.Ordered A π Z (slots inc l k hb) false (first A false (cols r n) pos k)
      (first A false (cols r n) pos l-first A false (cols r n) pos k) := by
  refine ⟨fun _ hv => slot_size inc hv,?_⟩
  intro e v hv eq
  rw [slot_position inc hv,eq,matchL]

theorem right_order (inc : Ascending A true r pos)
    (matchR : ∀ j : Fin r, pos (.target true (A.p.tag (A.state.b₁ j)))=(ρ.symm j).val) :
    Tall.Fixed.Order A ρ (slots inc l k hb) (first A true r pos k)
      (first A true r pos l-first A true r pos k) := by
  refine ⟨fun _ hv => slot_size inc hv,?_⟩
  intro i v hv eq
  rw [slot_position inc hv,eq,matchR]

end WMI.Search.Build.Band
