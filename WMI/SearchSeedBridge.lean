import WMI.SearchSeedLoop

/-!
# Refining the recursive search's actual seed array on the flat machine

The tag convention holds for all states in every digit journey. Given
the resident basis labels and left key records, the same fixed program
produces the exact region-tagged list supplied to live doubling. It
does not reconstruct or read the entries preceding the cursor.
-/
namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.SeedRAM WMI.RAM

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {a a' : Stage c F₀ F₁} {cap : ℕ} {es : List Event}

def NormalTags (a : Stage c F₀ F₁) : Prop :=
  (∀ e, a.p.tag (.inl e) < a.q.labels.length) ∧
  (∀ k : Fin r, a.p.tag (.inr k) = a.q.labels.length+k.val)

variable [DecidableEq E] [DecidableEq K]
omit [DecidableEq K] in
theorem boot_tags (c : Scale D₀ D₁) {labels : List E} (hl : ∀ e, e ∈ labels) (cut : ℕ) :
    (boot c hl cut).NormalTags :=
  ⟨fun e => List.idxOf_lt_length_iff.mpr (hl e),fun _ => rfl⟩

section
variable [DecidableEq F₀] [DecidableEq F₁]
theorem Commit.normalTags (h : a.Commit a' cap es) (old : a.NormalTags) : a'.NormalTags := by
  have ht := h.same_tags
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hl,_⟩ := h
  rw [NormalTags,ht,hl]
  exact old

variable [Fintype E]
omit [DecidableEq F₀] [DecidableEq F₁] in
theorem Restart.normalTags (h : a.Restart a' cap es) (old : a.NormalTags) : a'.NormalTags := by
  have hl := h.effects.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,hp,_⟩ := h
  rw [NormalTags,hl,hp]
  exact old

theorem Journey.all_tags {tape : List (Stage c F₀ F₁ × ℕ × List Event)}
    (h : a.Journey tape a') (old : a.NormalTags) :
    a'.NormalTags ∧ ∀ z ∈ tape, z.1.NormalTags := by
  induction h with
  | finish => exact ⟨old,by simp⟩
  | direct step _ ih =>
    obtain ⟨done,rest⟩ := ih (step.normalTags old)
    exact ⟨done,List.forall_mem_cons.mpr ⟨old,rest⟩⟩
  | adjust miss step _ ih =>
    have mid := miss.normalTags old
    obtain ⟨done,rest⟩ := ih (step.normalTags mid)
    exact ⟨done,List.forall_mem_cons.mpr ⟨old,List.forall_mem_cons.mpr ⟨mid,rest⟩⟩⟩

end

def seedJob (a : Stage c F₀ F₁) (base keys out lo : ℕ) : Job :=
  ⟨base,keys,out,r,a.q.labels.length,lo,a.q.cut,a.state.deficit,a.q.top⟩

def slotCell (a : Stage c F₀ F₁) (i : Fin r) : Cell :=
  let g := a.p.tag (a.state.b₀ i)
  ⟨g,a.p.t false g⟩

def slots (i k : ℕ) (hk : i+k ≤ r) :=
  List.ofFn (fun z : Fin k => (⟨i+z.val,by omega⟩ : Fin r))

theorem slots_cons (i k : ℕ) (hk : i+(k+1) ≤ r) :
    slots i (k+1) hk = (⟨i,by omega⟩ : Fin r) :: slots (i+1) k (by omega) := by
  rw [slots,List.ofFn_succ,slots]
  congr 2
  funext t
  apply Fin.ext
  simp only [Fin.val_succ]
  omega

variable {b base keys out lo : ℕ} {s : State b}
structure Resident (s : State b) (a : Stage c F₀ F₁) (base keys lo : ℕ) : Prop where
  basis : ∀ i : Fin r, lo ≤ i.val →
    s.mem (word b (base+i.val)) = word b (a.p.tag (a.state.b₀ i))
  left : ∀ i k : Fin r, lo ≤ i.val → a.state.b₀ i = .inr k →
    s.mem (word b (keys+8*a.p.tag (.inr k)+1)) = word b (a.p.t false (a.p.tag (.inr k)))

omit [DecidableEq E] [DecidableEq K] in
theorem Resident.read (h : Resident s a base keys lo) (ht : a.NormalTags)
    (hw : 2*a.q.top+1 < 2^b) (i : Fin r) (hi : lo ≤ i.val) :
    At s (a.seedJob base keys out lo) i.val (a.slotCell i) := by
  refine ⟨?_,h.basis i hi,?_⟩
  · change a.p.tag (a.state.b₀ i) < a.q.labels.length+r
    cases a.state.b₀ i with
    | inl e => exact (ht.1 e).trans_le (Nat.le_add_right _ _)
    | inr k => rw [ht.2]; exact Nat.add_lt_add_left k.isLt _
  · change a.q.labels.length ≤ a.p.tag (a.state.b₀ i) →
      s.mem (word b (keys+8*a.p.tag (a.state.b₀ i)+1)) =
        word b (a.p.t false (a.p.tag (a.state.b₀ i))) ∧
        2*a.p.t false (a.p.tag (a.state.b₀ i))+1 < 2^b
    cases he : a.state.b₀ i with
    | inl e => exact fun hl => False.elim (not_le.mpr (ht.1 e) hl)
    | inr k => exact fun _ => ⟨h.left i k hi he,by have := a.bound false (.inr k); omega⟩

omit [DecidableEq E] [DecidableEq K] in
theorem Resident.all (h : Resident s a base keys lo) (ht : a.NormalTags)
    (hw : 2*a.q.top+1 < 2^b) (i k : ℕ) (hi : lo ≤ i) (hk : i+k ≤ r) :
    Input s (a.seedJob base keys out lo) i ((slots i k hk).map a.slotCell) := by
  induction k generalizing i with
  | zero => trivial
  | succ k ih =>
    rw [slots_cons,List.map_cons]
    exact ⟨h.read ht hw ⟨i,by omega⟩ hi,ih _ (by omega) (by omega)⟩

theorem seeds_eq (ht : a.NormalTags) (i k : ℕ) (hk : i+k ≤ r) :
    roots (a.seedJob base keys out lo) i ((slots i k hk).map a.slotCell) =
      (slots i k hk).filterMap a.q.seedAt := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [slots_cons,List.map_cons,roots,List.filterMap_cons,ih]
    let j : Fin r := ⟨i,by omega⟩
    cases he : a.state.b₀ j with
    | inl e =>
      change a.state.b₀ ⟨i,_⟩ = .inl e at he
      simp [slotCell,seedJob,he,ht.1,Sheet.seedAt]
    | inr z =>
      have hge : ¬a.p.tag (.inr z) < a.q.labels.length := by rw [ht.2]; omega
      change a.state.b₀ ⟨i,_⟩ = .inr z at he
      simp only [slotCell,seedJob,he,ite_eq_right hge,Sheet.seedAt]
      rfl

omit [DecidableEq E] [DecidableEq K] in
theorem Resident.of_slot_image {n inv : ℕ} {q : Stage c (Fin n) F₁}
    {τ : (E ⊕ Fin r) ≃ Fin (r+n)} (tag : ∀ z, (τ z).val = q.p.tag z)
    (image : WMI.PivotCache.Labels.Image s base inv (q.q.v₀.labels.trans τ))
    (left : ∀ i k : Fin r, lo ≤ i.val → q.state.b₀ i = .inr k →
      s.mem (word b (keys+8*q.p.tag (.inr k)+1)) = word b (q.p.t false (q.p.tag (.inr k)))) :
    Resident s q base keys lo := by
  refine ⟨?_,left⟩
  intro i _
  rw [← q.q.grid.left,← tag]
  exact image.fwd (.inl i)

theorem seed_bounds (a : Stage c F₀ F₁) (lo : ℕ) :
    (a.q.active lo).length ≤ a.state.deficit ∧ a.state.deficit ≤ r := by
  rw [← a.q.seed_count]
  constructor
  · rw [a.q.seed_split lo,List.length_append,a.q.active_live]
    exact Nat.le_add_left _ _
  · exact (List.length_filterMap_le _ _).trans (by simp)

theorem seed_execution (h : Fit b (a.seedJob base keys out lo))
    (ht : a.NormalTags) (hw : 2*a.q.top+1 < 2^b)
    (g : Args s (a.seedJob base keys out lo)) (im : Resident s a base keys lo) :
    ∃ t k, Exec code s k t ∧ k ≤ 22*(r-lo)+11 ∧
      Result s t (a.seedJob base keys out lo) (a.liveEntry lo).seeds ∧
      (t.reg 160).val = a.q.liveTop lo := by
  have hk : lo+(r-lo) ≤ r := Nat.add_sub_of_le h.inside |>.le
  have hx : roots (a.seedJob base keys out lo) lo ((slots lo (r-lo) hk).map a.slotCell) =
      a.q.active lo := a.seeds_eq ht lo (r-lo) hk
  have hn : ((slots lo (r-lo) hk).map a.slotCell).length = r-lo := by simp [slots]
  have len := a.seed_bounds lo
  have hv := im.all (out:=out) ht hw lo (r-lo) le_rfl hk
  have hsize : (roots (a.seedJob base keys out lo) lo
      ((slots lo (r-lo) hk).map a.slotCell)).length ≤ a.state.deficit := hx.symm ▸ len.1
  obtain ⟨t,k,run,bound,data⟩ := execute_code h g hv hn hsize len.2
  change Result s t _ (roots (a.seedJob base keys out lo) lo
      ((slots lo (r-lo) hk).map a.slotCell)) at data
  rw [hx] at data
  exact ⟨t,k,run,bound,data,data.clock⟩

theorem seed_machine (h : Fit b (a.seedJob base keys out lo))
    (ht : a.NormalTags) (hw : 2*a.q.top+1 < 2^b) (text : code.span < 2^b)
    (g : Args s (a.seedJob base keys out lo)) (im : Resident s a base keys lo)
    (hr : 0 < r) (cur : a.q.Cursor lo) :
    let e := a.liveEntry lo
    ∃ t k, run (compile code) k (word b 0) s = some t ∧ k ≤ 22*(r-lo)+12 ∧
      Result s t (a.seedJob base keys out lo) e.seeds ∧
      (t.reg 160).val = a.q.liveTop lo ∧
      a.liveDispatch lo = some (e.accepted r a.q.labels.length, answer e.tape) := by
  obtain ⟨t,k,he,hk,hdata,htop⟩ := seed_execution h ht hw g im
  obtain ⟨_,_,hex,_⟩ := a.total hr
  exact ⟨t,k+1,he.run_compile text,by omega,hdata,htop,(a.live_total hr cur hex).1⟩

end WMI.GX.Net.Priority.Stage
