import WMI.GXBook

/-!
# Whole-image statements for both physical exchange rows

The loaded input packet no longer supplies any old target distances.
They are read uniformly from the common distance directory. Both
orientations update that same image and frame all external memory.
-/
namespace WMI.GX.Net.Physical.Book
open WMI.RAM WMI.GX.Dist WMI.GX.Bits Lane Lane.Stream

variable {E K : Type} [Field K] {r Δ b a c₁ da dc : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : Labels E r} {i : Fin r} {e j : E}
variable {d : V E r → ℕ} {g : Book E K r b}
variable {st : State b} {codec : WMI.Packed.Codec K}

structure Loaded (g : Book E K r b) (u : Bank) (st : State b)
    (a c₁ da dc j : ℕ) (codec : WMI.Packed.Codec K)
    (value : K) (eligible : Prop) (z : Fin r → ℤ) (i : Fin r) (f : ℤ) (time : ℕ) : Prop where
  basic : At (g.space.plan u) st g.space.positive j 100 (serial z (z i))
  source : At (g.space.plan u) st g.space.positive j 101 time
  free : At (g.space.plan u) st g.space.positive j 102 (serial z f)
  zero : ∃ block, WMI.Packed.slot codec block 0 = word b (a+j/b*da) ∧
    WMI.Packed.Enc codec st block (lane g.space.positive j) value
  active : bit (st.mem (word b (c₁+j/b*dc))) (lane g.space.positive j) ↔ eligible

variable [DecidableEq E] [DecidableEq K]

abbrev lf : Bank := (false,true)
abbrev rb : Bank := (true,false)

theorem left_exec (hp : Prices c s x y Δ) (hz : g.left.basic = s.b₀) (ha : g.left.A = s.A₀)
    (cap : ∀ v, d v ≤ 5*r+1) (img : Mate.Image g.directory st d)
    (h : Inputs st (g.space.lo lf) (packets g.labels.length b) (planes r) a c₁ da dc)
    (load : ∀ j, ∀ hj : j < g.labels.length,
      let u := g.left.free g.labels[j]
      Loaded g lf st a c₁ da dc j codec (g.left.grid i g.labels[j]) u.isLeft
        (x ∘ s.b₀) i (observed x u) (d (false,s.b₀ i))) :
    ∃ t, Exec (maskedCode false) st (Stream.total r (packets g.labels.length b)) t ∧
      Preserved st t ∧
      (∀ addr : Word b, addr.val < g.space.lo lf ∨ g.space.hi lf ≤ addr.val → t.mem addr = st.mem addr) ∧
      Mate.Image g.directory t (sweep (rows s x y g.labels (false,s.b₀ i)) d) := by
  have eq : g.group lf = g.labels.map (fun j => (false,g.left.free j)) := rfl
  have size : (g.group lf).length = g.labels.length := g.group_size lf
  have old (j : ℕ) (hj : j < g.labels.length) :
      At (g.space.plan lf) st g.space.positive j 103 (d (false,g.left.free g.labels[j])) := by
    have hv := represented img lf j (by omega)
    simpa only [eq,List.getElem_map] using hv
  obtain ⟨t,e,reg,fr,out⟩ := column (i:=i) (hb:=g.space.positive) (codec:=codec)
    hp g.cover hz ha cap (g.space.fit lf) h (fun j hj =>
      let L := load j hj
      ⟨L.basic,L.source,L.free,old j hj,L.zero,L.active⟩)
  refine ⟨t,e,reg,fr,change_one (a:=lf) img ?_ fr ?_⟩
  · intro v hv
    obtain ⟨u,rfl,hm⟩ := left_changed g.cover hv
    obtain ⟨k|j,he⟩ := g.left.labels.surjective (.inl u)
    · exact (hm ⟨k,by rw [←hz];exact he⟩).elim
    · have hz' := g.free false j
      change g.left.free j = .inl u at he
      change g.pos (false,g.left.free j) = _ at hz'
      rw [he] at hz'
      rw [hz']
  · intro j hj
    simp only [eq,List.getElem_map]
    exact out j (by omega)

theorem right_exec (hp : Prices c s x y Δ) (hz : g.right.basic = s.b₁) (ha : g.right.A = s.A₁)
    (he : g.right.free j = .inl e)
    (cap : ∀ v, d v ≤ 5*r+1) (img : Mate.Image g.directory st d)
    (h : Inputs st (g.space.lo rb) (packets r b) (planes r) a c₁ da dc)
    (load : ∀ i : Fin r,
      Loaded g rb st a c₁ da dc i.val codec (g.right.grid i j) True
        (y ∘ s.b₁) i (y (.inl e)) (d (true,.inl e))) :
    ∃ t, Exec (maskedCode true) st (Stream.total r (packets r b)) t ∧
      Preserved st t ∧
      (∀ addr : Word b, addr.val < g.space.lo rb ∨ g.space.hi rb ≤ addr.val → t.mem addr = st.mem addr) ∧
      Mate.Image g.directory t (sweep (rows s x y g.labels (true,.inl e)) d) := by
  have eq : g.group rb = (List.finRange r).map (fun i => (true,s.b₁ i)) := by
    change (List.finRange r).map (fun i => (true,g.right.basic i)) = _
    rw [hz]
  have size : (g.group rb).length = r := g.group_size rb
  have old (i : Fin r) :
      At (g.space.plan rb) st g.space.positive i.val 103 (d (true,s.b₁ i)) := by
    have hv := represented img rb i.val (by omega)
    simpa only [eq,List.getElem_map,List.getElem_finRange,Fin.cast_mk,Fin.eta] using hv
  have hm := unmatched₁ hz he
  have grid (i : Fin r) : g.right.grid i j = s.A₁ i (.inl e) := by
    change g.right.A i (g.right.free j) = _
    rw [ha,he]
  obtain ⟨t,run,reg,fr,out⟩ := right_masked (e:=e) (hb:=g.space.positive) (codec:=codec)
    hp g.cover cap (g.space.fit rb) h (fun i =>
      let L := load i
      ⟨L.basic,L.source,L.free,old i,by rw [←grid];exact L.zero,
        L.active.trans (iff_true_intro hm).symm⟩)
  refine ⟨t,run,reg,fr,change_one (a:=rb) img ?_ fr ?_⟩
  · intro v hv
    obtain ⟨i,rfl⟩ := right_changed g.cover hm hv
    have hb' := g.basic true i
    change g.pos (true,g.right.basic i) = _ at hb'
    rw [hz] at hb'
    rw [hb']
  · intro j hj
    have hlt : j < r := by omega
    simp only [eq,List.getElem_map,List.getElem_finRange,Fin.cast_mk]
    exact out ⟨j,hlt⟩

end WMI.GX.Net.Physical.Book
