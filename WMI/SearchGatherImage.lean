import WMI.SearchGatherLate

/-!
# Dynamic native operands to an oriented filter image

Only the immutable target stripe directory, physical source broadcast
slots, and numerical result enter this step. This theorem generates
the comparison tape and its validity on precisely the requested rows.
-/
namespace WMI.Search.Gather
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.GX.Bits WMI.GX.Net.Lane
open WMI.PivotCache.CrossBlock WMI.Search.Nested.Dispatch
variable {E K F₀ F₁ : Type} [Field K] {b r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]
variable {A : WMI.GX.Net.Priority.Stage c F₀ F₁} {B : Panel b}
variable {q a p fwd off d out fee n w k z : ℕ} {s t u : State b}
variable {side : Bool} {ids : ℕ → ℕ} {ys : List Packet} {f : Frozen} {C : Slots b}
variable {enc : K ≃ Fin q} {vs : Seen}
variable {M : Meta} {addr h : ℕ}

theorem lane_keep {x : ℕ} {i : Fin b} (src : WMI.GX.Bits.Lane s p w i x)
    (low : p+w≤h) (fit : h<2^b)
    (keep : ∀ z : Word b, z.val<h → t.mem z=s.mem z) :
    WMI.GX.Bits.Lane t p w i x :=
  ⟨src.1,fun j hj => by rw [keep _ (by rw [word_exact (by omega)];omega),src.2 j hj]⟩

theorem Operands.keep (g : Operands A C s a p side vs ids)
    (lo : ∀ i<vs.length, a+ids i*planes r+planes r≤h)
    (hi : p+C.k*(1+planes r)≤h) (fit : h<2^b)
    (pass : ∀ z : Word b, z.val<h → t.mem z=s.mem z) :
    Operands A C t a p side vs ids := by
  have less (j : ℕ) (hj : j<C.k) : p+j*(1+planes r)+1+planes r≤h := by
    have := Nat.mul_le_mul_right (1+planes r) hj
    rw [Nat.succ_mul] at this;omega
  have eq (j : ℕ) (hj : j<C.k) :
      t.mem (word b (p+j*(1+planes r)))=s.mem (word b (p+j*(1+planes r))) := by
    have := less j hj
    exact pass _ (by rw [word_exact (by omega)];omega)
  refine ⟨g.actual,?_,?_,?_,?_⟩
  · intro j hj i
    rw [eq _ hj]
    exact g.padding j hj i
  · intro x hx v hv
    rw [eq _ (C.limit x hx)]
    exact g.active x hx v hv
  · intro x hx i hi value prices j price data lane
    exact lane_keep (g.rows _ hx _ hi _ _ _ _ data lane) (lo i hi) fit pass
  · intro x hx v hv value prices j price data
    exact lane_keep (g.targets _ hx _ hv _ _ _ _ data) (less _ (C.limit x hx)) fit pass

structure Layout (A : WMI.GX.Net.Priority.Stage c F₀ F₁)
    (enc : K ≃ Fin q) (M : Meta) (B : Panel b) (out h d : ℕ) (f : Frozen)
    (side : Bool) (vs : Seen) (ids : ℕ → ℕ) : Prop where
  width : B.planes = planes r
  stride : B.stride=q
  fields : B.fields=out+(enc 0).val
  lim : Limits B vs.length d
  line : M.line+vs.length≤B.flags
  space : out+B.slots.k*(vs.length*q)≤B.flags
  sources : ∀ i<vs.length, M.sources+ids i*planes r+planes r≤h
  targets : M.targets+B.slots.k*(1+planes r)≤h
  records : B.table+2*(B.slots.k*B.slots.L)≤h
  top : h≤B.flags
  order : ∀ v ∈ vs, WMI.Search.table B.slots.cols f.dag.support v =
    WMI.Search.table f.dag.columns f.dag.support v
  sub : ∀ x ∈ B.slots.cols, ∀ v ∈ vs,
    f.dag.support v x=A.q.graph.dag.support v x

theorem Layout.fit (g : Layout A enc M B out h d f side vs ids) :
    B.flags<2^b := by
  have := g.lim.fit
  have := g.lim.capacity
  have := g.lim.enough
  have := g.lim.separate
  omega

variable {D : WMI.PivotCache.Cache K (Dual.inputs side ys).length (B.slots.k*B.slots.L)}

theorem oriented
    (g : Layout A enc M B out h d f side (Dual.inputs side ys) ids)
    (header : Typed s addr side M B) (count : s.reg 35=word b (Dual.inputs side ys).length)
    (input : WMI.PivotCache.IndexCopy.Index s M.line (Dual.inputs side ys).length ids)
    (data : Operands A B.slots s M.sources M.targets side (Dual.inputs side ys) ids)
    (cols : columns B.slots s B.table)
    (num : StripeResult enc D s out)
    (eval : Agrees A B.slots (Dual.inputs side ys) D) :
    ∃ t, Exec (late side) s (lateCost B (Dual.inputs side ys).length) t ∧ Stable s t ∧
      (∀ z : Word b, z.val<B.flags ∨ B.mask≤z.val → t.mem z=s.mem z) ∧
      Dual.Image B t d f side ys := by
  obtain ⟨t,go,save,fr,ctrl,im⟩ := late_exec header count input g.lim g.line
    (fun i hi => by rw [g.width];exact (g.sources i hi).trans g.top)
    (by rw [g.width];exact g.targets.trans g.top)
  have below := fun z hz => fr z (Or.inl hz)
  have keep := stripe_frame num g.space g.fit below
  rw [g.width] at im
  obtain ⟨pad,cell⟩ := from_stripes data im keep eval
  have le := g.lim.enough
  have above := Nat.le_trans (Nat.le_add_right _ _) le
  rw [Nat.mul_assoc] at le
  refine ⟨t,go,save,fun z hz => fr _ (by omega),g.order,ctrl,
    g.width.symm ▸ pad,?_,cols.keep (g.records.trans g.top) g.fit below,
    (g.records.trans g.top).trans above,g.lim.capacity,g.lim.fit⟩
  intro x hx i hi
  rw [g.fields,g.stride,g.width,cell x hx i hi,g.sub _ hx _ (List.getElem_mem hi)]

end WMI.Search.Gather
