import WMI.GXShot

/-!
# Chronological success inventory of an actual controller journey

The tape records the stack lengths. This construction extracts one
priced path per accepted augmentation, proves that the left and right
singleton labels are permutations, and aligns all successive objective
changes with the same initial and terminal ordered bases.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}

def pivotCounts {α : Type} (tape : List (α × ℕ × List Event)) :=
  tape.filterMap fun t =>
    if t.2.2.any (fun e => cost e == .win) then
      (Stack.exchanges t.2.2).map (fun ps => (Stack.back ps.reverse).length / 4)
    else none

inductive Spine : c.At → List (Shot c) → c.At → Prop
  | nil (u : c.At) : Spine u [] u
  | cons (x : Shot c) {xs : List (Shot c)} {u : c.At}
      (rest : Spine x.after xs u) : Spine x.atPath.state (x::xs) u

namespace Stage
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁] [Fintype E]
variable {a out : Stage c F₀ F₁} {tape : List (Stage c F₀ F₁ × ℕ × List Event)}

theorem Journey.spine (t : a.Journey tape out) (hr : 0 < r) :
    ∃ xs : List (Shot c), Spine a.state xs out.state ∧
      xs.map (fun x => x.enter.length) = pivotCounts tape := by
  induction t with
  | finish => exact ⟨[],.nil _,rfl⟩
  | @direct a b out cap es tail step rest ih =>
    obtain ⟨x,hx,hy,_,ps,parsed,hlen⟩ := step.shot hr
    obtain ⟨xs,hxs,len⟩ := ih
    rw [←hy] at hxs
    have win : es.any (fun e => cost e == .win) = true := by simpa using step.2.1
    refine ⟨x::xs,hx ▸ Spine.cons x hxs,?_⟩
    simp only [pivotCounts,List.filterMap_cons,List.map_cons,win,parsed] at len ⊢
    simpa [hlen] using len
  | @adjust a b d out cap es cap' es' tail miss step rest ih =>
    obtain ⟨x,hx,hy,_,ps,parsed,hlen⟩ := step.shot hr
    obtain ⟨xs,hxs,len⟩ := ih
    rw [←hy] at hxs
    have win : es'.any (fun e => cost e == .win) = true := by simpa using step.2.1
    have no : es.any (fun e => cost e == .win) = false := by simpa using miss.2.1
    refine ⟨x::xs,(hx.trans miss.effects.1) ▸ Spine.cons x hxs,?_⟩
    simp only [pivotCounts,List.filterMap_cons,List.map_cons,no,win,parsed] at len ⊢
    simpa [hlen] using len

end Stage

namespace Spine

variable {a out : c.At} {xs : List (Shot c)}

theorem length (h : Spine a xs out) : xs.length + out.deficit = a.deficit := by
  induction h with
  | nil => simp
  | cons x _ ih =>
    have := x.decrease
    simp only [List.length_cons]
    omega

theorem origins (h : Spine a xs out) :
    ∀ x ∈ xs, (∃ i, a.b₀ i = .inr x.left) ∧ (∃ j, a.b₁ j = .inr x.right) := by
  induction h with
  | nil => simp
  | cons x rest ih =>
    rw [List.forall_mem_cons]
    refine ⟨⟨x.startL,x.startR⟩,?_⟩
    intro y hy
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := ih y hy
    exact ⟨⟨i,x.keepL _ _ hi⟩,⟨j,x.keepR _ _ hj⟩⟩

theorem distinct (h : Spine a xs out) :
    (xs.map Shot.left).Nodup ∧ (xs.map Shot.right).Nodup := by
  induction h with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨⟨?_,ih.1⟩,⟨?_,ih.2⟩⟩
    · intro hx
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
      exact x.goneL (he ▸ (rest.origins y hy).1)
    · intro hx
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
      exact x.goneR (he ▸ (rest.origins y hy).2)

def point (out : c.At) : List (Shot c) → ℕ → c.At
  | [], _ => out
  | x :: _, 0 => x.atPath.state
  | _ :: xs, i+1 => point out xs i

theorem start (h : Spine a xs out) : point out xs 0 = a := by cases h <;> rfl

theorem finish (out : c.At) (xs : List (Shot c)) : point out xs xs.length = out := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem change (h : Spine a xs out) (i : ℕ) (h₀ : i < xs.length) :
    point out xs i = xs[i].atPath.state ∧ point out xs (i+1) = xs[i].after ∧
      xs[i].atPath.state.deficit + i = a.deficit := by
  induction h generalizing i with
  | nil => simp at h₀
  | cons x rest ih =>
    cases i with
    | zero => exact ⟨rfl,rest.start,rfl⟩
    | succ i =>
      obtain ⟨h₁,h₂,h₃⟩ := ih i (Nat.lt_of_succ_lt_succ h₀)
      refine ⟨h₁,h₂,?_⟩
      simp only [List.getElem_cons_succ]
      have := x.decrease
      omega

noncomputable def perm (xs : List (Shot c)) (sel : Shot c → Fin r) (len : xs.length = r)
    (hd : (xs.map sel).Nodup) : Equiv.Perm (Fin r) :=
  Equiv.ofBijective (fun i => sel (xs[i.val]'(by rw [len]; exact i.isLt))) (by
    apply Finite.injective_iff_bijective.mp
    intro i j h
    let ii : Fin (xs.map sel).length := ⟨i.val,by simp [len]⟩
    let jj : Fin (xs.map sel).length := ⟨j.val,by simp [len]⟩
    have he : (xs.map sel).get ii = (xs.map sel).get jj := by
      simpa [ii,jj] using h
    have hh := hd.get_inj_iff.mp he
    have hval := congrArg Fin.val hh
    exact Fin.ext hval)

noncomputable def successes {x y : Labels E r} {Δ : ℕ}
    (h : Spine c.initial xs out) (full : out.deficit = 0)
    (hp : Prices c out x y Δ) : WMI.Cost.Trace.Successes c := by
  have len : xs.length = r := by simpa [full,c.initial_deficit] using h.length
  let part (i : Fin r) : Shot c := xs[i.val]'(by rw [len];exact i.isLt)
  let W := Sum.elim c.w (fun _ : Fin r => (0:ℤ))
  let perf := hp.finish full
  refine ⟨fun i => (part i).atPath,perm xs Shot.left len h.distinct.1,perm xs Shot.right len h.distinct.2,
    fun i => (part i).enter,fun i => (part i).leave,fun i => (part i).startL,fun i => (part i).startR,
    fun i => (part i).tight,?_,fun i => total W (point out xs i).b₀,?_,?_,perf.b,?_,?_⟩
  · intro i
    have hlim : i.val < xs.length := by rw [len]; exact i.isLt
    have h₀ := (h.change i.val hlim).2.2
    rw [c.initial_deficit] at h₀
    change xs[i.val].atPath.state.deficit = _
    omega
  · rw [h.start]; simp [total,W,Scale.initial]
  · intro i
    have hlim : i.val < xs.length := by rw [len]; exact i.isLt
    obtain ⟨hx,hy,_⟩ := h.change i.val hlim
    rw [hx,hy]
    exact (part i).change
  · have hb := perf.right.basis
    change ((cols D₁ perf.b).submatrix id perf.π).det ≠ 0 at hb
    rw [Matrix.det_permute'] at hb
    exact ⟨perf.left.basis,right_ne_zero_of_mul hb⟩
  · have hx : point out xs r = out := by simpa [len] using finish out xs
    rw [hx]
    unfold total
    apply Finset.sum_congr rfl
    intro i _
    rw [Boundary.left_extract full]; rfl

end Spine
section Scale
variable [DecidableEq E] [DecidableEq K] [Fintype E]
variable {labels : List E} {cut : ℕ} {out : Stage c E E}
variable {tape : List (Stage c E E × ℕ × List Event)}

theorem Stage.Journey.successes {hl : ∀ e, e ∈ labels}
    (j : (boot c hl cut).Journey tape out) (hr : 0 < r) (full : out.state.deficit = 0) :
    ∃ paths : WMI.Cost.Trace.Successes c, paths.last = (out.q.hp.finish full).b ∧
      (List.ofFn fun i => (paths.enter i).length) = pivotCounts tape := by
  obtain ⟨xs,h,link⟩ := j.spine hr
  have h₀ : Spine c.initial xs out.state := h
  have len : xs.length = r := by simpa [full,c.initial_deficit] using h₀.length
  refine ⟨h₀.successes full out.q.hp,rfl,?_⟩
  rw [←link]
  apply List.ext_getElem
  · simp [len]
  · intro i ha hb; rw [List.getElem_ofFn,List.getElem_map]; rfl

end Scale
end WMI.GX.Net.Priority
