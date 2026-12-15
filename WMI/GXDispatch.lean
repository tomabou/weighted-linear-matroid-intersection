import WMI.GXConsume

/-!
# The four activation lists make exactly one wave

The dispatch never re-reads a row criterion from a modified array.
It follows the four immutable lists in physical order. Even the last
list uses the original threshold. The post-state agrees with the
clipped simultaneous definition on the entire logical directory.
-/
namespace WMI.GX.Net.Physical.Book.Dispatch
open WMI.RAM WMI.GX.Bits WMI.GX.Dist WMI.Search.Lanes Desc Lane Lane.Stream

variable {E K : Type} {r b Δ : ℕ} {g : Book E K r b} {s t : State b} {a : Bank}

theorem header (h : Select.Header g s) (fr : Stable s t) : Select.Header g t := by
  refine ⟨h.big,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [fr _ (by unfold Safe;decide),h.stride]
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> rw [fr _ (by unfold Safe;decide),h.data]
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> rw [fr _ (by unfold Safe;decide),h.start]
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> rw [fr _ (by unfold Safe;decide),h.count]
  · rw [fr _ (by unfold Safe;decide),h.width]
  · rw [fr _ (by unfold Safe;decide),h.bits]
  · rw [fr _ (by unfold Safe;decide),h.time]

def sequence (xs : List Bank) := xs.foldr (fun a c => Cmd.seq (program a) c) Cmd.skip

variable [Field K] {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {q : c.At}
variable [DecidableEq E] [DecidableEq K] {X Y : Labels E r} {d : V E r → ℕ}
variable {xs : List Bank} {m : Wave.Mark (V E r)}

theorem schedule (net : Network g q X Y Δ) (deck : Deck g q X Y s)
    (clock : Clock s r m.time) (cap : ∀ w, d w ≤ 5*r+1) (img : Mate.Image g.directory s d)
    (times : ∀ v ∈ Select.queue g xs m, d v = m.time) (hf : g.Fit)
    (issued : ∀ a, Select.Issued g a s m) :
    ∃ k t, Exec (sequence xs) s k t ∧ k ≤ budget g q (Select.queue g xs m) + 3*xs.length ∧
      Stable s t ∧ g.Still s t ∧ Mate.Image g.directory t (push g q X Y (Select.queue g xs m) d) := by
  induction xs generalizing s d with
  | nil => exact ⟨0,s,.skip,Nat.zero_le _,fun _ _ => rfl,fun _ _ => rfl,img⟩
  | cons a xs ih =>
    have eq : Select.queue g (a::xs) m = g.listed a m ++ Select.queue g xs m := by
      rw [Select.queue,List.flatMap_cons];rfl
    rw [eq] at times ⊢
    have now (v) (hv : v ∈ g.listed a m) := times v (List.mem_append_left _ hv)
    obtain ⟨k,u,eu,hk,fr,st,mid⟩ := takeBank net deck clock cap img now (issued a)
    obtain ⟨k',t,et,hk',ft,mt,out⟩ := ih (deck.keep fr st) (clock_kept clock fr)
      (fun v => (sweep_le _ _ _).trans (cap v)) mid
      (fun v hv => clocks now (times v (List.mem_append_right _ hv)))
      (fun c => (issued c).keep hf (keeps st fr c))
    refine ⟨_,t,.seq eu et,?_,fr.trans ft,st.trans mt,?_⟩
    · rw [append_cost,List.length_cons]
      omega
    · rw [push_append]
      exact out

def next (g : Book E K r b) (q : c.At) (X Y : Labels E r) (m : Wave.Mark (V E r)) :=
  let vs := order g.left g.right g.labels
  if Wave.front vs m = [] then { m with time := m.time+1 } else
    Wave.batch (5*r+1) vs (rows q X Y g.labels) m

theorem label (g : Book E K r b) (q : c.At) (X Y : Labels E r)
    (cap : ∀ w, m.label w ≤ 5*r+1) :
    (next g q X Y m).label =
      push g q X Y (Wave.front (order g.left g.right g.labels) m) m.label := by
  unfold next
  dsimp only
  split
  next he => rw [he];rfl
  · simp only [Wave.batch,Wave.clamp cap,push]

theorem closed (g : Book E K r b) (q : c.At) (X Y : Labels E r) (m : Wave.Mark (V E r)) :
    (next g q X Y m).closed = g.close m := by
  unfold next close
  dsimp only
  split
  next he => simp [he]
  · rfl

theorem run (net : Network g q X Y Δ) (deck : Deck g q X Y s)
    (clock : Clock s r m.time) (cap : ∀ w, m.label w ≤ 5*r+1)
    (core : Select.Core g s m) (issued : ∀ a, Select.Issued g a s m) :
    ∃ k t, Exec (sequence Select.banks) s k t ∧
      k ≤ budget g q (Wave.front (order g.left g.right g.labels) m) + 12 ∧
      Stable s t ∧ g.Still s t ∧
      Mate.Image g.directory t (next g q X Y m).label ∧
      ∀ a, g.Live a t (next g q X Y m).closed := by
  have times (v) (hv : v ∈ Select.queue g Select.banks m) : m.label v = m.time := by
    rw [Select.active] at hv
    exact (of_decide_eq_true (List.mem_filter.mp hv).2).2
  obtain ⟨k,t,e,hk,fr,st,out⟩ := schedule net deck clock cap core.dist times core.fits issued
  rw [Select.active] at hk out
  refine ⟨k,t,e,hk,fr,st,?_,?_⟩
  · rw [label _ _ _ _ cap];exact out
  · intro a
    rw [closed]
    exact ((issued a).keep core.fits (keeps st fr _)).1.1

end WMI.GX.Net.Physical.Book.Dispatch
