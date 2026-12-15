import WMI.GXRankKeep
import WMI.GXRankSorted

/-!
# A single physical threshold, signed-price and normalization program

The same finite instruction tree produces distances, computes the
minimum, updates *signed* prices, and normalizes the new priorities.
No distance, cutoff, permutation or replacement key is an input.
Beyond the search arena only 5 endpoint words per endpoint plus two
literal slack cells suffice for all eight radix passes.
-/
namespace WMI.GX.Net.Physical.Book.Link
open WMI.RAM WMI.GX.Bits WMI.GX.Dist Lane Lane.Stream

variable {E K : Type} {r b p a n D top Δ : ℕ} {g : Book E K r b} {s t : State b}
variable {vs : List (V E r)} {es : List Adjust.Entry}

def RankRoom (g : Book E K r b) (s : State b) (n : ℕ) :=
  s.reg 242 = word b g.limit ∧ g.limit+5*n+2 < 2^b ∧ Cost.Radix.baseBits n*8 ≤ b

def NormalFrame (g : Book E K r b) (s t : State b) (a n : ℕ) :=
  ∀ x : Word b, (x.val < g.space.base ∨ g.limit+5*n+2 ≤ x.val) →
    (x.val < a ∨ a+4*n ≤ x.val) → t.mem x = s.mem x

theorem before_limit (g : Book E K r b) : g.space.base ≤ g.limit :=
  ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

theorem last_le (p n : ℕ) : Rank.last p n ≤ p+5*n+2 := by
  by_cases hn : n = 0
  · subst n;change p+0+0+2+0 ≤ p+5*0+2;omega
  have := Cost.Radix.base_le (by omega : 0 < n)
  change p+n+n+Cost.Radix.base n+n ≤ _
  omega

theorem RankRoom.bounds (space : RankRoom g s n) (below : a+4*n ≤ g.space.base) :
    Rank.Bounds b a g.limit n :=
  ⟨below.trans (before_limit _),(last_le _ _).trans_lt space.2.1,space.2.2⟩

theorem enough (legal : ∀ e ∈ es, Adjust.Legal b top D e)
    (prio : (D+1)*(top+1) ≤ (Cost.Radix.base es.length)^8) :
    Rank.Small (es.map (Adjust.update top D)) := by
  rintro ⟨j,hi⟩
  rw [List.length_map] at hi
  have bound := (legal _ (List.getElem_mem hi)).1
  simp only [Rank.rawAt,Fin.getElem_fin,List.getElem_map,List.length_map,Adjust.update,liftBy]
  exact (priorityKey_bound bound (Nat.sub_le _ _)).trans_le prio

variable [Field K] [DecidableEq E] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {q : c.At} {X Y : Labels E r} [DecidableEq K] [Fintype E]

def normalCost (g : Book E K r b) (q : c.At) (X Y : Labels E r) (n : ℕ) :=
  overhead g.labels.length r b n + 40*Dispatch.reservation g q X Y + 484*(n+1)

theorem normalize_run (net : Desc.Network g q X Y Δ) (h : Keys g q X Y s p a top vs es)
    (room : RankRoom g s vs.length)
    (cut : Emit.Cut q (distances g q X Y) D)
    (agree : vs.map (distances g q X Y) = es.map Adjust.Entry.dist)
    (legal : ∀ e ∈ es, Adjust.Legal b top D e)
    (prio : (D+1)*(top+1) ≤ (Cost.Radix.base vs.length)^8) :
    let lifted := es.map (Adjust.update top D)
    ∃ k t, Exec adjustRank s k t ∧ k ≤ normalCost g q X Y vs.length ∧
      WMI.PivotCache.Bank.Controls s t ∧ NormalFrame g s t a vs.length ∧
      t.reg 230 = word b a ∧ t.reg 231 = word b vs.length ∧ t.reg 242 = word b g.limit ∧
      Adjust.Tape t a (lifted.map (normalize (levels lifted))) ∧
      Mate.Image g.directory t (distances g q X Y) ∧
      Rank.ByPriority t g.limit (lifted.map (normalize (levels lifted))) := by
  intro lifted
  have size : lifted.length = vs.length := by rw [List.length_map,←h.len]
  have fit : (D+1)*(top+1) ≤ 2^b := by
    rw [Cost.Radix.base,←Nat.pow_mul] at prio
    exact prio.trans (Nat.pow_le_pow_right (by decide) room.2.2)
  obtain ⟨k,u,eu,hk,ctrl,out,tape,img⟩ :=
    run net h.backup_ready cut agree legal fit
  have ptr := program_saved net h.backup_ready eu
  have bounds := room.bounds h.space
  have ord : Rank.Small lifted := enough legal (by rw [←h.len];exact prio)
  obtain ⟨t,et,fin,reg,fr⟩ := Rank.run (size.symm ▸ bounds) ord tape
    ((ptr 240 (by decide)).trans h.keys) ((ptr 241 (by decide)).trans (by rw [size];exact h.size))
    ((ptr 242 (by decide)).trans room.1)
  have last : Rank.last g.limit lifted.length ≤ g.limit+5*vs.length+2 :=
    by rw [size];exact last_le _ _
  have store (x : Word b) (h₁ : x.val < g.space.base ∨ g.limit+5*vs.length+2 ≤ x.val)
      (h₂ : x.val < a ∨ a+4*vs.length ≤ x.val) : t.mem x = s.mem x := by
    have hl := before_limit g
    exact (fr _ (by rw [size];exact h₂) (by omega)).trans (out x (by omega) h₂)
  have hold (j : Reg) (hj : 239 < j.val) : t.reg j = (execute backup s).reg j :=
    (reg _ (by unfold Rank.Active;omega)).trans (ptr _ hj)
  have exec : Exec adjustRank s (2+(k+(Rank.clocksUsed lifted.length+2))) (execute restore t) :=
    .seq (block_exec _ _) (.seq eu (.seq et (block_exec _ _)))
  refine ⟨_,_,exec,?_,?_,store,(hold 240 (by decide)).trans h.keys,
    (hold 241 (by decide)).trans h.size,(hold 242 (by decide)).trans room.1,?_,?_,?_⟩
  · rw [size]
    have := Rank.ticks_le vs.length
    unfold normalCost
    omega
  · intro j hj
    exact (restore_controls t j hj).trans ((rank_controls reg j hj).trans
      ((ctrl j hj).trans (backup_controls s j hj)))
  · apply Rank.tape_below (t:=execute restore t) fin _ (fun _ _ => rfl)
    rw [List.length_map,size]
    exact h.space.trans_lt ((before_limit g).trans_lt (by have := room.2.1;omega))
  · apply image_between img
    intro x hx hy
    exact fr _ (by rw [size];exact .inr (h.space.trans hx)) (.inl hy)
  · obtain ⟨ord',mon,indices⟩ := Rank.byPriority (size.symm ▸ bounds) ord tape
      ((ptr 240 (by decide)).trans h.keys) ((ptr 241 (by decide)).trans (by rw [size];exact h.size))
      ((ptr 242 (by decide)).trans room.1) et
    exact ⟨ord',mon,indices⟩

end WMI.GX.Net.Physical.Book.Link
