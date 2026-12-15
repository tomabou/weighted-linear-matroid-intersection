import WMI.GXTransfer

/-!
# Finding the adjustment and applying it on the original records

The register input to the signed lift command is the minimum computed
by extraction, not an extra endpoint or an advice word. The old tape
precondition ignores *all* old distance fields.
-/
namespace WMI.GX.Net.Physical.Book.Link.Emit
open WMI.RAM WMI.GX.Bits WMI.GX.Dist Lane Lane.Stream

variable {E K : Type} {r b p a n j D top : ℕ} {g : Book E K r b} {s t z : State b}
variable {v : V E r} {vs : List (V E r)} {es : List Adjust.Entry}

def applyCode := Cmd.seq code Adjust.code
def cost (n r : ℕ) := (11+ticks r n)+(23*n+3)

theorem controls {k : ℕ} (h : Exec applyCode s k t) : WMI.PivotCache.Bank.Controls s t := by
  intro j hj
  apply WMI.Packed.Rows.saved h
  simp only [WMI.PivotCache.Bank.Control,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

variable [Field K] [DecidableEq E] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {q : c.At} {d : V E r → ℕ}

structure Cut (q : c.At) (d : V E r → ℕ) (D : ℕ) : Prop where
  le : D ≤ 5*r+1
  member : ∃ i k, q.b₁ i = .inr k ∧ d (true,.inr k) = D
  lower : ∀ i k, q.b₁ i = .inr k → D ≤ d (true,.inr k)

theorem visit_le (q : c.At) (d : V E r → ℕ) (vs : List (V E r)) (j : ℕ) :
    visit q d vs j ≤ j := by
  induction vs generalizing j with
  | nil => exact le_rfl
  | cons v vs ih =>
    change visit q d vs (update q v j (d v)) ≤ _
    apply (ih _).trans
    unfold update
    split <;> omega

theorem visit_member (h : Ends q v) (mem : v ∈ vs) (d : V E r → ℕ) (j : ℕ) :
    visit q d vs j ≤ d v := by
  induction vs generalizing j with
  | nil => simp at mem
  | cons w vs ih =>
    change visit q d vs (update q w j (d w)) ≤ _
    rcases List.mem_cons.mp mem with rfl|hm
    · apply (visit_le _ _ _ _).trans
      rw [update,ite_eq_left h]
      exact min_le_right _ _
    · exact ih hm _

theorem Cut.minimum (h : Cut q d D) (cover : ∀ v, v ∈ vs) :
    visit q d vs (5*r+1) = D := by
  have low (l : List (V E r)) (u : ℕ) (hu : D ≤ u) : D ≤ visit q d l u := by
    induction l generalizing u with
    | nil => exact hu
    | cons v l ih =>
      change D ≤ visit q d l (update q v u (d v))
      apply ih
      unfold update
      split
      next he =>
        obtain ⟨i,k,hk,rfl⟩ := he
        exact le_min hu (h.lower _ _ hk)
      exact hu
  obtain ⟨i,k,hk,eq⟩ := h.member
  exact le_antisymm ((visit_member ⟨i,k,hk,rfl⟩ (cover _) d _).trans eq.le) (low _ _ h.le)

structure Args (g : Book E K r b) (q : c.At) (s : State b) (p a top : ℕ)
    (vs : List (V E r)) (es : List Adjust.Entry) : Prop where
  rank : s.reg 102 = word b r
  width : (s.reg 225).val = planes r
  peak : s.reg 226 = word b top
  table : s.reg 227 = word b p
  key : s.reg 230 = word b a
  count : s.reg 231 = word b vs.length
  big : 1 < b
  limit : 29*r+5 < 2^b
  slots : Slots g q s p vs
  cover : ∀ v, v ∈ vs
  old : Old s a es
  gap : p+4*vs.length ≤ a ∨ (a+4*vs.length ≤ p ∧ p+4*vs.length < 2^b)
  space : a + 4*vs.length ≤ g.space.base

theorem execute_apply (h : Args g q s p a top vs es) (img : Mate.Image g.directory s d)
    (cut : Cut q d D) (bound : ∀ v, d v ≤ 5*r+1)
    (agree : vs.map d = es.map Adjust.Entry.dist)
    (legal : ∀ e ∈ es, Adjust.Legal b top D e)
    (prio : (D+1)*(top+1) ≤ 2^b) :
    ∃ t, Exec applyCode s (cost vs.length r) t ∧
      Adjust.Tape t a (es.map (Adjust.update top D)) ∧
      Adjust.Outside s t a (4*vs.length) ∧ Mate.Image g.directory t d := by
  have size : vs.length = es.length := by simpa only [List.length_map] using congrArg List.length agree
  have hi : g.space.base < 2^b := (Nat.le_add_right _ _).trans_lt g.space.capacity
  have room := h.space.trans_lt hi
  have lo : p+4*vs.length < 2^b := by have := h.gap; omega
  have start := openReady h.rank h.limit h.big h.width h.table h.key h.count lo room
  have hb := h.limit
  have fit (v) : d v < 2^b := (bound v).trans_lt (by omega)
  have old : Old (execute setup s) a es := h.old
  obtain ⟨u,e,hu,tape,fr⟩ := loop_run start (h.slots.agree rfl) old img fit h.gap h.space agree
  rw [cut.minimum h.cover] at hu
  have hm : u.reg 223 = word b top :=
    (WMI.Packed.Rows.saved e 223 (by decide)).trans h.peak
  have hc : u.reg 224 = word b D := by rw [←hu,word_round]
  have hp : u.reg 230 = word b a :=
    (WMI.Packed.Rows.saved e 230 (by decide)).trans h.key
  have hn : u.reg 231 = word b es.length := by
    rw [←size]
    exact (WMI.Packed.Rows.saved e 231 (by decide)).trans h.count
  have hd : D < 2^b := cut.le.trans_lt (by omega)
  obtain ⟨t,et,out,ft⟩ := Adjust.program tape legal (by omega) prio hd hp hn hm hc
  rw [←size] at et ft
  have frame : Adjust.Outside s t a (4*vs.length) :=
    fun x hx => (ft x hx).trans (fr x hx)
  exact ⟨t,.seq (.seq (block_exec _ _) e) et,out,frame,
    pass img (fun x hx => frame x (.inr (h.space.trans hx)))⟩

end WMI.GX.Net.Physical.Book.Link.Emit
