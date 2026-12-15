import WMI.SearchEmitControl

/-! # Chronological generation, exact truncation and callback accounting -/
namespace WMI.Search.Emit
open Cut Cut.Frozen Stack WMI.RAM
variable {b p z d k room : ℕ} {f : Frozen} {v w : Node} {m : Marks} {s t : State b}
variable {ss : List Seed} {vs : Seen} {es xs ys out : List Event} {E : Engine b f}

def Produces (E : Engine b f) (s : State b) (k d : ℕ) (out es : List Event) :=
  ∃ t clocks, Exec (loop E.code) s clocks t ∧ clocks ≤ k+E.fees.cost es+1 ∧
    Protected E s t ∧ Parser.Tape t d (out++es) ∧ (t.reg 15).val = (out++es).length

theorem stop {vs : Seen} (h : Ready E s p z d ss vs out m k) (done : s.reg 20 = word b 0) :
    Produces E s k d out [] := by
  rw [Produces,List.append_nil]
  have high := h.data.high
  exact ⟨s,1,.stop done,by omega,Protected.id _ _,h.data.out,by rw [h.reg.count,word_exact (by omega)]⟩

theorem follow {stop : Bool} (tr : Transition E s k p z d ss vs (out++xs) m stop (E.fees.cost xs))
    (run : s.reg 20 ≠ word b 0)
    (cont : ∀ {t k'}, Ready E t p z d ss vs (out++xs) m k' → AfterTest t ss vs stop →
      Produces E t k' d (out++xs) ys) :
    Produces E s k d out (xs++ys) := by
  obtain ⟨t,n,k',he,hk,h,pr,on⟩ := tr
  obtain ⟨w,cpu,rest,bound,pr',tape,len⟩ := cont h on
  rw [List.append_assoc] at tape len
  refine ⟨w,_,.more run he rest,?_,pr.trans pr',tape,len⟩
  rw [Fees.add];omega

theorem Flight.run (fl : Flight f ss vs m es) (bounds : Room E z d room)
    (g : Ready E s p z d ss vs out m k) (on : guard s ss vs)
    (roots : ∀ a ∈ ss, E.ok (forget a.2)) (used : ∀ u ∈ vs, E.ok u) (seen : ∀ u ∈ vs, f.Was m u)
    (depth : vs.length ≤ out.length) (fits : out.length+(trim es).length ≤ room) :
    Produces E s k d out (trim es) := by
  have hw := bounds.width
  have ho := bounds.out
  have ha := bounds.stack
  induction fl generalizing p k s out with
  | done =>
    exact stop g on.2
  | @skip a ss j m es root old rest ih =>
    rw [List.forall_mem_cons] at roots
    obtain ⟨ok,others⟩ := roots
    rw [root] at ok
    have he : trim (.marker a.1 :: es) = [.marker a.1] ++ trim es := rfl
    rw [he] at fits ⊢
    rw [List.length_append,List.length_singleton] at fits
    apply follow (g.rootSkip on.1 root old ok (by omega)) (on.test g (by simp))
    intro t k' ready flag
    exact ih ready flag others used seen (by simp) (by rw [List.length_append,List.length_singleton];omega)
  | @begin a ss j m es root new rest ih =>
    obtain ⟨ok,others⟩ := List.forall_mem_cons.mp roots
    rw [root] at ok
    have he : trim (.marker a.1 :: .enter false j :: es) =
        [.marker a.1,.enter false j] ++ trim es := rfl
    rw [he] at fits ⊢
    simp only [List.length_append,List.length_cons,List.length_nil] at fits
    apply follow (g.rootEnter on.1 root new ok hw (by omega) (by omega)) (on.test g (by simp))
    intro t k' ready flag
    refine ih ready flag others (by simpa using ok) (by simp [f.was_mark]) ?_ ?_
    all_goals simp only [List.length_append,List.length_cons,List.length_nil];omega
  | @pop v vs ss m es miss rest ih =>
    obtain ⟨ok,others⟩ := List.forall_mem_cons.mp used
    have he : trim (.ret v :: es) = [.ret v] ++ trim es := rfl
    rw [he] at fits ⊢
    rw [List.length_append,List.length_singleton] at fits
    rw [List.length_cons] at depth
    apply follow (g.pop on.1 miss ok (seen _ (List.mem_cons_self ..)) (by omega)) (on.test g (by simp))
    intro t k' ready flag
    refine ih ready flag roots others (List.forall_mem_cons.mp seen).2 ?_ ?_
    all_goals rw [List.length_append,List.length_singleton];omega
  | @push v w vs ss m es hit rest ih =>
    have ok := used v (List.mem_cons_self ..)
    have good := E.closed v ok w (List.mem_of_find?_eq_some hit)
    rw [opening_trim] at fits ⊢
    rw [List.length_append] at fits
    have hp := open_pos f w
    apply follow (g.pushChild on.1 hit ok (seen _ (List.mem_cons_self ..)) hw (by omega) (by omega)) (on.test g (by simp))
    intro t k' ready flag
    cases e : halt f w with
    | false =>
      rw [e] at flag fits
      simp only [Bool.false_eq_true,ite_false] at fits ⊢
      refine ih ready flag roots (List.forall_mem_cons.mpr ⟨good,used⟩) ?_ ?_ ?_
      · intro y hy; exact (f.was_mark ..).mpr ((List.mem_cons.mp hy).imp_right (seen _))
      · rw [List.length_cons,List.length_append];omega
      · rw [List.length_append];omega
    | true =>
      rw [e] at flag
      exact stop ready flag

end WMI.Search.Emit

