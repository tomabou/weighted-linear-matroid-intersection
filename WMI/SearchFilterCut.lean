import WMI.SearchFilterBatch

/-!
# Packed cells through the first-call tape

No support matrix is assumed. The strided zero-symbol plane, the
live-target plane, and the two serialized prices determine a crossing.
The loop explicitly computes the rectangle size. Reading the emitted
count-prefixed lane records in priority order gives the exact direct
cut semantics, including every seed marker and both private caps.
-/
namespace WMI.Search.Cross.Filter
open WMI.RAM WMI.GX.Bits WMI.GX.Net.Lane

variable {b n p a k q d u w c da r : ℕ} {s t y : State b} {x : Word b}

variable {z : ℕ}

theorem samples_of {i : Fin b} {flags : List Bool}
    (h : ∀ j, ∀ hj : j < flags.length,
      bit (s.mem (word b (p+j))) i = flags[j]) :
    Mask.samples s i p flags.length = flags := by
  induction flags generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,Mask.samples,ih]
    · exact congrArg (· :: xs) (h 0 (by simp))
    · intro j hj
      rw [Nat.add_assoc,Nat.add_comm 1 j]
      exact h (j+1) (by simp [hj])

def cost (b d n k w : ℕ) := 3+(k*n*(10*w+13)+1)+cycles b d n k+1

theorem cut (chunk : Node → ℕ) (lane : Node → Fin b) (cols : Seen)
    (support : Search.Support) (caps : Budget) (sk : Skeleton) (tab : Low) (hi low : Seen)
    (nd : cols.Nodup) (text : command.span < 2^b)
    (xs : List Packet) (hx : xs = Search.walk id Packet.cost sk hi caps (fun _ _ => []))
    (h : Inputs s p (Mask.queries xs).length k a d z c da w)
    (valid : ∀ x ∈ cols, chunk x < k)
    (input : ∀ x ∈ cols, ∀ j, ∀ hj : j < (Mask.queries xs).length,
      bit (available s z c da w (chunk x*(Mask.queries xs).length+j)) (lane x) =
        support (Mask.queries xs)[j] x) :
    ∃ t cpu rs, run (compile command) cpu (word b 0) s = some t ∧
      cpu ≤ cost b d (Mask.queries xs).length k w ∧
      rs.length = (Mask.queries xs).length*k ∧ bits rs ≤ k*b ∧
      t.reg 2 = word b (a+(encode rs).length) ∧ Lanes.Written t a (encode rs) ∧
      (∀ y : Word b, y.val < p → t.mem y = s.mem y) ∧
      interpret chunk lane cols k rs xs = firstRows cols support [] xs ∧
      commit caps (clip total caps (lowerPass tab low caps (interpret chunk lane cols k rs xs))) =
        commit caps (direct tab (Search.materialize (Search.table cols support) sk) hi low).2.1 := by
  obtain ⟨u,pre,args,fr,out⟩ := run_filter h
  obtain ⟨t,cpu,go,hc,ptr,written,masks,post⟩ := exec args
  let n := (Mask.queries xs).length
  have physical (x : Node) (hx : x ∈ cols) :
      Mask.samples u (lane x) (p+chunk x*n) n =
        (Mask.queries xs).map (fun r => support r x) := by
    have ap := samples_of (s:=u) (i:=lane x) (p:=p+chunk x*n)
      (flags:=(Mask.queries xs).map (fun r => support r x)) (by
        intro j hj
        rw [List.length_map] at hj
        have cap := Nat.mul_le_mul_right n (show chunk x+1 ≤ k from valid _ hx)
        rw [Nat.succ_mul] at cap
        rw [Nat.add_assoc,out _ (by change chunk x*n+j < k*n;change j<n at hj;omega),
          List.getElem_map]
        exact input _ hx _ hj)
    rw [List.length_map] at ap;exact ap
  have small := bits_le (limited masks)
  let rs := rows t p n k n
  have view : interpret chunk lane cols k rs xs = firstRows cols support [] xs := by
    refine (translate chunk lane cols t p n k 0 xs valid).trans ?_
    apply Mask.decode_blocks
    intro x hx'
    rw [Nat.add_zero,masks _ (valid x hx'),physical _ hx']
    rfl
  refine ⟨t,_,rs,(Exec.seq pre go).run_compile text,?_,rows_length _ _ _ _ _,small,ptr,written,
    ?_,view,?_⟩
  · unfold cost;omega
  · intro y hy
    have := h.separate
    exact (post y (.inl hy) (.inl (by omega))).trans (fr y (.inl hy))
  · rw [view,hx]
    change commit caps (scheduleRows caps sk tab cols support hi low) = _
    rw [scheduleRows_exact _ _ _ _ _ nd,commit_clip]

end WMI.Search.Cross.Filter
