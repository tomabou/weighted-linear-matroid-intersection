import WMI.SearchCrossFast

/-!
# The physical first-call tape refines a cut

Each row consumes exactly k count-prefixed lists. The view below
interprets only those lists, not the overwritten support words.
Inherited seeds and frame markers are retained even when there is
no crossing on a row. Trial rejection, early success and extension
all agree with the uncapped direct traversal at its first stop.
-/
namespace WMI.Search.Cross
open WMI.RAM WMI.Search.Lanes

variable {b n p a k q d u : ℕ} {s t y : State b} {xs ys : List ℕ}

theorem chunk_get (s : State b) (p n : ℕ) {j k : ℕ} (hj : j < k) :
    (chunks s p n k)[j]? = some (indices (s.mem (word b (p+j*n)))) := by
  induction k generalizing p j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [chunks]
    | succ j =>
      rw [chunks,List.getElem?_cons_succ,ih _ (by omega),Nat.succ_mul,
        show p+n+j*n = p+(j*n+n) by omega]

def read (rs : Parts) (j i : ℕ) : Bool :=
  decide (i ∈ (rs[j]?).getD [])

def interpret (chunk : Node → ℕ) (lane : Node → Fin b) (cols : Seen) (k : ℕ) :
    Parts → List Packet → List Token
  | _,[] => []
  | rs,.frame e::xs => .keep e :: interpret chunk lane cols k rs xs
  | rs,.seed v::xs => .plain v :: interpret chunk lane cols k rs xs
  | rs,.row _::xs =>
    ((cols.filter (fun x => read (rs.take k) (chunk x) (lane x).val)).map .cross) ++
      interpret chunk lane cols k (rs.drop k) xs

theorem translate (chunk : Node → ℕ) (lane : Node → Fin b) (cols : Seen)
    (s : State b) (p n k q : ℕ) (xs : List Packet)
    (valid : ∀ x ∈ cols, chunk x < k) :
    interpret chunk lane cols k (rows s (p+q) n k (Mask.queries xs).length) xs =
      Mask.decodeBlocks (fun x => p+chunk x*n) s lane cols q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | frame | seed =>
      simp only [interpret,Mask.decodeBlocks,Mask.queries,ih]
    | row v =>
      let a := chunks s (p+q) n k
      let tail := rows s (p+q+1) n k (Mask.queries xs).length
      have h : a.length = k := chunks_length _ _ _ _
      have take : (a ++ tail).take k = a := by rw [← h];exact List.take_left
      have drop : (a ++ tail).drop k = tail := by rw [← h];exact List.drop_left
      simp only [interpret,Mask.decodeBlocks,Mask.queries,List.length_cons,rows]
      rw [take,drop]
      have now : interpret chunk lane cols k tail xs =
          Mask.decodeBlocks (fun x => p+chunk x*n) s lane cols (q+1) xs := by
        unfold tail;rw [Nat.add_assoc];exact ih _
      rw [now]
      congr 2
      apply List.filter_congr
      intro x hx
      unfold read a
      rw [chunk_get _ _ _ (valid x hx),show p+q+chunk x*n = p+chunk x*n+q by omega]
      simp [indices,(lane x).isLt]

theorem program (h : Args s p n k a d) (text : code.span < 2^b) :
    ∃ t c rs, run (compile code) c (word b 0) s = some t ∧ c ≤ cycles b d n k+1 ∧
      rs = rows t p n k n ∧ rs.length = n*k ∧ bits rs ≤ k*b ∧
      t.reg 2 = word b (a+(encode rs).length) ∧ Written t a (encode rs) ∧
      (∀ j < k, ∀ i : Fin b, Mask.samples t i (p+j*n) n =
        Mask.hits false (Mask.samples s i (p+j*n) n)) ∧
      (∀ z : Word b, (z.val < p ∨ p+k*n ≤ z.val) →
        (z.val < a ∨ a+(encode rs).length ≤ z.val) → t.mem z=s.mem z) := by
  obtain ⟨t,c,run,hc,endptr,data,masks,frame⟩ := exec h
  exact ⟨t,c+1,_,run.run_compile text,by omega,rfl,rows_length _ _ _ _ _,
    bits_le (limited masks),endptr,data,masks,frame⟩

theorem cut (chunk : Node → ℕ) (lane : Node → Fin b) (cols : Seen)
    (support : Support) (caps : Budget) (sk : Skeleton) (tab : Low) (hi low : Seen)
    (nd : cols.Nodup) (text : code.span < 2^b)
    (xs : List Packet) (hx : xs = Search.walk id Packet.cost sk hi caps (fun _ _ => []))
    (h : Args s p (Mask.queries xs).length k a d)
    (valid : ∀ x ∈ cols, chunk x < k)
    (input : ∀ x ∈ cols,
      Mask.samples s (lane x) (p+chunk x*(Mask.queries xs).length) (Mask.queries xs).length =
        (Mask.queries xs).map (fun r => support r x)) :
    ∃ t c rs, run (compile code) c (word b 0) s = some t ∧
      c ≤ cycles b d (Mask.queries xs).length k+1 ∧
      rs.length = (Mask.queries xs).length*k ∧ bits rs ≤ k*b ∧
      t.reg 2 = word b (a+(encode rs).length) ∧ Written t a (encode rs) ∧
      interpret chunk lane cols k rs xs = firstRows cols support [] xs ∧
      commit caps (clip total caps (lowerPass tab low caps (interpret chunk lane cols k rs xs))) =
        commit caps (direct tab (Search.materialize (table cols support) sk) hi low).2.1 := by
  obtain ⟨t,c,rs,run,hc,eq,width,small,ptr,written,masks,_⟩ := program h text
  have exactView : interpret chunk lane cols k rs xs = firstRows cols support [] xs := by
    rw [eq]
    refine (translate chunk lane cols t p (Mask.queries xs).length k 0 xs valid).trans ?_
    apply Mask.decode_blocks
    intro x hx'
    rw [Nat.add_zero,masks _ (valid x hx'),input x hx']
    rfl
  refine ⟨t,c,rs,run,hc,width,small,ptr,written,exactView,?_⟩
  rw [exactView,hx]
  change commit caps (scheduleRows caps sk tab cols support hi low) = _
  rw [scheduleRows_exact _ _ _ _ _ nd,commit_clip]

end WMI.Search.Cross
