import WMI.SearchCrossWalk

/-! # Materializing all callers in order -/
namespace WMI.Search.Cross
open WMI.RAM WMI.Search.Lanes

variable {b n p a k q d u : ℕ} {s t y : State b} {xs ys : List ℕ}

structure Matrix (s : State b) (d n p k q a : ℕ) : Prop where
  stride : (s.reg 1).val = 2^d
  dest : s.reg 2 = word b a
  size : s.reg 7 = word b n
  ptr : s.reg 40 = word b p
  count : s.reg 41 = word b k
  todo : s.reg 42 = word b q

theorem walk_keeps {clocks : ℕ} (run : Exec walk s clocks t)
    (j : Reg) (hj : (40 ≤ j.val ∧ j.val ≤ 42) ∨ j = 7) : t.reg j=s.reg j := by
  have ne (u : Reg) (le : u ≠ 7) (h : u.val < 40 ∨ 42 < u.val) : j ≠ u := by
    rintro rfl
    rcases hj with e|e
    · omega
    · contradiction
  apply PivotCache.Move.Preserves.value run
  simp only [walk,across,start,finish,enumerate,extract,Lanes.setup,bisect,
    Lanes.emit,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide) (by decide)

theorem each (h : Matrix s d n p k (q+1) a) (scale : Scale b d) (todo : k < 2^b)
    (fit : q+1 < 2^b) (sep : p+k*n < a+n)
    (space : a+(encode (chunks s p n k)).length < 2^b) :
    let rs := chunks s p n k
    ∃ t, Exec row s (12*k+bits rs*rate d+6) t ∧
      Record s t a (encode rs) ∧ Matrix t d n (p+1) k q (a+(encode rs).length) := by
  intro rs
  let z := execute setup s
  have init : Window z d n p k a := ⟨h.stride,h.dest,h.size,h.ptr,h.count⟩
  have eq : chunks z p n k = chunks s p n k := chunks_frame sep (by omega) (fun _ _ => rfl)
  obtain ⟨y,he,recorder,st⟩ := stripes init scale todo sep (by rw [eq];exact space)
  rw [eq] at he recorder
  have addr : y.reg 40 = word b p := (walk_keeps he _ (by decide)).trans h.ptr
  have left : y.reg 42 = word b (q+1) := (walk_keeps he _ (by decide)).trans h.todo
  let t := execute step y
  refine ⟨t,?_,?_,⟨st,recorder.1,(walk_keeps he _ (by decide)).trans h.size,?_,
    (walk_keeps he _ (by decide)).trans h.count,?_⟩⟩
  · rw [show 12*k+bits rs*rate d+6 =
      setup.length+(12*k+bits rs*rate d+1+step.length) by simp [setup,step];omega]
    exact .seq (block_exec _ _) (.seq he (block_exec _ _))
  · exact ⟨recorder.1,write_frame (t:=t) recorder.2.1 space (fun _ _ _ => rfl),fun i hi => recorder.2.2 i hi⟩
  · change Bin.eval .add (y.reg 40) (word b 1) = _
    rw [addr,Parser.add]
  · change Bin.eval .sub (y.reg 42) (word b 1) = _
    rw [left,Parser.sub (by omega) fit,Nat.add_sub_cancel]

theorem materialize (h : Matrix s d n p k q a) (scale : Scale b d) (todo : k < 2^b)
    (active : q ≤ n) (fit : n < 2^b) (sep : p+k*n+q ≤ a+n)
    (space : a+(encode (rows s p n k q)).length < 2^b) :
    let rs := rows s p n k q
    ∃ t, Exec allRows s (q*(12*k+8)+bits rs*rate d+1) t ∧ Record s t a (encode rs) := by
  induction q generalizing s p a with
  | zero =>
    simp only [rows,bits,List.map_nil,List.sum_nil,Nat.zero_mul]
    exact ⟨s,.stop h.todo,⟨h.dest,trivial,fun _ _ => rfl⟩⟩
  | succ q ih =>
    rw [rows] at space ⊢
    have split : encode (chunks s p n k ++ rows s (p+1) n k q) =
        encode (chunks s p n k) ++ encode (rows s (p+1) n k q) := List.flatMap_append
    rw [split,List.length_append] at space
    have flag : s.reg 42 ≠ word b 0 := by rw [h.todo];exact Emit.nz (by omega) (by omega)
    obtain ⟨y,he,recorder,next⟩ := each h scale todo (by omega) (by omega) (by omega)
    have rem : rows y (p+1) n k q = rows s (p+1) n k q :=
      rows_frame (a:=a) (by omega) (by omega) (fun z hz => recorder.2.2 z (.inl hz)) (by omega)
    have tail := ih next (by omega) (by omega) (by rw [rem];omega)
    dsimp only at tail
    rw [rem] at tail
    obtain ⟨t,loop,record'⟩ := tail
    dsimp only
    rw [split]
    refine ⟨t,?_,recorder.append record' (by omega)⟩
    have sum (x y : Parts) : bits (x++y) = bits x+bits y := by simp [bits]
    rw [sum,Nat.add_mul (bits _) (bits _),Nat.succ_mul q]
    refine Eq.mpr ?_ (show Exec allRows _ _ _ from Exec.more flag he loop)
    congr 1; omega

end WMI.Search.Cross
