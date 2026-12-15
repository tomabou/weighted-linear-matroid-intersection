import WMI.GXBits

/-!
# Fixed program for a word of independent arithmetic lanes

Every active bit of each plane participates. The input pointers can
coincide, and either array can also be the output. The clock depends on
the width in planes, not on the word width, population count, lane or
values. Every unrelated register and memory cell is preserved.
-/
namespace WMI.GX.Bits
open WMI.RAM

variable {b p q z w x y : Nat} {s t : State b} {g : Gate} {i : Fin b}

theorem unbit (x : Nat) : (x.testBit 0).toNat + 2*(x/2) = x := by
  rw [Nat.testBit_zero]
  by_cases h : x%2=1
  · simp only [decide_eq_true h,Bool.toNat_true]
    omega
  · simp only [decide_eq_false h,Bool.toNat_false]
    omega

theorem lane_head (l : Lane s p (w+1) i x) {m : Word b} (he : m.val = p) :
    bit (s.mem m) i = x.testBit 0 := by
  have h := l.2 0 (Nat.succ_pos w)
  rwa [Nat.add_zero,←he,word_round] at h

theorem half {u : Nat} (l : Lane s u (w+1) i x) (h : Ready s p q z (w+1))
    (hu : u+(w+1)<2^b) (hs : u = z ∨ u+(w+1) ≤ z ∨ z+(w+1) ≤ u) (g : Gate) :
    Lane (execute (step g) s) (u+1) w i (x/2) := by
  refine ⟨?_,?_⟩
  · have := l.1
    rw [Nat.pow_succ] at this
    omega
  · intro j hj
    have hn : word b (u+1+j) ≠ s.reg 112 := by
      intro he
      have hm := congrArg Fin.val he
      rw [word_exact (by omega),h.out] at hm
      omega
    rw [(step_data g s).2,ite_eq_right hn,Nat.testBit_div_two,show u+1+j=u+(j+1) by omega]
    exact l.2 _ (Nat.succ_lt_succ hj)

theorem consLane {v : Nat} {c : Bool} (l : Lane t (z+1) w i v)
    (h : bit (t.mem (word b z)) i = c) : Lane t z (w+1) i (c.toNat+2*v) := by
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  refine ⟨?_,?_⟩
  · rw [Nat.pow_succ]
    have := l.1
    omega
  · intro j hj
    cases j with
    | zero =>
      rw [Nat.add_zero,h,Nat.testBit_zero,show (c.toNat+2*v)%2=c.toNat by omega]
      cases c <;> rfl
    | succ j =>
      rw [Nat.testBit_succ,show (c.toNat+2*v)/2=v by omega,show z+(j+1) = z+1+j by omega]
      exact l.2 _ (Nat.lt_of_succ_lt_succ hj)

theorem one_gate (h : Ready s p q z (w+1)) (l : Lane s p (w+1) i x)
    (r : Lane s q (w+1) i y) (g : Gate) :
    let u := execute (step g) s
    Spec g 1 (x.testBit 0).toNat (y.testBit 0).toNat (bit (s.reg 114) i)
      (bit (u.mem (word b z)) i).toNat (bit (u.reg 114) i) := by
  intro u
  have addr : word b z = s.reg 112 := by rw [←h.out,word_round]
  have hd : bit (u.mem (word b z)) i = bit (read g s).1 i := by
    rw [show u = execute (step g) s from rfl,(step_data g s).2,ite_eq_left addr]
  have he := mix_cell g (s.mem (s.reg 110)) (s.mem (s.reg 111)) (s.reg 114) i
  rw [lane_head l h.x,lane_head r h.y] at he
  rw [hd,show u.reg 114 = (read g s).2 from (step_data g s).1]
  have hm := local_spec g (x.testBit 0) (y.testBit 0) (bit (s.reg 114) i)
  rw [←he] at hm
  exact hm

theorem extend (h : Ready s p q z (w+1))
    (fr : Frame (execute (step g) s) t (z+1) w)
    (u : Effect g (execute (step g) s) t (p+1) (q+1) (z+1) w) :
    Effect g s t p q z (w+1) := by
  intro i x y l r
  obtain ⟨v,lv,hv⟩ := u _ _ _ (half l h h.px h.safeX g) (half r h h.py h.safeY g)
  have hpre : (word b z).val < z+1 := by
    have := h.pz
    rw [word_exact (by omega)];omega
  have hz := fr.mem _ (.inl hpre)
  refine ⟨_,consLane lv (congrArg (fun a => bit a i) hz),?_⟩
  have hh := join (one_gate h l r g) hv
  rw [unbit x,unbit y] at hh
  exact hh

theorem frame (h : Ready s p q z (w+1)) (fr : Frame (execute (step g) s) t (z+1) w) :
    Frame s t z (w+1) := by
  refine ⟨fun i hi => (fr.reg i hi).trans (step_frame g s i hi),?_⟩
  intro a ha
  have he : a ≠ s.reg 112 := by rintro rfl; have := h.out;omega
  rw [fr.mem a (by omega),(step_data g s).2,ite_eq_right he]

theorem run (g : Gate) (h : Ready s p q z w) :
    ∃ t : State b, Exec (code g) s (clocks g w) t ∧ Frame s t z w ∧ Effect g s t p q z w := by
  induction w generalizing p q z s with
  | zero =>
    have hn : s.reg 113 = word b 0 := by rw [←h.count,word_round]
    refine ⟨s,.stop hn,⟨by simp,by simp⟩,?_⟩
    intro i x y l r
    have hx : x=0 := by simpa using l.1
    have hy : y=0 := by simpa using r.1
    refine ⟨0,by simp [Lane],?_⟩
    cases g <;> simp [Spec,hx,hy]
  | succ w ih =>
    have hn : s.reg 113 ≠ word b 0 := by
      intro he
      have hk := h.count
      rw [he,word_val,Nat.zero_mod] at hk
      omega
    obtain ⟨t,loop,fr,eff⟩ := ih (h.next g)
    refine ⟨t,?_,frame h fr,extend h fr eff⟩
    have hc : clocks g (w+1) = 1+(step g).length+1+clocks g w := by
      unfold clocks
      rw [Nat.mul_succ]
      omega
    rw [hc]
    exact .more hn (block_exec _ _) loop

theorem borrow {x y z w : Nat} {out : Bool}
    (h : Spec .minus w x y false z out) (hz : z < 2^w) :
    out = decide (x<y) ∧ (x ≥ y → z = x-y) := by
  cases out <;> simp [Spec] at * <;> omega

theorem sum {x y z w : Nat} {out : Bool}
    (h : Spec .plus w x y false z out) (hw : x+y < 2^w) :
    out = false ∧ z = x+y := by
  cases out <;> simp [Spec] at * <;> omega

end WMI.GX.Bits
