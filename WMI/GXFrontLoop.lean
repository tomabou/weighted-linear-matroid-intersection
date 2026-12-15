import WMI.GXFrontStep

/-!
# A complete activation scan with one branchable output word

Reads k packets (w distance planes each), comparing with one
broadcast threshold packet. The open/frontier area is interleaved,
so only 2k writable words are needed. Includes loop control costs.
-/
namespace WMI.GX.Bits.Front
open WMI.RAM

variable {b p q w a k x y d : Nat} {s u t : State b} {i : Fin b}

theorem Outside.lane (fr : Outside s u a k) (hs : a < 2^b)
    (hp : p+w ≤ a) (l : Lane s p w i x) : Lane u p w i x := by
  refine ⟨l.1,?_⟩
  intro j hj
  rw [fr.2 _ (.inl (by rw [word_exact (by omega)];omega))]
  exact l.2 _ hj

theorem Marked.keep (m : Marked s u p q a w) (fr : Outside u t (a+2) k)
    (hs : a+1 < 2^b) : Marked s t p q a w := by
  constructor
  · intro i x y l r
    rw [fr.2 _ (.inl (by rw [word_exact hs];omega))]
    exact m.front _ _ _ l r
  · intro i x y l r
    rw [fr.2 _ (.inl (by rw [word_exact (by omega)];omega))]
    exact m.pending _ _ _ l r

theorem Marked.transport (m : Marked u t p q d w) (fr : Outside s u a 1)
    (hs : d < 2^b) (hd : a+2 ≤ d) (hp : p+w ≤ a) (hq : q+w ≤ a) :
    Marked s t p q d w := by
  have stable := fr.2 (word b d) (.inr (by rw [word_exact hs];omega))
  constructor
  · intro i x y l r
    rw [m.front i _ _ (fr.lane (by omega) hp l) (fr.lane (by omega) hq r),stable]
  · intro i x y l r
    rw [m.pending i _ _ (fr.lane (by omega) hp l) (fr.lane (by omega) hq r),stable]

def FrontBit (t : State b) (a k : Nat) (i : Fin b) :=
  ∃ j < k, bit (t.mem (word b (a+2*j+1))) i = true

theorem front_succ (t : State b) (a k : Nat) (i : Fin b) :
    FrontBit t a (k+1) i ↔ bit (t.mem (word b (a+1))) i = true ∨ FrontBit t (a+2) k i := by
  constructor
  · rintro ⟨j,hj,h⟩
    cases j with
    | zero => exact .inl h
    | succ j =>
      right
      exact ⟨j,Nat.lt_of_succ_lt_succ hj,by rw [show a+2+2*j = a+2*(j+1) by omega];exact h⟩
  · rintro (h|⟨j,hj,h⟩)
    · exact ⟨0,Nat.succ_pos _,h⟩
    · exact ⟨j+1,Nat.succ_lt_succ hj,by rw [show a+2*(j+1) = a+2+2*j by omega];exact h⟩

theorem sweep (h : Args s p q a w k) :
    ∃ t, Exec loop s ((11*w+17)*k+1) t ∧ Outside s t a k ∧
      (∀ j < k, Marked s t (p+j*w) q (a+2*j) w) ∧
      ∀ i, bit (t.reg 107) i = true ↔ bit (s.reg 107) i = true ∨ FrontBit t a k i := by
  induction k generalizing s p a with
  | zero =>
    have hz : s.reg 109 = word b 0 := by rw [←h.count,word_round]
    exact ⟨s,.stop hz,⟨fun _ _ => rfl,fun _ _ => rfl⟩,by simp,by simp [FrontBit]⟩
  | succ k ih =>
    have hp : s.reg 109 ≠ word b 0 := by
      intro he
      have hn := h.count
      rw [he,word_val,Nat.zero_mod] at hn
      omega
    obtain ⟨u,e,n,g,m,flag⟩ := one h
    obtain ⟨t,f,fr,marked,report⟩ := ih n
    have hs := h.space
    refine ⟨t,?_,⟨fun j hj => (fr.1 _ hj).trans (g.1 _ hj),fun j hj =>
      (fr.2 _ (by omega)).trans (g.2 _ (by omega))⟩,?_,?_⟩
    · rw [show (11*w+17)*(k+1)+1 = 1+(11*w+15)+1+((11*w+17)*k+1) by
        rw [Nat.mul_succ];omega]
      exact .more hp e f
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.zero_mul,Nat.add_zero,Nat.mul_zero,Nat.add_zero]
        exact m.keep fr (by omega)
      | succ j =>
        have hd := h.dist
        have ht := h.tensor
        have hjw := Nat.mul_le_mul_right w hj
        rw [Nat.succ_mul,Nat.succ_mul] at hjw
        rw [Nat.succ_mul]
        rw [show p+(j*w+w)=p+w+j*w by omega,show a+2*(j+1)=a+2+2*j by omega]
        exact (marked j (by omega)).transport g (by omega) (by omega) (by omega) ht
    · intro i
      rw [report,flag,front_succ,fr.2 _ (.inl (by rw [word_exact (by omega)];omega)),or_assoc]

def scan := Cmd.seq (.op (.lit 107 0)) loop
def cost (w k : Nat) := (11*w+17)*k+2

theorem execute_scan (h : Args s p q a w k) :
    ∃ t, Exec scan s (cost w k) t ∧ Outside s t a k ∧
      (∀ j < k, Marked s t (p+j*w) q (a+2*j) w) ∧
      ∀ i, bit (t.reg 107) i = true ↔ FrontBit t a k i := by
  let u := s.put 107 (word b 0)
  have hu : Args u p q a w k := ⟨h.data,h.time,h.alive,h.width,h.count,h.space,h.dist,h.tensor⟩
  obtain ⟨t,e,fr,marked,report⟩ := sweep hu
  refine ⟨t,?_,⟨?_,fr.2⟩,?_,?_⟩
  · rw [cost,show (11*w+17)*k+2 = 1+((11*w+17)*k+1) by omega]
    exact .seq .op e
  · intro j hj
    rw [fr.1 _ hj,show u = s.put 107 (word b 0) from rfl,State.put_ne _ _ (by
      rintro rfl;revert hj;decide)]
  · intro j hj
    exact ⟨(marked j hj).front,(marked j hj).pending⟩
  · intro i
    rw [report,show u.reg 107 = word b 0 from rfl]
    simp [bit]

end WMI.GX.Bits.Front
