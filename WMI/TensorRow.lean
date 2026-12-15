import WMI.PivotPlaneCell

/-! Packed row products for constructing the rank-one tensor columns.
Each packet is one field value per active lane, with q one-hot planes.
The input rows can overlap each other but must be disjoint from output. -/
namespace WMI.TensorPrune.Row

open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} [Semiring F] {b q : ℕ}

def head : List Op := [.mov 0 170, .mov 1 171, .mov 2 172]
def bump (q : ℕ) : List Op :=
  [.lit 175 q, .alu .add 170 170 175, .alu .add 171 171 175,
    .alu .add 172 172 175, .alu .sub 173 173 174]

def body (e : F ≃ Fin q) : Cmd :=
  .seq (block head) (.seq (block (Packed.code (Image.codec e) (·*·))) (block (bump q)))

def program (e : F ≃ Fin q) : Cmd := .loop 173 (body e)

def bill (e : F ≃ Fin q) (n : ℕ) : ℕ := 1+(10+Tape.cost (Image.codec e))*n

structure Args (s : State b) (x y out n : ℕ) : Prop where
  left : s.reg 170 = word b x
  right : s.reg 171 = word b y
  target : s.reg 172 = word b out
  remaining : s.reg 173 = word b n
  one : s.reg 174 = word b 1

structure Room (b q x y out n : ℕ) : Prop where
  xfits : x+n*q ≤ 2^b
  yfits : y+n*q ≤ 2^b
  ofits : out+n*q ≤ 2^b
  nfit : n < 2^b
  qfit : q < 2^b
  xapart : x+n*q ≤ out ∨ out+n*q ≤ x
  yapart : y+n*q ≤ out ∨ out+n*q ≤ y

def Frame (s t : State b) (out size : ℕ) :=
  ∀ p : Word b, p.val < out ∨ out+size ≤ p.val → t.mem p = s.mem p

omit [Semiring F] in
private theorem slot_at (e : F ≃ Fin q) (x : ℕ) (z : F) :
    slot (Image.codec e) (word b x) z = word b (x+(e z).val) := wAdd _ _

omit [Semiring F] in
private theorem slot_apart (e : F ≃ Fin q) {x y : ℕ} (hx : x+q ≤ 2^b)
    (hy : y+q ≤ 2^b) (hap : x+q ≤ y ∨ y+q ≤ x) (u v : F) :
    slot (Image.codec e) (word b x) u ≠ slot (Image.codec e) (word b y) v := by
  intro eq
  rw [slot_at, slot_at] at eq
  have h := congrArg Fin.val eq
  have h₀ := (e u).isLt
  have h₁ := (e v).isLt
  rw [word_exact (by omega), word_exact (by omega)] at h
  omega

omit [Semiring F] in
theorem preserve (e : F ≃ Fin q) {s t : State b} {out size p : ℕ}
    (hp : p+q ≤ 2^b) (apart : p+q ≤ out ∨ out+size ≤ p) (h : Frame s t out size)
    (lane : Fin b) (x : F) :
    Enc (Image.codec e) t (word b p) lane x ↔ Enc (Image.codec e) s (word b p) lane x := by
  unfold Enc
  refine forall_congr' (fun z => ?_)
  unfold hit
  rw [h]
  rw [slot_at, word_exact (by have := (e z).isLt; omega)]
  have := (e z).isLt
  omega

theorem avoids (e : F ≃ Fin q) (z : Reg) (hz : 176 ≤ z.val) :
    Rows.saves z (program e) = true := by
  have hn (a : Reg) (ha : a.val < 176) : z ≠ a :=
    fun h => by rw [h] at hz; omega
  simp [program, body, head, bump, block, Rows.saves, Rows.silent,
    PivotCache.PlaneCell.packed_saves _ _ z (by omega),
    hn 0 (by decide), hn 1 (by decide), hn 2 (by decide),
    hn 170 (by decide), hn 171 (by decide), hn 172 (by decide),
    hn 173 (by decide), hn 175 (by decide)]

theorem exec (e : F ≃ Fin q) {x y out n : ℕ} {s : State b}
    (h : Args s x y out n) (hr : Room b q x y out n) :
    ∃ t, Exec (program e) s (bill e n) t ∧ Frame s t out (n*q) ∧
      Args t (x+n*q) (y+n*q) (out+n*q) 0 ∧
      ∀ j < n, ∀ (lane : Fin b) (a c : F),
        Enc (Image.codec e) s (word b (x+j*q)) lane a →
        Enc (Image.codec e) s (word b (y+j*q)) lane c →
        Enc (Image.codec e) t (word b (out+j*q)) lane (a*c) := by
  induction n generalizing x y out s with
  | zero =>
    exact ⟨s, by simpa [program,bill] using (.stop h.remaining : Exec (.loop 173 _) s 1 s),
      fun _ _ => rfl, by simpa using h, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ n ih =>
    let c := Image.codec e
    have hx := hr.xfits
    have hy := hr.yfits
    have ht := hr.ofits
    have xa := hr.xapart
    have ya := hr.yapart
    simp only [Nat.succ_mul] at hx hy ht xa ya
    let v := execute head s
    have hABI : ABI c v (word b x) (word b y) (word b out) :=
      ⟨h.left,h.right,h.target,by
        intro a c eq
        rw [slot_at,slot_at] at eq
        have he := congrArg Fin.val eq
        have h₀ := (e a).isLt
        have h₁ := (e c).isLt
        rw [word_exact (by omega), word_exact (by omega)] at he
        exact e.injective (Fin.ext (by omega)),
        slot_apart e (by omega) (by omega) (by omega),
        slot_apart e (by omega) (by omega) (by omega)⟩
    obtain ⟨he, _, hf, hval⟩ := Packed.run (·*·) hABI
    let a := execute (Packed.code c (·*·)) v
    have help (z : Reg) (hz : 6 ≤ z.val) : a.reg z = v.reg z :=
      Rows.saved he z (PivotCache.PlaneCell.packed_saves _ _ z hz)
    have hprev : Frame s a out q := by
      intro p hp
      change a.mem p = v.mem p
      apply hf p
      intro z ep
      rw [ep,slot_at,word_exact (by have := (e z).isLt; omega)] at hp
      have := (e z).isLt
      omega
    let u := execute (bump q) a
    have hU : Args u (x+q) (y+q) (out+q) n := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change Bin.eval .add (a.reg 170) (word b q) = _
        rw [help _ (by decide), show v.reg 170 = s.reg 170 from rfl, h.left, wAdd]
      · change Bin.eval .add (a.reg 171) (word b q) = _
        rw [help _ (by decide), show v.reg 171 = s.reg 171 from rfl, h.right, wAdd]
      · change Bin.eval .add (a.reg 172) (word b q) = _
        rw [help _ (by decide), show v.reg 172 = s.reg 172 from rfl, h.target, wAdd]
      · change Bin.eval .sub (a.reg 173) (a.reg 174) = _
        rw [help _ (by decide), help _ (by decide), show v.reg 173 = s.reg 173 from rfl,
          show v.reg 174 = s.reg 174 from rfl, h.remaining,h.one,wSub hr.nfit (by omega)]
        rfl
      · exact (help _ (by decide)).trans h.one
    have hroom : Room b q (x+q) (y+q) (out+q) n :=
      ⟨by omega,by omega,by omega,by have := hr.nfit; omega,hr.qfit,by omega,by omega⟩
    obtain ⟨t,hstep,hframe,hfinal,hanswer⟩ := ih hU hroom
    have hprog : Exec (program e) s (bill e (n+1)) t := by
      rw [show bill e (n+1) =
        1+(head.length+(Tape.cost c+(bump q).length))+1+bill e n by
          simp [bill,head,bump,c,Nat.mul_succ]; omega]
      exact .more (h.remaining ▸ wNonzero hr.nfit (by omega))
        (.seq (block_exec _ _) (.seq he (block_exec _ _))) hstep
    refine ⟨t,hprog,?_,?_,?_⟩
    · intro p hp
      simp only [Nat.succ_mul] at hp
      exact (hframe p (by omega)).trans (hprev p (by omega))
    · simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm q] using hfinal
    · intro j hj lane A B hA hB
      by_cases eq : j=0
      · subst j
        simp only [Nat.zero_mul,Nat.add_zero] at hA hB ⊢
        apply (preserve e (by omega) (Or.inl (by omega)) hframe _ _).mpr
        exact hval lane A B hA hB
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero eq
        have hlt : j<n := by omega
        have hmul := Nat.mul_le_mul_right q (show j+1≤n by omega)
        rw [Nat.succ_mul] at hmul
        have hxa : (x+q)+j*q+q ≤ out ∨ out+q ≤ (x+q)+j*q := by
          have := Nat.mul_le_mul_right q (show j+1≤n by omega)
          rw [Nat.succ_mul] at this
          omega
        have hya : (y+q)+j*q+q ≤ out ∨ out+q ≤ (y+q)+j*q := by
          have := Nat.mul_le_mul_right q (show j+1≤n by omega)
          rw [Nat.succ_mul] at this
          omega
        have hA' : Enc c u (word b ((x+q)+j*q)) lane A :=
          (preserve e (by omega) hxa hprev _ _).mpr
            (by simpa [c,Nat.succ_mul,Nat.add_assoc,Nat.add_comm q] using hA)
        have hB' : Enc c u (word b ((y+q)+j*q)) lane B :=
          (preserve e (by omega) hya hprev _ _).mpr
            (by simpa [c,Nat.succ_mul,Nat.add_assoc,Nat.add_comm q] using hB)
        simpa [c,Nat.succ_mul,Nat.add_assoc,Nat.add_comm q] using hanswer j hlt lane A B hA' hB'

end WMI.TensorPrune.Row
