import WMI.GXInvoke
import WMI.GXSerial

/-!
# Four fixed flat-RAM passes for a packed static relaxation

Ports: 100 basic serials; 101 current threshold; 102 free serials;
103 old and updated distances; 104 and 105 scratch. All are bit
planes. Mask register 107 screens unsupported or unavailable arcs.
One execution processes every lane at the same instruction cost.
-/
namespace WMI.GX.Net.Lane
open WMI.GX.Bits WMI.RAM

def revise : Cmd :=
  .seq (call .plus 101 100 104) (.seq (call .minus 104 102 104)
    (.seq (call .minus 104 103 105) (call .select 104 103 103)))

def bill (w : ℕ) :=
  (5+clocks .plus w) + ((5+clocks .minus w) + ((5+clocks .minus w) + (5+clocks .select w)))

theorem bill_le (r : ℕ) : bill (planes r) ≤ 128*(r+2).log2 + 664 := by
  have := cost .plus (planes r)
  have := cost .minus (planes r)
  have := cost .select (planes r)
  have := planes_le r
  unfold bill
  omega

variable {b r : ℕ} {s t : State b} {P : Reg → ℕ}

def Outside (P : Reg → ℕ) (w addr : ℕ) :=
  ∀ u : Reg, 103 ≤ u.val → u.val ≤ 105 → addr < P u ∨ P u + w ≤ addr

structure Stable (s t : State b) (P : Reg → ℕ) (w : ℕ) : Prop where
  regs : ∀ i : Reg, i.val < 110 ∨ 121 < i.val → t.reg i = s.reg i
  mem : ∀ a : Word b, Outside P w a.val → t.mem a = s.mem a

/-- Lane arithmetic with modular subtraction, before interpreting
either input as a compressed price. -/
theorem execute_gap {w : ℕ} (h : ABI s P w) :
    ∃ t, Exec revise s (bill w) t ∧ ABI t P w ∧ Stable s t P w ∧
    ∀ (i : Fin b) a time f old,
      Lane s (P 100) w i a → Lane s (P 101) w i time →
      Lane s (P 102) w i f → Lane s (P 103) w i old → time+a < 2^w →
      ∃ z d, z < 2^w ∧ Spec .minus w (time+a) f false z d ∧
        Lane t (P 103) w i (if bit (s.reg 107) i then min z old else old) := by
  obtain ⟨s₁,e₁,h₁,b₁,f₁⟩ := invoke (p:=101) (q:=100) (u:=104) h .plus
    (by decide) (by decide) (by decide)
  obtain ⟨s₂,e₂,h₂,b₂,f₂⟩ := invoke (p:=104) (q:=102) (u:=104) h₁ .minus
    (by decide) (by decide) (by decide)
  obtain ⟨s₃,e₃,h₃,b₃,f₃⟩ := invoke (p:=104) (q:=103) (u:=105) h₂ .minus
    (by decide) (by decide) (by decide)
  obtain ⟨t,e₄,h₄,b₄,f₄⟩ := invoke (p:=104) (q:=103) (u:=103) h₃ .select
    (by decide) (by decide) (by decide)
  refine ⟨t,.seq e₁ (.seq e₂ (.seq e₃ e₄)),h₄,⟨?_,?_⟩,?_⟩
  · intro j hj
    rw [b₄.reg j hj,b₃.reg j hj,b₂.reg j hj,b₁.reg j hj]
  · intro a ha
    rw [b₄.mem _ (ha 103 (by decide) (by decide)),b₃.mem _ (ha 105 (by decide) (by decide)),
      b₂.mem _ (ha 104 (by decide) (by decide)),b₁.mem _ (ha 104 (by decide) (by decide))]
  · intro i a time f old la lt lf lo fit
    obtain ⟨y,ly,hy⟩ := f₁ i time a lt la
    have ey : y = time+a := (sum hy fit).2
    subst y
    have lf₁ := preserve h (by decide : Port 104) (by decide : Port 102) (by decide) b₁ lf
    have lo₁ := preserve h (by decide : Port 104) (by decide : Port 103) (by decide) b₁ lo
    obtain ⟨z,lz,hz⟩ := f₂ i _ _ ly lf₁
    have lo₂ := preserve h₁ (by decide : Port 104) (by decide : Port 103) (by decide) b₂ lo₁
    obtain ⟨waste,lw,hw⟩ := f₃ i _ _ lz lo₂
    have lt' := (borrow hw lw.1).1
    have lz₃ := preserve h₂ (by decide : Port 105) (by decide : Port 104) (by decide) b₃ lz
    have lo₃ := preserve h₂ (by decide : Port 105) (by decide : Port 103) (by decide) b₃ lo₂
    obtain ⟨result,lr,hres⟩ := f₄ i _ _ lz₃ lo₃
    refine ⟨z,_,lz.1,hz,?_⟩
    simp only [Spec,input,ite_true,lt',b₃.reg 107 (by decide),
      b₂.reg 107 (by decide),b₁.reg 107 (by decide)] at hres
    rw [hres.1] at lr
    cases hm : bit (s.reg 107) i
    · simpa [hm] using lr
    · by_cases hv : z < old
      · simpa [hm,hv,min_eq_left hv.le] using lr
      · simpa [hm,hv,min_eq_right (le_of_not_gt hv)] using lr

/-- In an unsupported lane the prices need not satisfy any order.
It is legal to place arbitrary basic and free price codes in it. -/
theorem execute_price (h : ABI s P (planes r)) :
    ∃ t, Exec revise s (bill (planes r)) t ∧ ABI t P (planes r) ∧ Stable s t P (planes r) ∧
    ∀ (j : Fin b) (z : Fin r → ℤ) (i : Fin r) (x : ℤ) (time old : ℕ),
      Lane s (P 100) (planes r) j (serial z (z i)) →
      Lane s (P 101) (planes r) j time →
      Lane s (P 102) (planes r) j (serial z x) →
      Lane s (P 103) (planes r) j old →
      (bit (s.reg 107) j → x ≤ z i) → time ≤ 5*r+1 → old ≤ 5*r+1 →
      Lane t (P 103) (planes r) j
        (if bit (s.reg 107) j then min (time+(z i - x).toNat) old else old) := by
  obtain ⟨t,exec,img,st,hf⟩ := execute_gap h
  refine ⟨t,exec,img,st,?_⟩
  intro j z i x time old la lt lf lo hs ht ho
  obtain ⟨v,d,hv,sub,lv⟩ := hf j _ _ _ _ la lt lf lo (serial_fit z (z i) ht)
  split
  next hm =>
    have he := shifted z i x (hs hm) ht ho hv sub
    rw [delta_eq z i (hs hm)] at he
    rw [ite_eq_left hm,he] at lv
    have heq : min (time + min (5*r+1) (z i-x).toNat) old =
        min (time + (z i-x).toNat) old := by omega
    rwa [heq] at lv
  next hm => rwa [ite_eq_right hm] at lv

end WMI.GX.Net.Lane
