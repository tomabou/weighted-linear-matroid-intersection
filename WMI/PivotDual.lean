import WMI.PivotMaterialize

/-!
# One flat program from the original input to two suspended dictionaries

The two persistent images inhabit disjoint polynomially addressed arenas.
The caller may reserve a polynomial lease after the first image, e.g. for
a packed multiplication. No cells in that lease are initialized. The
construction is linear in the input length, with constants depending on
the field, weight degree and the chosen arena exponents.
-/
namespace WMI.PivotCache.Bank
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.PivotCache.Seed
variable {F : Type} [Field F] {b q r n d g h : ℕ} {a : Problem F r n}
  {s t : State b} {e : F ≃ Fin q}

def next (q g lease : ℕ) := g + Mirror.degree q (g+3) + lease + 1

theorem apart (hr : 0 < r) (hn : r ≤ n) (hg : 8 ≤ g) (q lease : ℕ) :
    top (raw g n) q r (cols r n) (logUnit n) + (n+2)^lease ≤ ptr (next q g lease) n := by
  let K := g + Mirror.degree q (g+3) + lease
  have hx := (top_le q hr hn hg).trans
    (Nat.pow_le_pow_right (by omega) (show Mirror.degree q (g+3) ≤ K by unfold K;omega))
  have hy := Nat.pow_le_pow_right (by omega : 0 < n+2) (show lease ≤ K by unfold K;omega)
  have hz := Nat.mul_le_mul_left ((n+2)^K) (show 2 ≤ n+2 by omega)
  change _ ≤ (n+2)^(K+1)
  rw [pow_succ]
  omega

def dual (enc : F ≃ Fin q) (d g h : ℕ) :=
  Cmd.seq (Seed.cold enc d) (.seq (materialize enc false g) (materialize enc true h))

def dualBill (q d g h : ℕ) := 17*d+366+bill q g+bill q h

structure Dual (enc : F ≃ Fin q) (ha : a.admissible d) (s : State b)
    (hb : logUnit n ≤ b) (g h : ℕ) : Prop where
  boot : Boot.Image s enc a d (Boot.first ha)
  left : Suspended enc (Seed.initial ha false) s (Nat.succ_pos _ : 0 < logUnit n) hb g n
  right : Suspended enc (Seed.initial ha true) s (Nat.succ_pos _ : 0 < logUnit n) hb h n
  scalar : ∀ side (i : Fin r) (j : Fin (cols r n)),
    s.mem (word b (src side r n + i.val*cols r n + j.val)) =
      Word.enc enc b ((Seed.initial ha side).base i j)

theorem build {cw₀ cw₁ : ℕ} (enc : F ≃ Fin q) (ha : a.admissible d)
    (left : Prepared enc g cw₀) (right : Prepared enc h cw₁)
    (hg : 8 ≤ g) (hh : 8 ≤ h)
    (gap : top (raw g n) q r (cols r n) (logUnit n) ≤ ptr h n)
    (hb : logUnit n ≤ b) (h₀ : wordBits cw₀ n ≤ b) (h₁ : wordBits cw₁ n ≤ b)
    (hs : Cold.scratch r n + (n+2)^(d+6) < 2^b)
    (hv : ∀ v ∈ inputWords enc a, v < 2^b) (hq : q ≤ 2^b) :
    ∃ (t : State b) (k : ℕ), Exec (dual enc d g h) (Contract.initial (inputWords enc a)) k t ∧
      k+1 ≤ dualBill q d g h*(r*n) ∧ Dual enc ha t hb g h := by
  have hr := ha.1
  have hn := ha.2.1
  have hf := (limit_le hr hn d).trans_lt hs
  have off₀ := below hr hn hg
  have off₁ := below hr hn hh
  obtain ⟨v,he,raw⟩ := Boot.execution enc hr hn ha.2.2.1 hs hv
  obtain ⟨w,k,ht,hk,_,P⟩ := Seed.execution ha raw hf hq
  obtain ⟨x,hx,fx,A⟩ := left ha false w hb h₀ hf P.valid (P.complete false)
  obtain ⟨raw',M⟩ := Pair_frame P (fun a ha => fx a (Or.inl (ha.trans_le off₀))) hf
  obtain ⟨y,hy,fy,B⟩ := right ha true x hb h₁ hf raw' (M true)
  have A' := A.frame (t:=y) (fun a _ ha => fy a (Or.inl (ha.trans_le gap)))
  obtain ⟨raw'',M'⟩ := Pair_frame P (fun a ha =>
    (fy a (Or.inl (ha.trans_le off₁))).trans (fx a (Or.inl (ha.trans_le off₀)))) hf
  refine ⟨y,_,.seq (.seq he ht) (.seq hx hy),?_,
    Boot.image ha raw'' ((Nat.le_add_right _ _).trans_lt hs) hq,A',B,M'⟩
  have hc := Boot.clocks_bound hr hn d
  have hu : n ≤ r*n := by simpa using Nat.mul_le_mul_right n hr
  have hu' := Nat.mul_le_mul_left (17*d+250) hu
  have hL := cost_le q g hr hn
  have hR := cost_le q h hr hn
  rw [dualBill,Nat.add_mul,Nat.add_mul (17*d+366),
    show 17*d+366 = (17*d+250)+116 by omega, Nat.add_mul (17*d+250)]
  have : 0 < Boot.clocks r n d := by unfold Boot.clocks; omega
  omega

/-- The same finite program works for every admissible input and every
sufficiently large common machine width. No auxiliary tape or warm
register is required, and halting is charged. -/
theorem from_input (enc : F ≃ Fin q) (d g lease : ℕ) (hg : 8 ≤ g) :
    let h := next q g lease
    let p := compile (dual enc d g h)
    ∃ cw : ℕ, 0 < cw ∧ ∀ {r n b : ℕ} {a : Problem F r n} (ha : a.admissible d),
      wordBits cw n ≤ b →
      legalCode b p ∧ (inputWords enc a).length < 2^b ∧
      (∀ v ∈ inputWords enc a, v < 2^b) ∧
      top (raw g n) q r (cols r n) (logUnit n) + (n+2)^lease ≤ ptr h n ∧
      ∃ (hb : logUnit n ≤ b) (t : State b) (k : ℕ),
        Exec (dual enc d g h) (Contract.initial (inputWords enc a)) k t ∧
        RAM.run p (k+1) (word b 0) (Contract.initial (inputWords enc a)) = some t ∧
        k+1 ≤ dualBill q d g h*(r*n) ∧ Dual enc ha t hb g h := by
  intro h p
  have hh : 8 ≤ h := by unfold h next;omega
  obtain ⟨cw₀,h₀⟩ := prepared enc hg
  obtain ⟨cw₁,h₁⟩ := prepared enc hh
  let f := Cold.factor p q d (d+6)
  let cw := 1+f+cw₀+cw₁
  refine ⟨cw,by unfold cw;omega,?_⟩
  intro r n b a ha hw
  have up {k : ℕ} (h : k ≤ cw) : wordBits k n ≤ b := (Nat.mul_le_mul_right _ h).trans hw
  have hv := up (k:=f) (by unfold cw;omega)
  have hb : logUnit n ≤ b := by
    simpa [wordBits, logUnit] using up (k:=1) (by unfold cw;omega)
  obtain ⟨legal,len,hs,values,hq⟩ := Cold.uniform enc a p d (d+6) ha.2.1 ha.2.2.1
  have legal' := DriveWidth.legal_up hv legal
  have cap := Nat.pow_le_pow_right (by decide : 0 < 2) hv
  have hs' := hs.trans_le cap
  have values' := fun v h => (values v h).trans_le cap
  have hsep := apart ha.1 ha.2.1 hg q lease
  obtain ⟨t,k,he,hk,H⟩ := build enc ha h₀ h₁ hg hh
    ((Nat.le_add_right _ _).trans hsep) hb (up (by unfold cw;omega))
    (up (by unfold cw;omega)) hs' values' (hq.le.trans cap)
  have span : (dual enc d g h).span < 2^b := by
    have hm := legal'.1
    unfold p at hm
    rw [compile_length] at hm
    exact Nat.lt_of_succ_lt hm
  exact ⟨legal',by rw [len]; exact (Nat.le_add_right _ _).trans_lt hs',values',hsep,
    hb,t,k,he,he.run_compile span,hk,H⟩

end WMI.PivotCache.Bank
