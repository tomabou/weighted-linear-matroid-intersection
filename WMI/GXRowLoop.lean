import WMI.GXRowABI

/-!
# Executing all target packets of a static distance relaxation

The controller loads each support word, invokes the same in-place
masked arithmetic code, advances the configured serial pointers,
and stops exactly at the supplied packet count. No caller-provided
intermediate states or masks for the borrow gates are required.
-/
namespace WMI.GX.Net.Lane.Stream
open WMI.GX.Bits WMI.RAM

variable {b r w : ℕ} {s u t : State b} {i j : ℕ}

def clocksRow (r k : ℕ) := (bill (planes r)+9)*k+1

def Pass (L : Plan b w) (i : ℕ) (s t : State b) :=
  ∀ a : Word b, Outside (L.atP i) w a.val → t.mem a = s.mem a

def Swept (L : Plan b w) (i : ℕ) (s t : State b) :=
  ∀ a : Word b, (∀ j, i ≤ j → j < L.count → Outside (L.atP j) w a.val) → t.mem a = s.mem a

def Worked (L : Plan b (planes r)) (j : ℕ) (s t : State b) :=
  ∀ (lane : Fin b) (z : Fin r → ℤ) (k : Fin r) (x : ℤ) (time old : ℕ),
    Bits.Lane s (L.atP j 100) (planes r) lane (serial z (z k)) →
    Bits.Lane s (L.atP j 101) (planes r) lane time →
    Bits.Lane s (L.atP j 102) (planes r) lane (serial z x) →
    Bits.Lane s (L.atP j 103) (planes r) lane old →
    (bit (s.mem (word b (L.mask+j))) lane → x ≤ z k) → time ≤ 5*r+1 → old ≤ 5*r+1 →
    Bits.Lane t (L.atP j 103) (planes r) lane
      (if bit (s.mem (word b (L.mask+j))) lane then min (time+(z k-x).toNat) old else old)

section Packet
variable {L : Plan b (planes r)}

theorem hit (h : Ready L s i) (hi : i < L.count) :
    ∃ t, Exec iteration s (1+(bill (planes r)+6)) t ∧ Ready L t (i+1) ∧
      Preserved s t ∧ Pass L i s t ∧ Worked L i s t := by
  obtain ⟨u,run,img,stable,hf⟩ := execute_price (h.start hi)
  refine ⟨execute advance u,.seq .op (.seq run (block_exec _ _)),
    (h.keep stable).bump hi,survives stable,stable.mem,?_⟩
  intro lane z k x time old la lt lf lo hs ht ho
  have hm : (fetch.exec s).reg 107 = s.mem (word b (L.mask+i)) := by
    rw [←h.mask,word_round];rfl
  have ans := hf lane z k x time old la lt lf lo (by rw [hm];exact hs) ht ho
  rw [hm] at ans
  exact ans

theorem before (early : Pass L i s u) (hi : i < j) (hj : j < L.count) {p : Reg}
    (hp : 100 ≤ p.val) (hq : p.val ≤ 103) {lane : Fin b} {x : ℕ}
    (l : Bits.Lane s (L.atP j p) (planes r) lane x) :
    Bits.Lane u (L.atP j p) (planes r) lane x := by
  refine ⟨l.1,?_⟩
  intro k hk
  rw [early _ ?_]
  · exact l.2 _ hk
  · have := L.space j hj.le p ⟨hp,by omega⟩
    rw [word_exact (by omega)]
    exact L.across i (by omega) j hj hi.ne p hp hq _ hk

theorem postpone (early : Pass L i s u) (hi : i < j) (hj : j < L.count)
    (wk : Worked L j u t) : Worked L j s t := by
  intro lane z k x time old la lt lf lo hs ht ho
  have hmask : u.mem (word b (L.mask+j)) = s.mem (word b (L.mask+j)) := by
    apply early
    have := L.maskCap
    rw [word_exact (by omega)]
    exact L.masks i (by omega) j hj
  have ans := wk lane z k x _ _ (before early hi hj (by decide) (by decide) la)
    (before early hi hj (by decide) (by decide) lt)
    (before early hi hj (by decide) (by decide) lf)
    (before early hi hj (by decide) (by decide) lo) (by rwa [hmask]) ht ho
  rwa [hmask] at ans

theorem keep (rest : Swept L (i+1) u t) (hi : i < L.count) (wk : Worked L i s u) :
    Worked L i s t := by
  intro lane z k x time old la lt lf lo hs ht ho
  have ans := wk lane z k x _ _ la lt lf lo hs ht ho
  refine ⟨ans.1,?_⟩
  intro m hm
  rw [rest _ ?_]
  · exact ans.2 _ hm
  · intro j hlo hj
    have := L.space i hi.le 103 (by decide)
    rw [word_exact (by omega)]
    exact L.across j hj i hi (by omega) _ (by decide) (by decide) _ hm

theorem dispatch (h : Ready L s i) :
    ∃ t, Exec rowsCode s (clocksRow r (L.count-i)) t ∧ Ready L t L.count ∧
      Preserved s t ∧ Swept L i s t ∧ ∀ j, i ≤ j → j < L.count → Worked L j s t := by
  generalize he : L.count-i = n
  induction n generalizing s i with
  | zero =>
    have hz : s.reg 109 = word b 0 := by rw [←he,←h.todo,word_round]
    have hi : i = L.count := by have := h.idx;omega
    exact ⟨s,.stop hz,hi ▸ h,fun _ _ => rfl,fun _ _ => rfl,by intro j hj;omega⟩
  | succ n ih =>
    have hi : i < L.count := by omega
    have hp : s.reg 109 ≠ word b 0 := by
      intro hz
      have hu := h.todo
      rw [hz,word_val,Nat.zero_mod] at hu
      omega
    obtain ⟨u,e,hu,reg,mem,work⟩ := hit h hi
    obtain ⟨t,run,done,reg',mem',tail⟩ := ih hu (by omega)
    refine ⟨t,?_,done,fun p he => (reg' p he).trans (reg p he),?_,?_⟩
    · have hc : clocksRow r (n+1) =
          1+(1+(bill (planes r)+6))+1+clocksRow r n := by
        unfold clocksRow;rw [Nat.mul_succ];omega
      rw [hc]
      exact .more hp e run
    · intro a ha
      rw [mem' _ (fun j hj hj' => ha _ (by omega) hj'),mem _ (ha i le_rfl hi)]
    · intro j hj hj'
      rcases eq_or_lt_of_le hj with rfl|lt
      · exact keep mem' hi work
      · exact postpone mem lt hj' (tail j lt hj')

end Packet

theorem row_bound (r k : ℕ) :
    clocksRow r k ≤ (128*(r+2).log2 + 673)*k+1 :=
  Nat.add_le_add_right (Nat.mul_le_mul_right k (by have := bill_le r;omega)) 1

end WMI.GX.Net.Lane.Stream
