import WMI.SearchStripeLine

/-! # All lanes in a target stripe, including a final partial stripe -/
namespace WMI.Search.Stripe
open WMI.RAM WMI.GX.Bits WMI.Search.Splice
variable {b a p n l k q i j r d w g h : ℕ} {s t u : State b} {side : Bool}
variable {x : Item} {xs : ℕ → Item}

def Tape (s : State b) (a p q h d w n : ℕ) (xs : ℕ → Item) :=
  ∀ j<n, Source s (a+j) (p+j) q h d w (xs j)

theorem Source.keep {e : ℕ} (src : Source s a p q h d w x) (lo : d≤e) (fit : d<2^b)
    (pass : ∀ z : Word b, z.val<d → t.mem z=s.mem z) : Source t a p q h e w x := by
  obtain ⟨tag,⟨j,nat,le,live⟩,ser,tg,lg,sg,small⟩ := src
  have low (i : ℕ) (hi : i<d) := pass (word b i) (by rw [word_exact (by omega)];exact hi)
  exact ⟨(low _ tg).trans tag,⟨j,(low _ lg).trans nat,by omega,(low _ le).trans live⟩,
    (low _ sg).trans ser,by omega,by omega,by omega,small⟩

theorem Tape.skip {e : ℕ} (src : Tape s a p q h d w n xs) (len : k≤n) (lo : d≤e)
    (fit : d<2^b) (pass : ∀ z : Word b, z.val<d → t.mem z=s.mem z) :
    Tape t (a+k) (p+k) q h e w (n-k) (fun j => xs (k+j)) := by
  intro j hj
  rw [Nat.add_assoc,Nat.add_assoc]
  exact (src (k+j) (by omega)).keep lo fit pass

def Filled (t : State b) (side : Bool) (d g w i n : ℕ) (xs : ℕ → Item) :=
  ∀ j<n, Pair t side (d+2*j) (xs j) ∧
    ∀ lane : Fin b, lane.val=i+j → Lane t g (w+1) lane (xs j).code

def Rest (s t : State b) (g w i n : ℕ) :=
  ∀ j<w+1, ∀ lane : Fin b, lane.val < i ∨ i+n≤lane.val →
    bit (t.mem (word b (g+j))) lane=bit (s.mem (word b (g+j))) lane

theorem loop_exec (pins : Pins s side a p q h d g w i n) (src : Tape s a p q h d w n xs)
    (bound : w+1≤b) (big : 1<b)
    (low : d+2*n≤g) (fit : g+(w+1)<2^b) (hi : i+n≤b) :
    ∃ t, Exec loop s (n*(14*(w+1)+22)+1) t ∧
      Pins t side (a+n) (p+n) q h (d+2*n) g w (i+n) 0 ∧
      Outside s t d (2*n) g (w+1) ∧ Filled t side d g w i n xs ∧ Rest s t g w i n := by
  induction n generalizing i a p d s xs with
  | zero =>
    simp only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    exact ⟨s,.stop pins.rem,pins,fun _ _ _ => rfl,by simp [Filled],fun _ _ _ _ => rfl⟩
  | succ n ih =>
    have size : n+1<2^b := (show n+1≤b by omega).trans_lt Nat.lt_two_pow_self
    obtain ⟨v,go,post,data,fr,points⟩ := tick_exec pins (src 0 (by omega)) bound big
      (by omega) fit size (by omega)
    have tail : Tape v (a+1) (p+1) q h (d+2) w n (fun j => xs (1+j)) :=
      src.skip (k:=1) (by omega) (by omega) (by omega)
        (fun z hz => fr z (by omega) (by omega))
    obtain ⟨t,rest,done,frame,full,other⟩ := ih post tail (by omega) (by omega)
    have nz : s.reg 102≠word b 0 := by rw [pins.rem];exact Emit.nz (by omega) size
    rw [show (n+1)*(14*(w+1)+22)+1=1+(14*(w+1)+20)+1+(n*(14*(w+1)+22)+1) by
      rw [Nat.succ_mul n];omega]
    rw [show a+1+n=a+(n+1) by omega,show p+1+n=p+(n+1) by omega,
      show d+2+2*n=d+2*(n+1) by omega,show i+1+n=i+(n+1) by omega] at done
    refine ⟨t,.more nz go rest,done,fun z hz hy => (frame z (by omega) hy).trans
      (fr z (by omega) hy),?_,?_⟩
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.mul_zero,Nat.add_zero]
        have same (z : ℕ) (hz : z<d+2) : t.mem (word b z)=v.mem (word b z) := by
          apply frame <;> rw [word_exact (by omega)] <;> omega
        refine ⟨⟨(same _ (by omega)).trans data.1,(same _ (by omega)).trans data.2⟩,?_⟩
        intro lane eq
        have hv : Lane v g (w+1) lane (xs 0).code := by
          rw [show lane=⟨i,by omega⟩ from Fin.ext eq]
          exact points.hit (Item.bound (src 0 (by omega)).bound)
        exact ⟨hv.1,fun l hl => (other l hl lane (by omega)).trans (hv.2 _ hl)⟩
      | succ j =>
        have e := full j (by omega)
        rw [show d+2*(j+1)=d+2+2*j by omega,show j+1=1+j by omega]
        exact ⟨e.1,fun lane eq => e.2 lane (by omega)⟩
    · intro j hj lane eq
      rw [other j hj lane (by omega),points j hj lane,ite_eq_right]
      intro he
      subst lane
      simp only at eq
      omega

theorem loop_saved (go : Exec loop s k t) (j : Reg)
    (hj : (j.val<93 ∨ 102<j.val) ∧ (j.val<105 ∨ j.val=108 ∨ j.val=109 ∨ 121<j.val)) :
    t.reg j=s.reg j := by
  have ne (i : Reg) (p : 93≤ i.val ∧ i.val≤102 ∨ 105 ≤ i.val ∧ i.val ≤ 107 ∨
      110 ≤ i.val ∧ i.val ≤ 121) : j≠i := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value go
  simp only [loop,tick,fetch,table,Trials.store,step,Index.scatter,Index.store,
    block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

end WMI.Search.Stripe
