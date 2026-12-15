import WMI.PivotOpen
import WMI.PivotBankFlush

/-!
# A live two-dictionary state across packed pivots and flushes

The state distinguishes the two physical label permutations, the two
correction histories and the suspended register banks. A search or caller
can change the whole memory outside these regions, except for the two
header cells containing the dimensions.
-/
namespace WMI.PivotCache.Twin
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank
variable {F : Type} [Field F] {b q r n g h l : ℕ} {s t : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b}

def side (g h : ℕ) (x : Bool) := if x then h else g
def endOf (q r n g : ℕ) := top (raw g n) q r (cols r n) (logUnit n)

structure Space (q r n g h : ℕ) : Prop where
  pos : 0 < r
  rank : r ≤ n
  left : 8 ≤ g
  right : 8 ≤ h
  gap : endOf q r n g ≤ ptr h n

theorem Space.exp (H : Space q r n g h) (x : Bool) : 8 ≤ side g h x := by
  cases x
  · exact H.left
  · exact H.right

theorem Space.disjoint {x y : Bool} (H : Space q r n g h) (hne : y ≠ x) :
    endOf q r n (side g h y) ≤ ptr (side g h x) n ∨
    endOf q r n (side g h x) ≤ ptr (side g h y) n := by
  cases x <;> cases y <;> first | exact Or.inl H.gap | exact Or.inr H.gap | contradiction

theorem Space.low (H : Space q r n g h) (x : Bool) :
    SlotsInit.stop r n ≤ ptr (side g h x) n :=
  SlotsInit.stop_le H.pos H.rank (H.exp x)

theorem Space.header (H : Space q r n g h) : 1 < limit r n := by
  have := H.pos
  unfold limit second first;omega

theorem Space.range (H : Space q r n g h) (x y : Bool) :
    SlotsInit.inv x r n + cols r n ≤ ptr (side g h y) n := by
  refine le_trans ?_ (H.low y)
  unfold SlotsInit.inv
  have := (SlotsInit.bounds x r n).2
  omega

abbrev Grid (F : Type) (r n : ℕ) := GX.Layout (Fin (cols r n)) (Fin (n+r)) F r

structure Book (F : Type) (r n : ℕ) where
  cache : Bool → Cache F r (cols r n)
  layout : Bool → Grid F r n

variable {B : Book F r n}

def Book.put (B : Book F r n) (x : Bool) (c : Cache F r (cols r n)) (z : Grid F r n) :
    Book F r n := ⟨Function.update B.cache x c, Function.update B.layout x z⟩

def Book.exchange (B : Book F r n) (x : Bool) (i : Fin r) (j : Fin (n+r)) :=
  B.put x ((B.cache x).push ((B.cache x).prepare i ((B.layout x).free j)))
    ((B.layout x).swap i j)

def Book.commit (B : Book F r n) (x : Bool) :=
  B.put x (B.cache x).flush (B.layout x)

structure Present (e : F ≃ Fin q) (B : Book F r n) (s : State b)
    (hb : logUnit n ≤ b) (g h : ℕ) : Prop where
  space : Space q r n g h
  rows : s.mem (word b 0) = word b r
  cols : Header s n
  live : ∀ x, Suspended e (B.cache x) s (Nat.succ_pos _ : 0 < logUnit n) hb (side g h x) n
  image : ∀ x, Labels.Image s (SlotsInit.index x r n) (SlotsInit.inv x r n) (B.layout x).labels
  current : ∀ x, (B.cache x).eval = (B.layout x).A
  cap : ∀ x, (B.cache x).history.length ≤ blockSize r

def Lower (s t : State b) (r n : ℕ) :=
  ∀ a : Word b, a.val < limit r n → t.mem a = s.mem a

noncomputable def firstBook {d : ℕ} {a : Problem F r n} (ha : a.admissible d) :
    Book F r n := ⟨Seed.initial ha,SlotsInit.initialLayout ha⟩

theorem cold {d : ℕ} {a : Problem F r n} {ha : a.admissible d}
    (H : SlotsInit.Open e ha s hb g h) (hs : Space q r n g h) :
    Present e (firstBook ha) s hb g h := by
  have hr := H.1.boot.raw
  have hlow := H.2 false
  have hf : limit r n < 2^b := by
    have hu := hlow.bound.hi
    have := (SlotsInit.bounds false r n).1
    have := ha.1
    unfold SlotsInit.inv cols at *
    omega
  have hh := (Seed.space ha.1 hf).2.2.2
  refine ⟨hs,?_,header hr hh,?_,H.2,SlotsInit.initial_eval ha,fun _ => Nat.zero_le _⟩
  · have hz : 0 < Cold.scratch r n := by unfold Cold.scratch Cold.right Cold.left;omega
    rw [hr.frame _ (by rw [word_exact (by omega)];omega)]
    simp only [Contract.initial,State.start,word_exact (by omega : 0 < 2^b),(Cold.header e a).1]
    rfl
  · intro x
    cases x
    · exact H.1.left
    · exact H.1.right

theorem tag_frame {x : Bool} {p : Fin r ⊕ Fin (n+r) ≃ Fin (cols r n)}
    (H : Labels.Image s (SlotsInit.index x r n) (SlotsInit.inv x r n) p)
    (fr : ∀ a : Word b, SlotsInit.index x r n ≤ a.val →
      a.val < SlotsInit.inv x r n + cols r n → t.mem a = s.mem a) :
    Labels.Image t (SlotsInit.index x r n) (SlotsInit.inv x r n) p := by
  have h₀ : SlotsInit.index x r n + cols r n ≤ SlotsInit.inv x r n := H.bound.lo
  have h₁ : SlotsInit.inv x r n + cols r n ≤ 2^b := H.bound.hi
  refine ⟨H.bound,?_,?_⟩
  · intro y
    have hy : Labels.slot y < cols r n := Labels.slot_lt y
    have hv := word_exact (b:=b) (show SlotsInit.index x r n + Labels.slot y < 2^b by omega)
    rw [fr _ (by rw [hv];omega) (by rw [hv];omega)]
    exact H.fwd y
  · intro y
    have hy := (p y).isLt
    have hv := word_exact (b:=b) (show SlotsInit.inv x r n + (p y).val < 2^b by omega)
    rw [fr _ (by rw [hv];omega) (by rw [hv];omega)]
    exact H.inv y

theorem Present.frame (H : Present e B s hb g h)
    (hdr : t.mem (word b 0) = s.mem (word b 0) ∧ t.mem (word b 1) = s.mem (word b 1))
    (tags : ∀ a : Word b, limit r n ≤ a.val → a.val < SlotsInit.stop r n → t.mem a = s.mem a)
    (banks : ∀ x (a : Word b), ptr (side g h x) n ≤ a.val →
      a.val < endOf q r n (side g h x) → t.mem a = s.mem a) :
    Present e B t hb g h := by
  refine ⟨H.space,hdr.1.trans H.rows,hdr.2.trans H.cols,
    fun x => (H.live x).frame (banks x),?_,H.current,H.cap⟩
  intro x
  refine tag_frame (H.image x) ?_
  intro a lo hi
  have hx := SlotsInit.bounds x r n
  unfold SlotsInit.inv at hi
  exact tags a (hx.1.trans lo) (by omega)

theorem Present.mem (H : Present e B s hb g h) (hm : t.mem = s.mem) :
    Present e B t hb g h :=
  H.frame ⟨congrFun hm _,congrFun hm _⟩ (fun a _ _ => congrFun hm a)
    (fun _ a _ _ => congrFun hm a)

theorem other_tags {x y : Bool} (hne : y ≠ x) (a : ℕ)
    (lo : SlotsInit.index y r n ≤ a) (hi : a < SlotsInit.inv y r n + cols r n) :
    a < SlotsInit.index x r n ∨ SlotsInit.inv x r n + cols r n ≤ a := by
  cases x <;> cases y <;> try contradiction
  all_goals simp [SlotsInit.inv,SlotsInit.index] at lo hi ⊢; omega

theorem Present.exchange {x : Bool} {i : Fin r} {j : Fin (n+r)}
    (H : Present e B s hb g h) (A : Labels.Args s (SlotsInit.index x r n)
      (SlotsInit.inv x r n) i j)
    (hk : (B.cache x).history.length < blockSize r) :
    ∃ t, Exec (Bank.pivot e (side g h x)) s
        (pivotTicks q (side g h x) r (B.cache x).history.length (Seed.cols r n)
          (logUnit n) ((B.layout x).free j).val) t ∧
      Present e (B.exchange x i j) t hb g h ∧
      PackedPrep.External s t (SlotsInit.index x r n) (SlotsInit.inv x r n)
        (ptr (side g h x) n) (endOf q r n (side g h x)) r (n+r) ∧
      Lower s t r n ∧ Controls s t := by
  have hr := H.space
  have hx := SlotsInit.bounds x r n
  have hx' : 1 < SlotsInit.index x r n := hr.header.trans_le hx.1
  obtain ⟨t,he,U,Y,E,K,fr,hd,ctrl⟩ := Bank.pivot_exec
    (H.live x) H.cols hk A (H.image x) (hr.range x x) hx' (H.current x)
  have lo : Lower s t r n := by
    intro a ha
    have hl : limit r n ≤ ptr (side g h x) n :=
      (Nat.le_add_right _ _).trans (hr.low x)
    exact fr a (Or.inl (ha.trans_le hx.1)) (Or.inl (ha.trans_le hl))
  refine ⟨t,he,⟨hr,?_,hd,?_,?_,?_,?_⟩,fr,lo,ctrl⟩
  · rw [lo _ (by rw [word_exact (Nat.pow_pos (by decide))]; exact Nat.lt_trans (by decide) hr.header)]
    exact H.rows
  · intro y
    by_cases hy : y=x
    · subst y; simpa only [Book.exchange,Book.put,Function.update_self] using U
    · simp only [Book.exchange,Book.put,Function.update_of_ne hy]
      exact Bank.preserve_other (H.live y) (hr.range x y) (hr.disjoint hy) fr
  · intro y
    by_cases hy : y=x
    · subst y; simpa only [Book.exchange,Book.put,Function.update_self] using Y
    · simp only [Book.exchange,Book.put,Function.update_of_ne hy]
      exact tag_frame (H.image y) (fun a low high => fr a (other_tags hy _ low high)
        (Or.inl (high.trans_le (hr.range y x))))
  · intro y
    by_cases hy : y=x
    · subst y; simpa only [Book.exchange,Book.put,Function.update_self] using E
    · simpa only [Book.exchange,Book.put,Function.update_of_ne hy] using H.current y
  · intro y
    by_cases hy : y=x
    · subst y; simpa only [Book.exchange,Book.put,Function.update_self] using K
    · simpa only [Book.exchange,Book.put,Function.update_of_ne hy] using H.cap y

theorem Present.committed {x : Bool} {lease : ℕ} (H : Present e B s hb g h)
    (gap : x = false → endOf q r n g + (n+2)^lease ≤ ptr h n)
    (U : Suspended e (B.cache x).flush t (Nat.succ_pos _ : 0 < logUnit n) hb (side g h x) n)
    (fr : FlushFrame s t (ptr (side g h x) n)
      (endOf q r n (side g h x) + (n+2)^lease)) :
    Present e (B.commit x) t hb g h := by
  have hr := H.space
  have hl : limit r n ≤ ptr (side g h x) n :=
    (Nat.le_add_right _ _).trans (hr.low x)
  have low : Lower s t r n := fun a ha => fr a (Or.inl (ha.trans_le hl))
  have h0 : 0 < 2^b := Nat.pow_pos (by decide)
  have h1 : 1 < 2^b := by have : b < 2^b := Nat.lt_two_pow_self;unfold logUnit at hb;omega
  refine ⟨hr,?_,?_,?_,?_,?_,?_⟩
  · rw [low _ (by rw [word_exact h0];exact Nat.lt_trans (by decide) hr.header)]
    exact H.rows
  · unfold Header
    rw [low _ (by rw [word_exact h1];exact hr.header)]
    exact H.cols
  · intro y
    by_cases hy : y=x
    · subst y; simpa only [Book.commit,Book.put,Function.update_self] using U
    · simp only [Book.commit,Book.put,Function.update_of_ne hy]
      apply (H.live y).frame
      intro a a₀ a₁
      apply fr
      cases x <;> cases y <;> try contradiction
      · exact Or.inr ((gap rfl).trans a₀)
      · exact Or.inl (a₁.trans_le hr.gap)
  · intro y
    have lbl : (B.commit x).layout y = B.layout y := by
      by_cases hy : y=x
      · subst y;simp [Book.commit,Book.put]
      · simp [Book.commit,Book.put]
    rw [lbl]
    exact tag_frame (H.image y)
      (fun a _ high => fr a (Or.inl (high.trans_le (hr.range y x))))
  · intro y
    by_cases hy : y=x
    · subst y;simpa only [Book.commit,Book.put,Function.update_self,Cache.flush_eval] using H.current x
    · simpa only [Book.commit,Book.put,Function.update_of_ne hy] using H.current y
  · intro y
    by_cases hy : y=x
    · subst y;simp [Book.commit,Book.put]
    · simpa only [Book.commit,Book.put,Function.update_of_ne hy] using H.cap y

/-- The allocation degree is fixed when choosing the machine, before any
input values are known. The upper bank may be placed after the entire
lower scratch lease. -/
def grid (q g : ℕ) := Mirror.degree q (g+3)

theorem size (q g : ℕ) (hr : 0 < r) (hn : r ≤ n) :
    cols r n ≤ (n+2)^grid q g := by
  apply cols_le hr hn
  unfold grid Mirror.degree Start.degree
  omega

theorem Present.flush {inner : Cmd} {x : Bool} {cw lease : ℕ} {η D : ℝ}
    (H : Present e B s hb g h)
    (keep : FlushBoot.Keeps inner)
    (pass : FlushBoot.Pass e (grid q (side g h x)) η inner cw lease D)
    (gap : x = false → endOf q r n g + (n+2)^lease ≤ ptr h n)
    (hw : wordBits cw n ≤ b) :
    ∃ t k, Exec (Bank.flush inner (side g h x)) s (flushBill (side g h x) k) t ∧
      ((k+1:ℕ):ℝ) ≤ D*(Seed.cols r n)*(r:ℝ)^(1+η)/logUnit n ∧
      Present e (B.commit x) t hb g h ∧
      FlushFrame s t (ptr (side g h x) n) (endOf q r n (side g h x) + (n+2)^lease) ∧
      Lower s t r n ∧ Controls s t := by
  have hs := H.space
  have hr := hs.pos
  have hn := hs.rank
  have hm : n ≤ Seed.cols r n := by unfold Seed.cols;omega
  have hi : logUnit n ≤ logUnit (Seed.cols r n) := by
    apply Nat.succ_le_succ
    by_contra! h
    have bad := (Nat.lt_log2_self (n:=Seed.cols r n+2)).trans_le
      ((Nat.pow_le_pow_right (by decide) h).trans
        (Nat.log2_self_le (by omega : n+2 ≠ 0)))
    omega
  have lo : limit r n ≤ ptr (side g h x) n := (Nat.le_add_right _ _).trans (hs.low x)
  obtain ⟨t,k,he,hk,U,fr,_,ctrl⟩ := Bank.flush_exec keep pass (H.live x) H.cols hw hr
    (hn.trans hm) (by omega) (size _ _ hr hn) (H.cap x) hi (top_le _ hr hn (hs.exp x))
    (hs.header.trans_le lo)
  exact ⟨t,k,he,hk,H.committed gap U fr,fr,
    fun a ha => fr a (Or.inl (ha.trans_le lo)),ctrl⟩

end WMI.PivotCache.Twin
