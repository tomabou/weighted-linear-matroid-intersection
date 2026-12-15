import WMI.PivotTwin
import WMI.PivotMaybeFlush

/-!
# Pivots with an on-line capacity test on either live GX dictionary

The two programs below are chosen for a field, an exponent loss and an
arena degree, not for a rank or a history. The selected bank owns its
private scratch lease. The space between the slot arrays and the first
bank is for the search, and survives every such operation.
-/
namespace WMI.PivotCache.Twin
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank
variable {F : Type} [Field F] {b q r n g h : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ}
  {B T : Book F r n} {x : Bool}

structure Engines (e : F ≃ Fin q) (η : ℝ) (g h : ℕ) where
  cmd : Bool → Cmd
  cw : Bool → ℕ
  lease : Bool → ℕ
  D : Bool → ℝ
  pos : ∀ x, 0 < D x
  keep : ∀ x, FlushBoot.Keeps (cmd x)
  pass : ∀ x, FlushBoot.Pass e (grid q (side g h x)) η (cmd x) (cw x) (lease x) (D x)
  next : h = Bank.next q g (lease false)
  min : 8 ≤ g

theorem engines (e : F ≃ Fin q) (g : ℕ) (hg : 8 ≤ g) (hη : 0 < η) :
    ∃ h, Nonempty (Engines e η g h) := by
  obtain ⟨l,c,j,d,_,hd,kl,pl⟩ := FlushBoot.charged e (grid q g) hη
  let h := Bank.next q g j
  obtain ⟨z,m,u,a,_,ha,kz,pz⟩ := FlushBoot.charged e (grid q h) hη
  refine ⟨h,⟨⟨(fun x => if x then z else l), (fun x => if x then m else c),
    (fun x => if x then u else j), (fun x => if x then a else d),
    ?_,?_,?_,rfl,hg⟩⟩⟩
  · intro x;cases x
    · exact hd
    · exact ha
  · intro x;cases x
    · exact kl
    · exact kz
  · intro x;cases x
    · exact pl
    · exact pz

variable {P : Engines e η g h}

def Engines.Fits (P : Engines e η g h) (n b : ℕ) : Prop :=
  ∀ x, wordBits (P.cw x) n ≤ b

theorem Engines.gap (P : Engines e η g h) (hr : 0 < r) (hn : r ≤ n) :
    endOf q r n g + (n+2)^(P.lease false) ≤ ptr h n := by
  have eq := congrArg (fun k => ptr k n) P.next
  change ptr h n = _ at eq
  rw [eq]
  exact Bank.apart hr hn P.min q _

theorem Engines.space (P : Engines e η g h) (hr : 0 < r) (hn : r ≤ n) :
    Space q r n g h := by
  have hh := P.next
  have hg := P.min
  refine ⟨hr,hn,hg,?_,(Nat.le_add_right _ _).trans (P.gap hr hn)⟩
  unfold Bank.next at hh;omega

theorem Engines.low (P : Engines e η g h) (x : Bool) (n : ℕ) :
    ptr g n ≤ ptr (side g h x) n := by
  have hh := P.next
  unfold Bank.next at hh
  apply Nat.pow_le_pow_right (by omega)
  cases x <;> simp [side]
  omega

def Engines.stop (P : Engines e η g h) (r n : ℕ) :=
  endOf q r n h + (n+2)^(P.lease true)

theorem Engines.high (P : Engines e η g h) (x : Bool) (hr : 0 < r) (hn : r ≤ n) :
    endOf q r n (side g h x) + (n+2)^(P.lease x) ≤ P.stop r n := by
  cases x
  · refine (P.gap hr hn).trans ?_
    exact ((Nat.le_add_right _ 13).trans (Bank.raw_le _ _ _ _ _)).trans (Nat.le_add_right _ _)
  · exact le_rfl

def Saved (P : Engines e η g h) (s t : State b) (r n : ℕ) :=
  ∀ a : Word b, a.val < limit r n ∨ (SlotsInit.stop r n ≤ a.val ∧ a.val < ptr g n) ∨ P.stop r n ≤ a.val →
    t.mem a = s.mem a

theorem Saved.trans (a : Saved P s t r n) (c : Saved P t v r n) : Saved P s v r n :=
  fun z hz => (c z hz).trans (a z hz)

def Book.slack (B : Book F r n) : Prop :=
  ∀ y, (B.cache y).history.length < blockSize r

def Book.limit (B : Book F r n) (x : Bool) :=
  if (B.cache x).history.length = blockSize r then B.commit x else B

def Book.advance (B : Book F r n) (x : Bool) (i : Fin r) (j : Fin (n+r)) :=
  (B.exchange x i j).limit x

theorem Book.limit_labels (B : Book F r n) (x y : Bool) :
    (B.limit x).layout y = B.layout y := by
  unfold Book.limit
  split
  · by_cases eq : y=x
    · subst y;simp [Book.commit, Book.put]
    · simp [Book.commit, Book.put]
  · rfl

theorem Book.untouched (B : Book F r n) {x y : Bool} (h : y ≠ x)
    (i : Fin r) (j : Fin (n+r)) :
    ((B.advance x i j).cache y) = B.cache y := by
  unfold Book.advance Book.limit
  split <;> simp [Book.commit, Book.exchange, Book.put, h]

theorem Book.limit_count (B : Book F r n) (x : Bool) :
    (B.limit x).cache x = afterLimit (B.cache x) := by
  unfold Book.limit afterLimit
  split <;> simp [Book.commit,Book.put]

/-- Actual branch receipts. Only a full block pays a kernel invocation. -/
inductive Price (P : Engines e η g h) (x : Bool) (r n : ℕ) : ℕ → ℕ → Prop
  | light {k : ℕ} (lt : k < blockSize r) : Price P x r n k (probeBill (side g h x) r+1)
  | heavy {j : ℕ} (cost : ((j+1:ℕ):ℝ) ≤ P.D x*(cols r n)*(r:ℝ)^(1+η)/logUnit n) :
      Price P x r n (blockSize r) (probeBill (side g h x) r+(1+flushBill (side g h x) j+1))

theorem Present.limitRun (H : Present e B s hb g h) (width : P.Fits n b) (x : Bool) :
    ∃ t k, Exec (maybeFlush (P.cmd x) (side g h x)) s k t ∧
      Present e (B.limit x) t hb g h ∧
      Saved P s t r n ∧ Controls s t ∧ Price P x r n (B.cache x).history.length k := by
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
  have lo : Seed.limit r n ≤ ptr (side g h x) n := (Nat.le_add_right _ _).trans (hs.low x)
  obtain ⟨t,k,he,U,_,_,fr,_,ctrl,p⟩ := maybeFlush_exec (P.keep x) (P.pass x) (H.live x)
    H.cols (width x) hr (hn.trans hm) (by omega) (size _ _ hr hn) (H.cap x) hi
    (top_le _ hr hn (hs.exp x)) (hs.header.trans_le lo)
  have save : Saved P s t r n := by
    intro a ha
    apply fr
    rcases ha with ha|ha|ha
    · exact Or.inl (ha.trans_le lo)
    · exact Or.inl (ha.2.trans_le (P.low x n))
    · exact Or.inr ((P.high x hr hn).trans ha)
  rcases p with ⟨lt,rfl,eq⟩|⟨eq,j,rfl,cost⟩
  · refine ⟨t,_,he,?_,save,ctrl,.light lt⟩
    rw [Book.limit,ite_eq_right lt.ne]
    exact H.mem eq
  · refine ⟨t,_,he,?_,save,ctrl,?_⟩
    · rw [Book.limit,ite_eq_left eq]
      rw [afterLimit,ite_eq_left eq] at U
      exact H.committed (lease:=P.lease x) (fun hx => hx ▸ P.gap hr hn) U fr
    · rw [eq];exact .heavy cost

def Engines.change (P : Engines e η g h) (x : Bool) :=
  Cmd.seq (pivot e (side g h x)) (maybeFlush (P.cmd x) (side g h x))

def Book.ticks (B : Book F r n) (q g h : ℕ) (x : Bool) (j : Fin (n+r)) :=
  pivotTicks q (side g h x) r (B.cache x).history.length (cols r n)
    (logUnit n) ((B.layout x).free j).val

theorem Present.paid {i : Fin r} {j : Fin (n+r)}
    (H : Present e B s hb g h) (width : P.Fits n b)
    (sl : B.slack) (A : Labels.Args s (SlotsInit.index x r n) (SlotsInit.inv x r n) i j) :
    ∃ t k, Exec (P.change x) s (B.ticks q g h x j+k) t ∧
      Present e (B.advance x i j) t hb g h ∧
      Saved P s t r n ∧ Controls s t ∧
      Price P x r n ((B.cache x).history.length+1) k ∧ (B.advance x i j).slack := by
  obtain ⟨v,he,V,fr,low,ctr⟩ := H.exchange A (sl x)
  obtain ⟨t,k,run,U,sa,ctrl,p⟩ := V.limitRun width x
  have init : Saved P s v r n := by
    intro a ha
    rcases ha with lt|⟨lo,hi⟩|high
    · exact low a lt
    · have hm := (SlotsInit.bounds x r n).2
      exact fr a (Or.inr (by unfold SlotsInit.inv;unfold Seed.cols at *;omega))
        (Or.inl (hi.trans_le (P.low x n)))
    · have he : endOf q r n (side g h x) ≤ a.val :=
        (Nat.le_add_right _ _).trans ((P.high x H.space.pos H.space.rank).trans high)
      have hp : ptr (side g h x) n ≤ endOf q r n (side g h x) := by
        exact (Nat.le_add_right _ 13).trans (Bank.raw_le _ _ _ _ _)
      exact fr a (Or.inr ((H.space.range x x).trans (hp.trans he))) (Or.inr he)
  refine ⟨t,k,.seq he run,U,init.trans sa,fun w hw => (ctrl w hw).trans (ctr w hw),?_,?_⟩
  · simpa only [Book.exchange,Book.put, Function.update_self,Cache.push,List.length_append,
      List.length_singleton] using p
  · intro y
    by_cases eq : y=x
    · subst y
      rw [Book.advance,Book.limit_count]
      exact afterLimit_length (V.cap x)
    · rw [Book.untouched B eq]
      exact sl y

end WMI.PivotCache.Twin
