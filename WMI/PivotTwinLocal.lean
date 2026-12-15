import WMI.PivotTwinPeriod
import WMI.PivotTwinBurst

/-!
# A flat one-digit control loop around the numerical engine

The input is not a list of receipts. Register 143 is the deficit; the
loop terminates by reading that register. The response command sees the
actual tape and flag, not a mathematical successor. Its obligations are
deliberately explicit: update the price/priority image, prepare the support
engine and keep the two physical dictionaries and the saved scale digit.
No instance of that local response command is postulated here.
-/
namespace WMI.PivotCache.Twin.Loop
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut WMI.Search.Emit
variable {F : Type} [Field F] {b q r n g h lo k u p d cap base keys : ℕ} {s t : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ}
  {B T : Book F r n} {x : Bool} {P : Engines e η g h}
  {L R E : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
  {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {A A' : Stage c L R}
  {es : List Event} {w : Word b}

structure Site (c : GX.Scale D₀ D₁) (L R : Type) (n b : ℕ) where
  engine : Cmd
  refresh : Cmd
  image : Stage c L R → Book F r n → State b → Prop
  fee : Stage.Receipt c L R → ℕ

variable {M : Site c L R n b}

def body (P : Engines e η g h) (M : Site c L R n b) := Cmd.seq (P.period M.engine) M.refresh
def code (P : Engines e η g h) (M : Site c L R n b) :=
  Cmd.seq (.loop 143 (body P M)) P.boundary

structure Ready (P : Engines e η g h) (M : Site c L R n b) (π : (E ⊕ Fin r) ≃ Fin (cols r n))
    (σ : L ≃ Fin (n+r)) (τ : R ≃ Fin (n+r)) (w : Word b)
    (hb : logUnit n ≤ b) (A : Stage c L R) (B : Book F r n) (s : State b) : Prop where
  packed : Present e B s hb g h
  aligned : Aligned π σ τ B A
  slack : B.slack
  saved : Spill.Parked s P.reserve n w
  count : (s.reg 143).val = A.state.deficit
  image : M.image A B s

/-- The response may update primal, price and support data. The
permutation arrays and both suspended numerical images stay owned
by the pivot driver. -/
structure Protected (P : Engines e η g h) (s t : State b) (r n : ℕ) : Prop where
  hdr : t.mem (word b 0) = s.mem (word b 0) ∧ t.mem (word b 1) = s.mem (word b 1)
  tags : ∀ a : Word b, Seed.limit r n ≤ a.val → a.val < SlotsInit.stop r n → t.mem a = s.mem a
  banks : ∀ x (a : Word b), ptr (side g h x) n ≤ a.val →
      a.val < endOf q r n (side g h x) → t.mem a = s.mem a
  digit : t.mem (word b (P.cell n)) = s.mem (word b (P.cell n))

variable [DecidableEq E] [DecidableEq F] [DecidableEq L] [DecidableEq R] [Fintype E]

abbrev Port (P : Engines e η g h) (M : Site c L R n b)
    (s : State b) (A : Stage c L R) :=
  Journal.Delivery (n:=n) P M.engine s A

def Case (A A' : Stage c L R) (cap : ℕ) (es : List Event) (flag : Word b) :=
  (A.Commit A' cap es ∧ flag = word b 0) ∨
  (A.Restart A' cap es ∧ flag = word b 1)

structure Local (P : Engines e η g h) (M : Site c L R n b)
    (π : (E ⊕ Fin r) ≃ Fin (cols r n)) (σ : L ≃ Fin (n+r)) (τ : R ≃ Fin (n+r))
    (hb : logUnit n ≤ b) : Prop where
  width : P.Fits n b
  text : (code P M).span < 2^b
  eta : 0 ≤ η
  port : ∀ {A B s w}, Ready P M π σ τ w hb A B s → 0 < A.state.deficit →
    Nonempty (Port P M s A)
  respond : ∀ {A A' B T s t w cap es}, Ready P M π σ τ w hb A B s →
    ∀ D : Port P M s A,
      Case A A' cap es (t.reg 170) → A'.q.Cursor (t.reg 141).val →
      Present e T t hb g h → Aligned π σ τ T A' → T.slack →
      Journal.Ticket D t → Journal.Retained P s t r n D.first →
      ∃ v m, Exec M.refresh t m v ∧ Protected P t v r n ∧
        (v.reg 143).val = A'.state.deficit ∧ M.image A' T v ∧
        D.read + m + 4 ≤ M.fee (A,cap,es)

theorem Local.epoch_text (Y : Local P M π σ τ hb) : (P.period M.engine).span < 2^b := by
  have ht := Y.text
  simp only [code,body,Cmd.span] at ht
  omega

theorem Local.reply (Y : Local P M π σ τ hb) (U : Ready P M π σ τ w hb A B s)
    (D : Port P M s A) (which : Case A A' cap es (t.reg 170))
    (next : A'.q.Cursor (t.reg 141).val) (V : Present e T t hb g h) (al : Aligned π σ τ T A')
    (sl : T.slack)
    (tape : Journal.Ticket D t) (fr : Journal.Retained P s t r n D.first) :
    ∃ v m, Exec M.refresh t m v ∧ Ready P M π σ τ w hb A' T v ∧
      D.read + m + 4 ≤ M.fee (A,cap,es) := by
  obtain ⟨v,m,go,frame,digit,image,bill⟩ := Y.respond U D which next V al sl tape fr
  have high := D.bounds
  have low := D.room
  have hcell : P.cell n < 2^b := by omega
  have parked : Spill.Parked t P.reserve n w := by
    change t.mem (word b (P.cell n)) = w
    rw [fr.2 _ (by rw [word_exact hcell]; exact (P.region 0 V.space).1)
      (by rw [word_exact hcell];omega) (by rw [word_exact hcell];omega)]
    exact U.saved
  refine ⟨v,m,go,⟨V.frame frame.hdr frame.tags frame.banks,al,sl,?_,digit,image⟩,bill⟩
  exact frame.digit.trans parked

theorem Local.win (Y : Local P M π σ τ hb) (U : Ready P M π σ τ w hb A B s)
    (hc : A.Commit A' cap es) :
    ∃ T v m j, Exec (body P M) s m v ∧ Ready P M π σ τ w hb A' T v ∧
      Replay P σ τ B (Stage.Receipt.left (A,cap,es))
        (Stage.Receipt.right (A,cap,es)) T j ∧
      m + 2 ≤ M.fee (A,cap,es) + j := by
  obtain ⟨D⟩ := Y.port U (by have := hc.same_delta;omega)
  obtain ⟨T,t,ops,j,he,_,bill,replay,_,V,sl,al,tape,flag,cur,_,fr⟩ :=
    periodHit U.packed Y.width U.slack U.aligned hc D Y.epoch_text Y.eta
  obtain ⟨v,m,go,R,charge⟩ := Y.reply U D (Or.inl ⟨hc,flag⟩) cur V al sl tape fr
  exact ⟨T,v,_,j,.seq he go,R,replay,by omega⟩

theorem Local.dark (Y : Local P M π σ τ hb) (U : Ready P M π σ τ w hb A B s)
    (hc : A.Restart A' cap es) (active : 0 < A.state.deficit) :
    ∃ v m, Exec (body P M) s m v ∧ Ready P M π σ τ w hb A' B.clear v ∧
      ((m+2:ℕ):ℝ) ≤ M.fee (A,cap,es) + P.double r n := by
  obtain ⟨D⟩ := Y.port U active
  obtain ⟨t,j,he,_,bill,V,empty,al,tape,flag,_,cur,fr⟩ :=
    periodMiss U.packed Y.width U.aligned hc D Y.epoch_text Y.eta
  obtain ⟨v,m,go,R,charge⟩ := Y.reply U D (Or.inr ⟨hc,flag⟩) cur V al (Book.clean empty) tape fr
  refine ⟨v,_,.seq he go,R,?_⟩
  have h : ((D.read + m + 4:ℕ):ℝ) ≤ M.fee (A,cap,es) :=
    Nat.cast_le.mpr charge
  push_cast at h bill ⊢
  linarith only [h,bill]

end WMI.PivotCache.Twin.Loop
