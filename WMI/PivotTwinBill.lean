import WMI.PivotTwinDriver
import WMI.PivotTwinUnit

/-!
# The queue clock is charged to the same stack and history lengths

A carry into the next accepted stream is not forgotten, nor is a
partially used block charged a whole flush for each path. Per-bank
quotients are exact on the combined input length and old residue.
-/
namespace WMI.PivotCache.Twin
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.GX
variable {F : Type} [Field F] {b q r n g h m k u v : ℕ}
  {e : F ≃ Fin q} {η : ℝ} {B T : Book F r n} {x : Bool} {P : Engines e η g h}
  {L R : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)}
  {ms : List (Table.Move (Fin r) L)} {ns : List (Table.Move R (Fin r))}

def Book.used (B : Book F r n) (x : Bool) := (B.cache x).history.length

theorem Book.count (B : Book F r n) (x : Bool) (i : Fin r) (j : Fin (n+r)) :
    (B.advance x i j).used x = residue (blockSize r) (B.used x) := by
  unfold Book.used Book.advance
  rw [Book.limit_count]
  simp only [Book.exchange,Book.put,Function.update_self]
  exact Bank.pushed_count _ _

theorem Book.carry (B : Book F r n) (x : Bool) (i : Fin r) (j : Fin (n+r)) (hs : B.slack) :
    B.used x+1 = fires (blockSize r) (B.used x)*blockSize r + (B.advance x i j).used x := by
  rw [B.count]
  have h : Counter (blockSize r) (B.used x) 0 (B.used x) := ⟨hs x,by simp⟩
  simpa only [zero_add] using h.advance.exact_count

noncomputable def Engines.base (P : Engines e η g h) (r n : ℕ) : ℝ :=
  29 + P.unit false r n + P.unit true r n

noncomputable def Engines.bill (P : Engines e η g h) (r n m u v : ℕ) : ℝ :=
  1 + m*P.base r n + u*P.surcharge false r n + v*P.surcharge true r n

theorem Replay.account (R : Replay P σ τ B ms ns T k) (sl : B.slack)
    (hr : 0 < r) (hn : r ≤ n) (hη : 0 ≤ η) :
    ∃ u v, Counter (blockSize r) (B.used false+ms.length) u (T.used false) ∧
      Counter (blockSize r) (B.used true+ns.length) v (T.used true) ∧
      (k:ℝ) ≤ P.bill r n ms.length u v ∧ ms.length = ns.length := by
  induction R with
  | done B =>
    exact ⟨0,0,⟨sl _,by simp⟩,⟨sl _,by simp⟩,by simp [Engines.bill],rfl⟩
  | @more B T i j k ms ns a c hs p₀ p₁ rest ih =>
    let U := B.advance false a.g (σ a.h)
    let V := U.advance true c.h (τ c.g)
    have uf : U.used true = B.used true := by
      unfold U Book.used;rw [Book.untouched _ (by decide : true ≠ false)]
    have vf : V.used false = U.used false := by
      unfold V Book.used;rw [Book.untouched _ (by decide : false ≠ true)]
    have h₀ : B.used false+1 = fires (blockSize r) (B.used false)*blockSize r + V.used false := by
      rw [vf];exact B.carry _ _ _ hs
    have hU : U.slack := by
      intro x;cases x
      · change U.used false < _
        unfold U;rw [Book.count]
        have c : Counter (blockSize r) (B.used false) 0 (B.used false) :=
          ⟨hs _,by simp⟩
        exact c.advance.rem_lt
      · change U.used true < _;rw [uf];exact hs true
    have h₁ : B.used true+1 = fires (blockSize r) (B.used true)*blockSize r + V.used true := by
      rw [←uf];exact U.carry _ _ _ hU
    have hV : V.slack := by
      intro x;cases x
      · change V.used false < _;rw [vf];exact hU false
      · change V.used true < _;unfold V;rw [Book.count]
        have d : Counter (blockSize r) (U.used true) 0 (U.used true) := ⟨hU _,by simp⟩
        exact d.advance.rem_lt
    obtain ⟨u,v,⟨lt₀,c₀⟩,⟨lt₁,c₁⟩,cost,len⟩ := ih hV
    change V.used false + _ = _ at c₀
    change V.used true + _ = _ at c₁
    refine ⟨fires (blockSize r) (B.used false)+u,fires (blockSize r) (B.used true)+v,
      ⟨lt₀,?_⟩,⟨lt₁,?_⟩,?_,by simp only [List.length_cons,len]⟩
    · rw [List.length_cons,Nat.add_mul];omega
    · rw [List.length_cons,Nat.add_mul];omega
    · have l := p₀.bound hr hn (hs _) ((B.layout false).free (σ a.h)) hη
      have z := p₁.bound hr hn (hs _) ((B.layout true).free (τ c.g)) hη
      unfold Engines.bill Engines.base at cost ⊢
      unfold Book.ticks Book.used
      simp only [List.length_cons,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at l z ⊢
      linarith only [l,z,cost]

theorem Replay.charge (R : Replay P σ τ B ms ns T k) (sl : B.slack)
    (hr : 0 < r) (hn : r ≤ n) (hη : 0 ≤ η) :
    (k:ℝ) ≤ P.bill r n ms.length
      ((B.used false+ms.length)/blockSize r) ((B.used true+ns.length)/blockSize r) ∧
    (B.used false+ms.length)%blockSize r = T.used false ∧
    (B.used true+ns.length)%blockSize r = T.used true ∧ ms.length = ns.length := by
  obtain ⟨u,v,a,b,w,l⟩ := R.account sl hr hn hη
  exact ⟨by rw [a.div,b.div];exact w,a.mod,b.mod,l⟩

open WMI.GX.Net WMI.GX.Net.Priority WMI.Search WMI.Search.Cut WMI.Search.Emit

variable {E : Type} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
  {D₀ D₁ : Matrix (Fin r) E F} {c : Scale D₀ D₁} {A A' : Stage c L R}
  {es : List Event} {s : State b} {hb : logUnit n ≤ b} {cap lo base keys p : ℕ}
  [DecidableEq E] [DecidableEq F] [DecidableEq L] [DecidableEq R]
  {eg : Engine b A.q.graph}

noncomputable def Engines.upper (P : Engines e η g h) (B : Book F r n) (m : ℕ) :=
  P.bill r n m ((B.used false+m)/blockSize r) ((B.used true+m)/blockSize r)

/-- The same program that creates and consumes the move stream has both
the correctness and clock conclusions. Fuel in the conclusion includes
the final halt. The callback cost as well as both old bank remainders are
explicit in this per-epoch bound. -/
theorem compiled (H : Present e B s hb g h) (width : P.Fits n b)
    (sl : B.slack) (C : Aligned π σ τ B A)
    (hc : A.Commit A' cap es) (cur : A.q.Cursor lo)
    (feed : Stage.Feed A lo eg s base keys p k)
    (sep : P.stop r n ≤ eg.first)
    (text : (P.driver eg.code).span < 2^b)
    (left : s.reg 178 = word b (SlotsInit.inv false r n))
    (right : s.reg 179 = word b (SlotsInit.inv true r n)) (hη : 0 ≤ η) :
    let m := (Stage.Receipt.left (A,cap,es)).length
    ∃ T t clocks, Exec (P.driver eg.code) s clocks t ∧
      RAM.run (compile (P.driver eg.code)) (clocks+1) (word b 0) s = some t ∧
      ((clocks+1:ℕ):ℝ) ≤ Stage.probeCost A lo k eg.fees + P.upper B m + 1 ∧
      Present e T t hb g h ∧ T.slack ∧ Aligned π σ τ T A' ∧
      (∀ x, (B.used x + m)%blockSize r = T.used x) ∧
      Parser.Tape t (Emit.tape p r A.q.labels.length) (answer (A.liveEntry lo).tape) ∧
      t.reg 170 = word b 0 ∧ A'.q.Cursor (t.reg 141).val ∧
      (∀ x, quantity x (A.liveEntry lo).tape + A'.potential (t.reg 141).val x ≤ A.potential lo x) ∧
      Lower s t r n := by
  intro m
  have htxt : (producer eg.code).span < 2^b := by
    simp only [Engines.driver,Emit.driver,Cmd.span] at text
    omega
  obtain ⟨T,t,cpu,moves,he,hcpu,M,Z,sl',C',tape,flag,_,_,_,next,pay,low,_⟩ :=
    commit H width sl C hc cur feed sep htxt left right
  obtain ⟨bill,hl,hr,len⟩ := M.charge sl H.space.pos H.space.rank hη
  rw [←len] at hr bill
  refine ⟨T,t,_,he,he.run_compile text,?_,Z,sl',C',?_,tape,flag,next,pay,low⟩
  · have bound : ((cpu+1:ℕ):ℝ) ≤ Stage.probeCost A lo k eg.fees := by exact_mod_cast hcpu
    change (moves:ℝ) ≤ P.upper B m at bill
    push_cast at bound ⊢
    linarith only [bound,bill]
  · intro x;cases x
    · exact hl
    · exact hr

end WMI.PivotCache.Twin
