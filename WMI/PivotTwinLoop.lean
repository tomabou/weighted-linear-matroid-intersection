import WMI.PivotTwinLocal

/-!
# Paying the physical loop by the semantic Step partition

No iteration bound or path list is loaded. The termination and running
time are properties of the same fixed command. The `Local` interface
still charges the search provider and response code separately.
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


variable {M : Site c L R n b} {Z : Stage c L R} {xs : List (Stage.Receipt c L R)}
open Finset

inductive Prefix (z : Cmd) : State b → ℕ → State b → Prop where
  | nil (s : State b) : Prefix z s 0 s
  | step {s t v : State b} {k m : ℕ} (pos : s.reg 143 ≠ word b 0) (f : Exec z s k t)
      (g : Prefix z t m v) : Prefix z s (1+k+1+m) v

theorem Prefix.close {z : Cmd} (hr : Prefix z s k t) (last : t.reg 143 = word b 0) :
    Exec (.loop 143 z) s (k+1) t := by
  induction hr with
  | nil => exact .stop last
  | step pos he _ ih =>
    rw [Nat.add_assoc]
    exact .more pos he (ih last)

theorem Prefix.join {z : Cmd} {m : ℕ} {v : State b}
    (hr : Prefix z s k t) (tail : Exec (.loop 143 z) t m v) :
    Exec (.loop 143 z) s (k+m) v := by
  induction hr with
  | nil => rw [Nat.zero_add];exact tail
  | step pos he _ ih =>
    rw [Nat.add_assoc]
    exact .more pos he (ih tail)

theorem Prefix.prepend {z ender : Cmd} {m : ℕ} {v : State b}
    (hr : Prefix z s k t) (tail : Exec (.seq (.loop 143 z) ender) t m v) :
    Exec (.seq (.loop 143 z) ender) s (k+m) v := by
  cases tail with
  | seq g h =>
    rw [← Nat.add_assoc]
    exact .seq (hr.join g) h

noncomputable def tariff (P : Engines e η g h) (n : ℕ) (xs : List (Stage.Receipt c L R)) :=
  P.rate r n xs.length (xs.flatMap Stage.Receipt.left).length (xs.flatMap Stage.Receipt.right).length

theorem tariff_due (A : Batch P σ τ B xs T k) (empty : B.Empty)
    (hr : 0<r) (hn : r≤n) (hη : 0≤η) : (k:ℝ)+P.double r n ≤ tariff P n xs := by
  obtain ⟨j,lt,H⟩ := A.merged
  obtain ⟨bound,_,_,_⟩ := H.charge (Book.clean empty) hr hn hη
  rw [empty false,empty true,Nat.zero_add,Nat.zero_add] at bound
  have lt' : ((k+1:ℕ):ℝ) ≤ ((j+xs.length:ℕ):ℝ) := by exact_mod_cast lt
  unfold tariff Engines.rate Engines.double
  unfold Engines.bill at bound
  push_cast at lt' ⊢
  linarith only [lt',bound]

variable [DecidableEq E] [DecidableEq F] [DecidableEq L] [DecidableEq R] [Fintype E]

omit [DecidableEq E] [DecidableEq F] [DecidableEq L] [DecidableEq R] [Fintype E] in
theorem Ready.pos (H : Ready P M π σ τ w hb A B s) (hd : 0 < A.state.deficit) :
    s.reg 143 ≠ word b 0 := by
  intro eq
  have := H.count
  rw [eq,word_val,Nat.zero_mod] at this
  omega

theorem Local.burst (Y : Local P M π σ τ hb) (U : Ready P M π σ τ w hb A B s)
    (f : Stage.Burst A xs Z) :
    ∃ T v m j, Prefix (body P M) s m v ∧ Ready P M π σ τ w hb Z T v ∧
      Batch P σ τ B xs T j ∧ m ≤ (xs.map M.fee).sum + j := by
  induction f generalizing s B with
  | nil => exact ⟨_,_,_,_,.nil _,U,.done _,by simp⟩
  | cons win f ih =>
    obtain ⟨T,t,m,j,he,H,R,bill⟩ := Y.win U win
    obtain ⟨W,v,p,k,go,V,A',amount⟩ := ih H
    refine ⟨W,v,_,_,.step (U.pos (by have := win.same_delta;omega)) he go,V,
      .accepted R A',?_⟩
    simp only [List.map_cons,List.sum_cons];omega

structure Final (P : Engines e η g h) (M : Site c L R n b) (π : (E ⊕ Fin r) ≃ Fin (cols r n))
    (σ : L ≃ Fin (n+r)) (τ : R ≃ Fin (n+r)) (w : Word b)
    (hb : logUnit n ≤ b) (Z : Stage c L R) (T : Book F r n) (t : State b) : Prop where
  packed : Present e T t hb g h
  aligned : Aligned π σ τ T Z
  empty : T.Empty
  saved : Spill.Parked t P.reserve n w
  state : ∃ z U, Ready P M π σ τ w hb Z U z ∧ Untouched P z t r n ∧ T=U.clear

noncomputable def sumBill (P : Engines e η g h) (M : Site c L R n b)
    (u : Stage.Blocks A xs Z k) : ℝ :=
  ((xs.map M.fee).sum:ℝ) + ∑ i ∈ range u.size, tariff P n (u.epochs i)

theorem Local.blocks (Y : Local P M π σ τ hb) (fit : P.cell n < 2^b)
    (H : Ready P M π σ τ w hb A B s) (empty : B.Empty) (u : Stage.Blocks A xs Z k) :
    ∃ v T m, Exec (code P M) s m v ∧ Final P M π σ τ w hb Z T v ∧
      ((m+1:ℕ):ℝ) ≤ sumBill P M u := by
  induction u generalizing s B with
  | @last a z wins run done =>
    obtain ⟨T,t,m,j,pre,U,receipts,aux⟩ := Y.burst H run
    have zero : t.reg 143=word b 0 := by
      rw [←word_round (t.reg 143),U.count,done]
    obtain ⟨v,k,go,bill,V,full,fr,_⟩ := U.packed.boundary Y.width Y.eta
    have ctr : Spill.Parked v P.reserve n w :=
      U.saved.keep (P:=P) V.space fit le_rfl (fun x hx _ => fr x (Or.inr hx))
    have later : Exec (code P M) s (m+1+k) v := .seq (pre.close zero) go
    refine ⟨v,T.clear,_,later,⟨V,U.aligned.clear,full,ctr,t,T,U,fr,rfl⟩,?_⟩
    have charge := tariff_due receipts empty V.space.pos V.space.rank Y.eta
    have hw : (m:ℝ) ≤ (((wins.map M.fee).sum+j:ℕ):ℝ) := Nat.cast_le.mpr aux
    simp only [sumBill,Stage.Blocks.size,Finset.sum_range_one,Stage.Blocks.epochs]
    push_cast at hw bill ⊢
    linarith only [charge,hw,bill]
  | @more a b next out wins tail cap es l run miss rest progress ih =>
    obtain ⟨T,t,m,j,pre,U,receipts,aux⟩ := Y.burst H run
    have pos : 0 < b.state.deficit := by
      have eq := rest.decrease 0 rest.size_pos
      rw [rest.zero_eq,rest.success_zero] at eq
      rw [miss.effects.1] at eq
      omega
    obtain ⟨v,k,go,V,dark⟩ := Y.dark U miss pos
    obtain ⟨u,Z,p,later,W,ht⟩ := ih V T.empty
    have step : Exec (code P M) t (1+k+1+p) u :=
      (Prefix.step (U.pos pos) go (.nil v)).prepend (m:=p) later
    refine ⟨u,Z,_,pre.prepend step,W,?_⟩
    have A : Batch P σ τ B (wins++[(b,cap,es)]) T j :=
      receipts.append (.miss miss.2.1 (.done _))
    have charge := tariff_due A empty U.packed.space.pos U.packed.space.rank Y.eta
    have hw : (m:ℝ) ≤ (((wins.map M.fee).sum+j:ℕ):ℝ) := Nat.cast_le.mpr aux
    simp only [sumBill,Stage.Blocks.size,Finset.sum_range_succ',Stage.Blocks.epochs,
      List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    unfold sumBill at ht
    push_cast at hw dark ht ⊢
    linarith only [charge,hw,dark,ht]


/-- Use exactly the blocks, pivot streams and debit receipts of `Paid`.
The addend involving `M.fee` is a real remaining obligation; no numerical
pivot, termination test or eager/forced flush is left inside it. -/
theorem Local.paid {N : ℕ} (Y : Local P M π σ τ hb) (fit : P.cell n < 2^b)
    (H : Ready P M π σ τ w hb A B s) (empty : B.Empty)
    {full : Z.state.deficit = 0} {S : Stage.Statement c N} (wide : n ≤ N)
    (ledgered : Stage.Paid A xs Z full S) :
    ∃ v T m, Exec (code P M) s m v ∧
      RAM.run (compile (code P M)) (m+1) (word b 0) s = some v ∧
      Final P M π σ τ w hb Z T v ∧
      ((m+1:ℕ):ℝ) ≤ ((xs.map M.fee).sum:ℝ) + P.mult*ledger S.buffers (multiplier η r n) := by
  obtain ⟨k,u,size,hl,hr,hc⟩ := ledgered.effective
  obtain ⟨v,T,m,run,V,bill⟩ := Y.blocks fit H empty u
  refine ⟨v,T,_,run,run.run_compile Y.text,V,bill.trans (add_le_add le_rfl ?_)⟩
  have bound := budget P S.buffers H.packed.space.rank wide Y.eta
  have eq : S.steps.scale.steps = u.size := size
  rw [eq,hl,hr] at bound
  refine le_trans ?_ bound
  refine le_of_eq (Finset.sum_congr rfl (fun i hi => ?_))
  have hwidth : (S.steps.scale.epochs i).count = (u.epochs i).length := (hc i (mem_range.mp hi)).1
  rw [hwidth]
  rfl

end WMI.PivotCache.Twin.Loop
