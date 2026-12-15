import WMI.GXPreflightBank

/-! # Charged serial lookup and physical register preservation -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Search WMI.Search.Cut WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd N ℓ : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B : Twin.Book F r n}
  {f : V E r → Bool} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}
set_option maxHeartbeats 1800000

variable {start stride : ℕ}

set_option maxRecDepth 4096

theorem bank_exec (U : Stored u B s f) (tag : ∀ z, (π z).val=u.p.tag z)
    (H : Status s r n lo start stride) (R : Envelope lo r n b) (side : Bool) :
    let C := Seed.cols r n
    ∃ t k, Exec (bank side) s k t ∧ k≤costOne r C b ∧
      Picture t u side (addr lo C side) ∧
      (∀ x : Word b, (x.val<mid lo C ∨ tokens lo C≤x.val) →
        (x.val<addr lo C side ∨ addr lo C side+C≤x.val) → t.mem x=s.mem x) ∧
      ∀ j, anchor j → t.reg j=s.reg j := by
  intro C
  have hr := U.pos
  have hc : r+r≤C := by unfold C Seed.cols;omega
  have cap : lo+28*C<2^b := R.fit
  have low := R.low
  have keyFit : SlotsInit.stop r n<2^b := by omega
  have below : SlotsInit.stop r n≤mid lo C := by unfold mid;omega
  have above : Pairs.output (mid lo C) r+2*r≤tokens lo C := by unfold Pairs.output mid tokens;omega
  have inside : tokens lo C≤addr lo C side ∧ addr lo C side+C≤lease lo C := by
    cases side <;> simp [addr,tokens,lease] <;> omega
  have span := (U.clean side (.inr ⟨0,hr⟩)).span
  have all (j) : Clean b r (vector u side j) := U.clean _ _
  obtain ⟨I,len,target,eq⟩ := enter R H side
  let v := execute (openBank side) s
  have V : Stored u B v f := U.keep keyFit (fun x _=>congrFun eq _)
  obtain ⟨w,k,xs,E,L,W,count,table,X,F,keep⟩ := Pairs.fast_exec I (V.agenda below side) span all
    (above.trans_lt (by unfold tokens;omega))
  have WV : Stored u B w f := V.keep keyFit (fun x h => F x (.inl (h.trans_le below)))
  have K (j : Reg) (hx : anchor j) : w.reg j=s.reg j := by
    by_cases h : j=141
    · subst j;exact keep
    exact Rank.frame (Exec.seq (block_exec (openBank side) s) E)
      (f:=movable) (by cases side <;> decide) j (keep₀ j hx h)
  have len' : w.reg 226=word b C :=
    (Cost.Radix.preserved E (j:=226) (by cases side <;> decide)).trans len
  have out : w.reg 227=word b (addr lo C side) :=
    (Cost.Radix.preserved E (j:=227) (by cases side <;> decide)).trans target
  let y := execute (openQuery side) w
  have Y : Stored u B y f := WV.keep keyFit (fun _ _=>rfl)
  have src := Y.source (p:=addr lo C side) tag (below.trans (by unfold mid addr tokens;omega)) side
  have small := X.limit
  obtain ⟨t,l,G,P,M,read⟩ :=
    Lookup.execute_all (ret (H.keep K) len' out W count) src all X table
      (by change Pairs.output (mid lo C) r+_≤addr lo C side;omega)
      (inside.2.trans_lt R.fit)
  have run : Exec (bank side) s (9+(k+(12+l))) t := .seq (block_exec (openBank side) s) (.seq E (.seq (block_exec (openQuery side) w) G))
  refine ⟨t,_,run,?_,picture U tag read,?_,?_⟩
  · exact Nat.add_le_add_left (Nat.add_le_add L (Nat.add_le_add_left P 12)) 9
  · intro x h j
    have mo : t.mem x=w.mem x := M x j
    have hi : mid lo C+(8*r+2)≤tokens lo C := by unfold mid tokens;omega
    exact mo.trans ((F x (by change x.val<mid lo C ∨ mid lo C+(8*r+2)≤x.val;omega)).trans (congrFun eq x))
  · intro j hj
    by_cases he : j=141
    · subst j
      exact (Cost.Radix.preserved G (j:=141) (by cases side <;> decide)).trans keep
    exact Rank.frame run (fixed side) j (keep₀ j hj he)

end WMI.PivotCache.Rebase.Register.Preflight
