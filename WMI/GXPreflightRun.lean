import WMI.GXPreflightBitmap

/-! # Sorted active cuts and both price arrays, within a single bounded lease -/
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

open WMI.Search.Nested.Dispatch

def tail : List Op := [.lit 225 1,.alu .add 225 240 225,.alu .add 234 224 241]
def program := Cmd.seq call (.seq (bank false) (.seq (bank true) (block tail)))
def fee (r n b : ℕ) :=
  let C := Seed.cols r n
  callFee r C + (costOne r C b + (costOne r C b + 3))

theorem Envelope.room (R : Envelope lo r n b) : SlotsInit.stop r n<2^b := by
  have := R.fit;have := R.low
  unfold lease at *;omega

structure Board (u : Stage c E E) (s : State b) (lo n start stride : ℕ)
    (f : V E r → Bool) (xs : List Cuts.Key) : Prop where
  image : Cuts.Image s lo start stride (Cuts.cuts r xs)
  sortedOrder : Rank.ByPriority s (sorted lo (Seed.cols r n)) (es u f)
  values : ∀ side, Picture s u side (addr lo (Seed.cols r n) side)

theorem Board.keep {xs : List Cuts.Key}
    (D : Board u s lo n start stride f xs) (U : Stored u B s f)
    (X : Evidence u B f xs) (R : Envelope lo r n b)
    (L : ∀ x : Word b, x.val<lease lo (Seed.cols r n) → t.mem x=s.mem x) :
    Board u t lo n start stride f xs := by
  let C := Seed.cols r n
  have H : lo+28*C<2^b := R.fit
  have step (j : ℕ) (hj : j<lo+28*C) := L (word b j) (by rw [word_exact (hj.trans H)];exact hj)
  have cover : Cuts.total r≤4*C := by
    have := Cuts.small U.pos
    unfold C Seed.cols;omega
  refine ⟨copied D.image ?_,?_,?_⟩
  · intro i hi
    rw [Cuts.length X.selected] at hi
    exact step _ (by omega)
  · obtain ⟨ord,o,M⟩ := D.sortedOrder
    refine ⟨ord,o,fun j => ?_⟩
    have hi : j.val<2*C := j.isLt.trans_eq X.len
    exact (step _ (by change lo+8*C+j.val<lo+28*C;omega)).trans (M j)
  · intro side l
    have hv : u.p.tag l<C := U.tag l
    exact (step _ (by
      change lo+26*C+side.toNat*C+u.p.tag l<lo+28*C
      cases side <;> simp <;> omega)).trans (D.values side l)

theorem execution (U : Stored u B s f) (tag : ∀ z, (π z).val=u.p.tag z)
    (A : Args s lo start stride) (R : Envelope lo r n b) :
    ∃ t k xs, Exec program s k t ∧ k≤fee r n b ∧
      Evidence u B f xs ∧ Status t r n lo start stride ∧ Board u t lo n start stride f xs ∧
      t.reg 225=word b (keybase r n+1) ∧ t.reg 234=word b (lease lo (Seed.cols r n)) ∧
      Zone Trials.shield lo (lease lo (Seed.cols r n)) s t ∧
      t.reg 90=s.reg 90 ∧ t.reg 91=s.reg 91 := by
  let C := Seed.cols r n
  have H : lo+28*C<2^b := R.fit
  have cover : Cuts.total r≤4*C := by
    have := Cuts.small U.pos
    unfold C Seed.cols;omega
  obtain ⟨y,k,xs,E,K,X,S,I,O,m₀,r₀⟩ := called U A R
  have low := R.low
  have Y : Stored u B y f := U.keep R.room (fun x h=>m₀ _ (.inl (h.trans_le low)))
  obtain ⟨v,i,e,l,V,m₁,r₁⟩ := bank_exec Y tag S R false
  have m₁' (x : Word b) (h : x.val<mid lo C ∨ tokens lo C+C≤x.val) :
      v.mem x=y.mem x := by
    apply m₁
    · exact h.imp_right (fun hx => le_trans (Nat.le_add_right _ _) hx)
    · change x.val<addr lo C false ∨ addr lo C false+C≤x.val
      simp only [addr,Bool.toNat_false,Nat.zero_mul,Nat.add_zero]
      unfold mid tokens at *;omega
  have T := S.keep r₁
  have Z : Stored u B v f := Y.keep R.room (fun x h=>m₁' _ (.inl (by unfold mid;omega)))
  obtain ⟨w,j,ej,L,W,m₂,r₂⟩ := bank_exec Z tag T R true
  have m₂' (x : Word b) (h : x.val<mid lo C ∨ (tokens lo C≤x.val ∧ x.val<tokens lo C+C) ∨
      lease lo C≤x.val) : w.mem x=v.mem x := by
    apply m₂
    · change x.val<mid lo C ∨ tokens lo C≤x.val
      unfold tokens lease at *;omega
    · change x.val<addr lo C true ∨ addr lo C true+C≤x.val
      simp only [addr,Bool.toNat_true,Nat.one_mul]
      unfold mid tokens lease at *;omega
  let t := execute tail w
  have H' := T.keep r₂
  have last : Status t r n lo start stride := by
    refine ⟨⟨H'.base,H'.head,H'.step⟩,H'.midLoc,H'.tokenLoc,H'.num,H'.original,H'.count,H'.ord,
      H'.left,H'.right,H'.rows⟩
  have reg (i : Reg) (hi : high i) : t.reg i=s.reg i := by
    have h0 : t.reg i=w.reg i := Rank.frame (block_exec tail w)
      (f:=fun d => decide (d.val=225 ∨ d.val=234)) (by decide) _
        (by unfold high Trials.shield at hi;simp only [Fin.ext_iff] at hi
            simp only [decide_eq_false_iff_not];omega)
    exact h0.trans ((r₂ i (.inl hi)).trans ((r₁ i (.inl hi)).trans (r₀ i hi)))
  have before (x : Word b) (h : x.val<lo+18*C) : t.mem x=y.mem x :=
    (m₂' x (.inl h)).trans (m₁' x (.inl h))
  refine ⟨t,_,xs,.seq E (.seq e (.seq ej (block_exec tail w))),
    Nat.add_le_add K (Nat.add_le_add l (Nat.add_le_add L le_rfl)),X,last,
    ⟨copied I ?_,?_,?_⟩,?_,?_,⟨?_,fun i _ hi=>reg i (.inl hi)⟩,reg _ (.inr (.inl rfl)),
    reg _ (.inr (.inr (.inl rfl)))⟩
  · intro i hi
    rw [Cuts.length X.selected] at hi
    exact before _ (by rw [word_exact (by omega)];omega)
  · obtain ⟨ord,o,M⟩ := O
    refine ⟨ord,o,fun i=>?_⟩
    have lt : i.val<2*C := i.isLt.trans_eq X.len
    exact (before (word b (lo+8*C+i.val)) (by rw [word_exact (by omega)];omega)).trans (M i)
  · intro side
    cases side
    · intro z
      have lt : u.p.tag z<C := U.tag z
      have p : addr lo C false=tokens lo C := by simp [addr]
      exact (m₂' (word b (addr lo C false+u.p.tag z)) (.inr (.inl (by
        rw [p,word_exact (by unfold tokens;omega)];omega)))).trans (V z)
    · exact W
  · change Bin.eval .add (w.reg 240) (word b 1)=_
    rw [H'.original,wAdd]
  · change Bin.eval .add (w.reg 224) (w.reg 241)=_
    rw [H'.tokenLoc,H'.count,wAdd]
    change word b (lo+26*C+2*C)=word b (lo+28*C)
    congr 1;omega
  · intro x hx
    change x.val<lo ∨ lo+28*C≤x.val at hx
    exact (m₂' x (by unfold mid lease;omega)).trans ((m₁' x (by unfold mid tokens;omega)).trans
      (m₀ x (by change x.val<lo ∨ lo+18*C+8*C≤x.val;omega)))

end WMI.PivotCache.Rebase.Register.Preflight
