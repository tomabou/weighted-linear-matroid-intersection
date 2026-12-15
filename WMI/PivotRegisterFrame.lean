import WMI.PivotRegisterLaunch
import WMI.PivotTwinDualPrepare

/-! # Owning the two live numerical banks across price-only changes -/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

theorem keep_price (I : Present P Z B s H hb)
    (fr : ∀ a : Word b, (a.val≤1 ∨ Seed.limit r n≤a.val) →
      a.val<stop Z q H → t.mem a=s.mem a) : Present P Z B t H hb := by
  have R := I.room
  have low : start g h n false≤stop Z q H := (R.bankOrder false).trans (R.bankStop false)
  have hi := R.fit
  have positive := (R.old.header.trans_le ((Nat.le_add_right _ _).trans R.slots_low))
  have good : 1<2^b := by omega
  have min : Seed.limit r n ≤ SlotsInit.stop r n := Nat.le_add_right _ _
  have low' := min.trans (R.old.low false)
  refine ⟨R,?_,?_,?_,?_⟩
  · rw [fr _ (.inl (by rw [word_exact (by omega)];omega)) (by rw [word_exact (by omega)];omega)]
    exact I.rows
  · unfold Bank.Header at *
    rw [fr _ (.inl (word_exact good).le) (by rw [word_exact good];omega)]
    exact I.cols
  · intro x
    have h := R.keyhigh
    have room := h.trans low
    have k := R.keylow
    have w₀ := word_exact (b:=b) (show Z.keys+(if x then 2 else 0)<2^b by cases x <;> simp <;> omega)
    have w₁ := word_exact (b:=b) (show Z.keys+(if x then 2 else 0)+1<2^b by cases x <;> simp <;> omega)
    refine ⟨?_,?_⟩
    · rw [fr _ (.inr (by rw [w₀];omega)) (by rw [w₀];cases x <;> simp <;> omega)]
      exact (I.keys x).1
    · rw [fr _ (.inr (by rw [w₁];omega)) (by rw [w₁];cases x <;> simp <;> omega)]
      exact (I.keys x).2
  · intro x
    apply R.one_mem (I.one x)
    intro a h
    rcases h with h|h|h|h
    · have n := (SlotsInit.bounds x r n).2
      have l := R.slots_low
      unfold SlotsInit.inv at h
      exact fr _ (.inr ((SlotsInit.bounds x r _).1.trans h.1)) (by omega)
    · exact fr _ (.inr (low'.trans ((R.start_le x).trans h.1))) (h.2.trans_le (R.bankStop x))
    · exact fr _ (.inr (low'.trans ((R.prior x).trans h.1))) (h.2.trans_le (R.revStop x))
    · exact fr _ (.inr (min.trans h.1)) (h.2.trans_le low)

theorem tape_low (r n : ℕ) :
    keybase r n+8*(n+r+r) ≤ Seed.limit r n := by
  unfold keybase First.layout Seed.limit Seed.second Seed.first Slots.base;dsimp;omega

theorem keep_initial (U : Stamp u) (I : Edit.Initial u s (keybase r n) f)
    (fit : Seed.limit r n<2^b)
    (fr : ∀ a : Word b, a.val<Seed.limit r n → t.mem a=s.mem a) :
    Edit.Initial u t (keybase r n) f := by
  have lim := tape_low r n
  unfold Edit.Initial at *
  apply Emit.Old.keep I
  · rw [List.length_map,size,U.labels,Solver.length]
    omega
  intro x _ hx
  rw [List.length_map,size,U.labels,Solver.length] at hx
  exact fr _ (by omega)

structure Place (P : Engines e η g h) (Z : TwinDual.Layout r n) (H b y : ℕ) : Prop where
  order : stop Z q H≤P.cell n
  array : P.cell n+5+(n+r+r)≤ptr y n
  fit : ptr y n+3*r<2^b

structure Ready (P : Engines e η g h) (Z : TwinDual.Layout r n) (H : ℕ) (hb : 2^H≤b)
    (y j : ℕ) (u : Solver.Phase m) (B : Twin.Book F r n) (s : State b) : Prop where
  position : Place P Z H b y
  packed : Present P Z B s H hb
  slack : B.slack
  aligned : Official B u
  phase : Stamp u
  initial : ∃ f, Edit.Initial u s (keybase r n) f
  digit : Twin.Spill.Parked s P.reserve n (word b i)
  port : ∃ lo, Source P u s lo (ptr y n) (ptr j n)

theorem Place.low (E : Place P Z H b y) (I : Present P Z B s H hb) :
    Seed.limit r n<2^b := by
  have h₀ : Seed.limit r n≤P.cell n := (Nat.le_add_right _ _).trans (I.room.slots_low.trans E.order)
  have := E.array
  have := E.fit
  omega

theorem recovered (ha : A.admissible d) (E : Place P Z H b y)
    (I : Present P Z B s H hb) (sl : B.slack)
    (O : Official B u) (U : Stamp u)
    (keys : Edit.Initial u s (keybase r n) f)
    (digit : Twin.Spill.Parked s P.reserve n (word b i))
    (pins : StateOut t r n u.state.deficit lo u.q.top (P.cell n) (ptr y n) (ptr j n))
    (mark : Mark.Image t (P.cell n+5) u) (cut : u.q.cut=0) (cur : u.q.Cursor lo) (cap : lo≤r)
    (mem : ∀ x : Word b, x.val ≤ P.cell n → t.mem x=s.mem x) :
    Ready P Z H hb y j u B t := by
  have J := keep_below (t:=t) I (fun _ h => mem _ (h.le.trans E.order))
  have L := (show Seed.limit r n≤SlotsInit.stop r n from Nat.le_add_right _ _).trans
    (I.room.slots_low.trans E.order)
  have C := keep_initial (t:=t) U keys (E.low I) (fun _ h => mem _ (h.le.trans L))
  have fit := E.fit
  have array := E.array
  exact ⟨E,J,sl,O,U,⟨f,C⟩,(mem _ (word_exact (by omega : P.cell n<2^b)).le).trans digit,
    lo,prepared ha O U (J.one false).labels C mark pins cut cur cap E.array E.fit⟩

end WMI.PivotCache.Rebase.Register
