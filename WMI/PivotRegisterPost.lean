import WMI.PivotRegisterReport

/-! Physical export and restoration of all three parked outer registers,
including the zero-digit case. No logical state substitution for r190. -/

namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
open WMI.GX WMI.GX.Net.Priority
variable {F : Type} [Field F] {b q r n g h d i k y H : ℕ} {s t v orig : State b}
  {e : F ≃ Fin q} {hb : 2^H ≤ b} {η : ℝ} {P : Engines e η g h}
  {A : Problem F r n} {B : Book F r n} {m : Match A d i}

theorem fields (h₀ : t.mem (word b 0)=word b r) (h₁ : Bank.Header t n)
    (digit : (t.reg 190).val=i) (hr : 0<r) (fit : SlotsInit.stop r n < 2^b)
    (hb' : 1<b) (info : Scalar s m) (num : Room b i m)
    (M : Export.Result v m)
    (first : ∀ z : Word b, Export.protectedWord r n z.val → v.mem z=s.mem z)
    (second : Lower v t r n) : Outer.Posted t i m := by
  have hf : limit r n < 2^b := (Nat.le_add_right _ _).trans_lt fit
  have space := (Seed.space hr hf).1
  have hi : Slots.base r n + 10*r ≤ limit r n := by unfold limit Seed.second Seed.first;omega
  have slice (j : ℕ) (hj : j<Slots.base r n+10*r) : t.mem (word b j)=v.mem (word b j) :=
    second _ (by rw [word_exact (hj.trans space)];omega)
  have copied (j : ℕ) (hj : j<Slots.base r n+10*r) (h : Export.protectedWord r n j) :
      t.mem (word b j)=s.mem (word b j) :=
    (slice _ hj).trans (first _ (by rw [word_exact (hj.trans space)];exact h))
  have l (j : Fin r) : Transfer.pl t r n j.val = Prepare.idx (m.b j) := by
    unfold Transfer.pl
    rw [slice _ (by unfold Transfer.lpos;omega)]
    exact M.left j
  cases i with
  | zero => exact ⟨h₀,h₁,space,l⟩
  | succ i =>
    obtain ⟨bit,wt,left,right⟩ := num
    have hx := WMI.Cost.Counter.step (s:=t) (i:=i) digit
    change Link.Resident _ _
    refine ⟨h₀,h₁,hx.2.1,hb',bit,space,?_,?_,?_,?_,?_,l,?_,wt,left,right⟩
    · intro j
      have := Link.label_lt j
      change (t.mem _).val=_
      rw [copied _ (by simp only [First.layout,Slots.base];omega)
        (by simp only [Export.protectedWord,First.layout,Slots.base];omega)]
      exact info.obj j
    · intro j
      have := Link.label_lt j
      change t.mem _=_
      rw [copied _ (by simp only [First.layout,Slots.base];omega)
        (by simp only [Export.protectedWord,First.layout,Slots.base];omega)]
      exact info.wt j
    · intro j
      have := Link.label_lt j
      change t.mem _=_
      rw [slice _ (by simp only [First.layout,Slots.base];omega)]
      exact M.bits j
    · intro j
      have := Link.label_lt j
      change t.mem _=_
      rw [copied _ (by simp only [First.layout,Slots.base];omega)
        (by simp only [Export.protectedWord,First.layout,Slots.base];omega)]
      exact info.lp j
    · intro j
      have := Link.label_lt j
      change t.mem _=_
      rw [copied _ (by simp only [First.layout,Slots.base];omega)
        (by simp only [Export.protectedWord,First.layout,Slots.base];omega)]
      exact info.rp j
    · intro j
      change Transfer.pr t r n j.val=_
      unfold Transfer.pr
      rw [slice _ (by unfold Transfer.rpos;omega)]
      exact M.right j


open WMI.PivotCache.Twin.OuterPins
variable {old : Match A d (i+1)} {rd : Round old} {perm : Shift r n}

def postlude (P : Engines e η g h) :=
  Cmd.seq Export.program (Twin.OuterPins.restore P.reserve)

def fee (P : Engines e η g h) (r n : ℕ) := Export.ticks r n+(P.reserve+11)

theorem Result.postlude (U : Result P orig hb B perm s rd)
    (counter : (orig.reg 190).val=i) (bfit : 1<b) (fit : P.cell n < 2^b) :
    ∃ t, Exec (Register.postlude P) s (fee P r n) t ∧
      Kept orig t ∧ Outer.Posted t i rd.finish ∧
      ∀ z : Word b, Export.protectedWord r n z.val → t.mem z=s.mem z := by
  obtain ⟨z,full,post,_⟩ := U.exit
  have R := post.packed.room
  have hs := (R.keylow.trans (Nat.le_add_right _ 4)).trans
    (R.keyhigh.trans ((R.bankOrder false).trans (R.bankStop false)))
  have hi : SlotsInit.stop r n+2≤P.cell n :=
    (Nat.add_le_add_right hs 2).trans post.gap
  have sf : SlotsInit.stop r n<2^b := by omega
  have endLow : Slots.base r n+10*r≤SlotsInit.stop r n := by
    unfold SlotsInit.stop Seed.limit Seed.second Seed.first;omega
  obtain ⟨v,make,exported,keep,_⟩ := Export.Physical.report post.packed.rows
    post.packed.cols (fun x => (post.packed.one x).labels) U.maps sf
  have pins : Twin.OuterPins.Image orig v (P.cell n) :=
    post.pins.move (fun j lo _ => keep j (.inr (.inr (by omega)))) fit
  have low (j : ℕ) (hj : j≤1) : v.mem (word b j)=s.mem (word b j) := by
    have lo : 1<(First.layout r n).flag := by
      simp only [First.layout,WMI.Cold.scratch,WMI.Cold.right,WMI.Cold.left];omega
    exact keep _ (.inl ((Nat.mod_le _ _).trans_lt (hj.trans_lt lo)))
  have vh : Bank.Header v n := (low _ (by decide)).trans post.packed.cols
  obtain ⟨t,restore,kept,mem,_⟩ :=
    restore_exec (j:=P.reserve) vh (by change 2≤P.cell n;omega) fit pins
  refine ⟨t,.seq make restore,kept,?_,fun j hj => by rw [mem];exact keep j hj⟩
  apply fields (v:=v) (s:=s) _ _ _ R.old.pos sf bfit U.scalar U.space exported keep
  · intro a _;rw [mem]
  · rw [mem,low _ (by decide)];exact post.packed.rows
  · unfold Bank.Header;rw [mem];exact vh
  · rw [kept.1];exact counter

end WMI.PivotCache.Rebase.Register
