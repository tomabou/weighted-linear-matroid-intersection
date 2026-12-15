import WMI.PivotAxisRaw
import WMI.PivotResidentFee

/-! # Cold start for dyadic mirror banks, with no assumed packing. -/
namespace WMI.PivotCache.Rebase.Register.Packet
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
variable {F : Type} [Field F] {b q r n g h d i k y H Q : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hb : 2^H ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {B : Book F r n} {m : Match a d i}


open WMI.PivotCache.TwinDual (bankTop bankEnd)
set_option maxHeartbeats 1000000


def ident (r n : ℕ) : Shift r n := fun _ => Equiv.refl _
abbrev coords (P : Engines e η g h) (r n H : ℕ) := TwinDual.PlaceFixed.layout P r n H (ident r n)
abbrev Place (P : Engines e η g h) (r n H b : ℕ) :=
  TwinDual.Room P (coords P r n H) H b

/-- The canonical order just before writing its permanent inverse map. -/
structure Base (P : Engines e η g h) (B : Book F r n) (s : State b) (hb : 2^H≤b) : Prop where
  addr : Place P r n H b
  rows : s.mem (word b 0)=word b r
  cols : Header s n
  live : ∀ x, Suspended e (B.cache x) s (Nat.two_pow_pos H) hb (side g h x) n
  image : ∀ x, Labels.Image s (SlotsInit.index x r n) (SlotsInit.inv x r n) (B.layout x).labels
  current : ∀ x, (B.cache x).eval=(B.layout x).A

theorem gap (M : Place P r n H b) :
    top (raw g n) q r (cols r n) (2^H) ≤ ptr h n :=
  (Nat.le_add_right _ _).trans M.nativeGap
theorem beam (M : Place P r n H b) (hL : 2^H≤n+2) (x : Bool) :
    bankTop q r n H g h x+4 ≤ P.cell n :=
  (Nat.add_le_add_right ((Nat.le_add_right _ _).trans (M.bankStop x)) 4).trans
    (TwinDual.PlaceFixed.stops_before_spill P M.old hL (ident r n))

def bootCode (e : F ≃ Fin q) (g h Q : ℕ) :=
  Cmd.seq (Seed.code e) (.seq (Bank.Packet.code e false g Q)
    (.seq (Bank.Packet.code e true h Q) SlotsInit.both))

def setupRate (q g h Q : ℕ) := 258+bill q g+bill q h+2*(55+3*(Q+4))

def Depth (e : F ≃ Fin q) (g n b : ℕ) := ∃ cw, Bank.Packet.Prepared e g cw ∧ wordBits cw n ≤ b

theorem warmup (ha : a.admissible d) (R : Boot.Raw s e a d)
    (left : Depth e g n b) (right : Depth e h n b)
    (MR : Place P r n H b) (hb : 2^H ≤ b) (hL : 2^H≤n+2)
    (fit : P.cell n < 2^b) (power : r^(3*(Q+4))<2^b) (ph : H=depth r n Q) :
    ∃ t k, Exec (bootCode e g h Q) s k t ∧ k ≤ setupRate q g h Q*(r*n) ∧
      Base P (book (Trace.start ha)) t hb ∧
      ∀ a : Word b, a.val < first r n ∨ P.cell n-2 ≤ a.val → t.mem a=s.mem a := by
  obtain ⟨_,L,h₀⟩ := left
  obtain ⟨_,U,h₁⟩ := right
  have hr := ha.1
  have hn := ha.2.1
  have sp := MR.old
  have l₀ : top (raw g n) q r (cols r n) (2^H)+4 ≤ P.cell n := beam MR hL false
  have l₁ : top (raw h n) q r (cols r n) (2^H)+4 ≤ P.cell n := beam MR hL true
  have limit' := TwinDual.PlaceFixed.stops_before_spill P sp hL (ident r n)
  have entry : SlotsInit.stop r n ≤ TwinDual.stop (TwinDual.PlaceFixed.layout P r n H (ident r n)) q H := MR.slots_low
  have gap' := gap MR
  have hs := P.arrays sp
  have high := (P.region 0 sp).1
  have stop := hs.trans_lt (high.trans_lt fit)
  have le : limit r n ≤ SlotsInit.stop r n := Nat.le_add_right _ _
  have hf := le.trans_lt stop
  have lo : first r n ≤ limit r n := by unfold limit second;omega
  have off₀ := below hr hn sp.left
  have off₁ := below hr hn sp.right
  obtain ⟨w,k,ht,hk,_,M⟩ := Seed.execution ha R hf MR.qfit.le
  obtain ⟨x,hx,fx,A⟩ := L ha false w hb power ph h₀ hf M.valid (M.complete false)
  obtain ⟨R',N⟩ := Pair_frame M (fun a ha => fx a (Or.inl (ha.trans_le off₀))) hf
  obtain ⟨y,hy,fy,C⟩ := U ha true x hb power ph h₁ hf R' (N true)
  have A' := A.frame (t:=y) (fun a _ ha => fy a (Or.inl (ha.trans_le gap')))
  obtain ⟨R'',N'⟩ := Pair_frame M (fun a ha =>
    (fy a (Or.inl (ha.trans_le off₁))).trans (fx a (Or.inl (ha.trans_le off₀)))) hf
  have H₀ : y.mem (word b 0)=word b r := by
    have hn : 0 < Cold.scratch r n := by unfold Cold.scratch Cold.right Cold.left;omega
    have hp := (Seed.space hr hf).2.2.2
    rw [R''.frame _ (by rw [word_exact (by omega)];exact hn)]
    simp only [Contract.initial,State.start,word_exact (by omega : 0 < 2^b),(Cold.header e a).1]
    rfl
  obtain ⟨t,j,hj,cj,fr,lab⟩ := Tags.maps (s:=y) ⟨H₀,header R'' (Seed.space hr hf).2.2.2⟩ hr hn stop
  refine ⟨t,_,.seq ht (.seq hx (.seq hy hj)),?_,?_,?_⟩
  · have cL := Bank.Packet.cost_le q g H hr hn
    have cR := Bank.Packet.cost_le q h H hr hn
    have htick := SortedStep.height_fee Q (hr.trans_le hn)
    have q0 : 1≤n := hr.trans_le hn
    have bump : 2*(55+3*(Q+4))*n≤2*(55+3*(Q+4))*(r*n) :=
      Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_right n hr)
    unfold setupRate Bank.Packet.ticks
    unfold Bank.Packet.cost at cL cR
    linarith only [htick,q0,bump,cL,cR,hk,cj]
  · rw [← cold_book]
    have hbo := sp.header
    have top₀ : SlotsInit.stop r n≤ptr g n := sp.low false
    have top₁ : SlotsInit.stop r n≤ptr h n := sp.low true
    refine ⟨MR, (fr _ (.inl (by rw [word_exact (by omega)];omega))).trans H₀,
      (fr _ (.inl (by rw [word_exact (by omega)];omega))).trans
        (header R'' (Seed.space hr hf).2.2.2),?_,lab,SlotsInit.initial_eval ha⟩
    intro i
    cases i
    · exact A'.frame (fun x lo _ => fr x (.inr (top₀.trans lo)))
    · exact C.frame (fun x lo _ => fr x (.inr (top₁.trans lo)))
  · intro z hz
    rcases hz with hlt | hgt
    · have hh := hlt.trans_le lo
      rw [fr _ (Or.inl hh),fy _ (Or.inl (hh.trans_le off₁)),fx _ (Or.inl (hh.trans_le off₀))]
      exact M.frame z (Or.inl hlt)
    · rw [fr _ (Or.inr (by omega)),fy _ (Or.inr (by omega)),fx _ (Or.inr (by omega))]
      exact M.frame z (Or.inr (by omega))

end WMI.PivotCache.Rebase.Register.Packet
