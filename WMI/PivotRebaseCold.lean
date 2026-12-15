import WMI.PivotRebaseReport

/-!
# Initializing the numerical banks after the first scalar Double

Do not rerun the scalar boot program inside the digit loop. Initialize
only the two numerical banks and their slot maps. By construction the
tape below the scalar dictionary scratch and the whole high area
(including the parked digit counter) are unchanged.
-/
namespace WMI.PivotCache.Rebase
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
variable {F : Type} [Field F] {b q r n g h d i k y : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {B : Book F r n} {m : Match a d i}

def bootCode (e : F ≃ Fin q) (g h : ℕ) :=
  Cmd.seq (Seed.code e) (.seq (materialize e false g)
    (.seq (materialize e true h) SlotsInit.both))

def setupRate (q g h : ℕ) := 258+bill q g+bill q h

def Depth (e : F ≃ Fin q) (g n b : ℕ) := ∃ cw, Prepared e g cw ∧ wordBits cw n ≤ b

theorem cold_book (ha : a.admissible d) : firstBook ha = book (Trace.start ha) := by
  change Book.mk _ _ = Book.mk _ _
  congr 1
  · funext x;cases x <;> rfl
  · funext x;cases x <;> rfl

theorem warmup (ha : a.admissible d) (R : Boot.Raw s e a d)
    (left : Depth e g n b) (right : Depth e h n b)
    (hb : logUnit n ≤ b) (fit : P.cell n < 2^b) (hq : q ≤ 2^b) :
    ∃ t k, Exec (bootCode e g h) s k t ∧ k ≤ setupRate q g h*(r*n) ∧
      Present e (book (Trace.start ha)) t hb g h ∧
      ∀ a : Word b, a.val < first r n ∨ P.stop r n ≤ a.val → t.mem a=s.mem a := by
  obtain ⟨_,L,h₀⟩ := left
  obtain ⟨_,U,h₁⟩ := right
  have hr := ha.1
  have hn := ha.2.1
  have sp := P.space hr hn
  have hs := P.arrays sp
  have high := (P.region 0 sp).1
  have stop := hs.trans_lt (high.trans_lt fit)
  have le : limit r n ≤ SlotsInit.stop r n := Nat.le_add_right _ _
  have hf := le.trans_lt stop
  have lo : first r n ≤ limit r n := by unfold limit second;omega
  have off₀ := below hr hn sp.left
  have off₁ := below hr hn sp.right
  obtain ⟨w,k,ht,hk,_,M⟩ := Seed.execution ha R hf hq
  obtain ⟨x,hx,fx,A⟩ := L ha false w hb h₀ hf M.valid (M.complete false)
  obtain ⟨R',N⟩ := Pair_frame M (fun a ha => fx a (Or.inl (ha.trans_le off₀))) hf
  obtain ⟨y,hy,fy,C⟩ := U ha true x hb h₁ hf R' (N true)
  have A' := A.frame (t:=y) (fun a _ ha => fy a (Or.inl (ha.trans_le sp.gap)))
  obtain ⟨R'',N'⟩ := Pair_frame M (fun a ha =>
    (fy a (Or.inl (ha.trans_le off₁))).trans (fx a (Or.inl (ha.trans_le off₀)))) hf
  have D : Dual e ha y hb g h :=
    ⟨Boot.image ha R'' (Seed.space hr hf).2.2.2 hq,A',C,N'⟩
  have H₀ : y.mem (word b 0)=word b r := by
    have hn : 0 < Cold.scratch r n := by unfold Cold.scratch Cold.right Cold.left;omega
    have hp := (Seed.space hr hf).2.2.2
    rw [R''.frame _ (by rw [word_exact (by omega)];exact hn)]
    simp only [Contract.initial,State.start,word_exact (by omega : 0 < 2^b),(Cold.header e a).1]
    rfl
  obtain ⟨t,j,hj,cj,fr,lab⟩ := Tags.maps (s:=y) ⟨H₀,header R'' (Seed.space hr hf).2.2.2⟩ hr hn stop
  have O : SlotsInit.Open e ha t hb g h :=
    ⟨SlotsInit.preserve D sp.left sp.right stop hq fr,lab⟩
  refine ⟨t,_,.seq ht (.seq hx (.seq hy hj)),?_,?_,?_⟩
  · have cL := cost_le q g hr hn
    have cR := cost_le q h hr hn
    unfold setupRate
    rw [Nat.add_mul,Nat.add_mul]
    omega
  · rw [← cold_book]
    exact Twin.cold O sp
  · intro z hz
    rcases hz with hlt | hgt
    · have hh := hlt.trans_le lo
      rw [fr _ (Or.inl hh),fy _ (Or.inl (hh.trans_le off₁)),fx _ (Or.inl (hh.trans_le off₀))]
      exact M.frame z (Or.inl hlt)
    · rw [fr _ (Or.inr (hs.trans hgt)),fy _ (Or.inr ((P.priority sp true).trans hgt)),
        fx _ (Or.inr ((P.priority sp false).trans hgt))]
      exact M.frame z (Or.inr (le.trans (hs.trans hgt)))

end WMI.PivotCache.Rebase
