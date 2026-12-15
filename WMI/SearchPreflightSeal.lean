import WMI.SearchDynamicEpilogue
import WMI.SearchClinicPhase

/-! Sealing a widened trial lease does not reload or modify the directory,
the archived epoch, or the installed numerical tapes. -/
namespace WMI.Search.Build.Rebase.DynamicLayout
open WMI.RAM WMI.Search.Cut WMI.Search.Trials WMI.Search.Nested.Dispatch
open WMI.PivotCache.Seed WMI.GX.Net.Lane WMI.Search.Build.Band
variable {b r n a g h p : ℕ} {s t : State b} {J : Trials.Job} {seeds : List Seed}

theorem archive_below (data : Archive J s p seeds) (fit : J.base < 2^b)
    (keep : ∀ z : Word b, z.val < J.base → t.mem z=s.mem z)
    (pin : t.reg 165=s.reg 165) : Archive J t p seeds := by
  have last := data.endAt
  have same (j : ℕ) (hj : j < J.base) : t.mem (word b j)=s.mem (word b j) :=
    keep _ (by rw [word_exact (by omega)];exact hj)
  refine ⟨⟨pin.trans data.header.ptr,(same _ (by omega)).trans data.header.size,
    (same _ (by omega)).trans data.header.count,(same _ (by omega)).trans data.header.top⟩,
    (same _ (by omega)).trans data.pos,(same _ (by omega)).trans data.count,?_,data.room,last⟩
  exact seed_low data.packed (a:=J.base) (by have := data.room;omega) fit keep

theorem carry_mem {α j : ℕ} (fr : Zone Trials.shield (Clinic.beginSlots (entry b r n a g h) r n) α s t)
    (hj : j<Clinic.beginSlots (entry b r n a g h) r n) :
    t.mem (word b j)=s.mem (word b j) := fr.mem _ (.inl (lt_of_le_of_lt (show (word b j).val ≤ j from Nat.mod_le _ _) hj))

theorem keep_dir (keys : ℕ→ℕ) (twins : ℕ→ℕ→Dual.Twin b) (hr : 0<r)
    (fr : Zone Trials.shield (Clinic.beginSlots (entry b r n a g h) r n)
      ((physical r (Keys r n) (Window b r n) g (a+5) keys twins).pc (a+5) h) s t)
    (dir : let G := (physical r (Keys r n) (Window b r n) g (a+5) keys twins).mobile (a+5) h
      ∀ i < 2^G.height, s.mem (word b (G.geometry+2*i))=word b (G.cut i) ∧
      s.mem (word b (G.geometry+2*i+1))=word b (G.twin i).addr) :
    let G := (physical r (Keys r n) (Window b r n) g (a+5) keys twins).mobile (a+5) h
    ∀ i < 2^G.height, t.mem (word b (G.geometry+2*i))=word b (G.cut i) ∧
      t.mem (word b (G.geometry+2*i+1))=word b (G.twin i).addr := by
  intro G i hi
  have bound : i<Cuts.total r := hi
  have small := Cuts.small hr
  have geom : G.geometry=entry b r n a g h := rfl
  have low : G.geometry+2*i+1<Clinic.beginSlots (entry b r n a g h) r n := by
    rw [geom]
    unfold Clinic.beginSlots Clinic.off cols
    omega
  obtain ⟨A,B⟩ := dir i hi
  exact ⟨(carry_mem fr (by omega)).trans A,(carry_mem fr low).trans B⟩


/-- Attach the final fixed register-write block to an actual panel pass.
The supplied panel invariant is transported to the interpreter's initial
state without reading or repricing any panel. -/
theorem seal_exec (keys : ℕ→ℕ) (twins : ℕ→ℕ→Dual.Twin b)
    {middle : Cmd} {k : ℕ} {caps : Bool→ℕ} {Plan : State b→Prop}
    (go : Exec middle s k t)
    (pins : Anchor s r n a g h) (arc : Archive J s p seeds)
    (aj : J.header=a) (place : J.base=a+5)
    (rows : s.mem (word b 0)=word b r) (columns : s.mem (word b 1)=word b n)
    (bounds : Limits b r n a g h) (hr : 0<r)
    (cap₀ : s.reg 90=word b (caps false)) (cap₁ : s.reg 91=word b (caps true))
    (capFit : ∀ i, caps i<2^b)
    (dir : let G := (physical r (Keys r n) (Window b r n) g (a+5) keys twins).mobile (a+5) h
      ∀ i < 2^G.height, s.mem (word b (G.geometry+2*i))=word b (G.cut i) ∧
      s.mem (word b (G.geometry+2*i+1))=word b (G.twin i).addr)
    (fr : Zone Trials.shield (Clinic.beginSlots (entry b r n a g h) r n)
      ((physical r (Keys r n) (Window b r n) g (a+5) keys twins).pc (a+5) h) s t)
    (saved : ∀ i : Reg, i=36 ∨ i=37 ∨ i=39 ∨ i=140 ∨ i=155 ∨ i=158 ∨ i=90 ∨ i=91 →
      t.reg i=s.reg i)
    (plan : ∀ v, (∀ z : Word b, z.val<((physical r (Keys r n) (Window b r n) g (a+5) keys twins).pc (a+5) h) →
      v.mem z=t.mem z) → (∀ i, Trials.shield i → v.reg i=t.reg i) → Plan v) :
    let D := physical r (Keys r n) (Window b r n) g (a+5) keys twins
    let G := D.mobile (a+5) h
    ∃ v, Exec (.seq middle epilogue) s (k+28) v ∧
      Zone Trials.shield (entry b r n a g h) (D.pc (a+5) h) s v ∧
      Source G v (D.start (a+5) h) (D.pc (a+5) h) ∧
      Initial v p (D.pc (a+5) h) seeds caps ∧ Plan v := by
  intro D G
  have start : a+5≤entry b r n a g h := Nat.le_add_right _ _
  have begin : entry b r n a g h≤Clinic.beginSlots (entry b r n a g h) r n :=
    Nat.le_add_right _ _
  have fit : J.base<2^b := by
    rw [place]
    exact start.trans_lt ((Nat.le_add_right _ _).trans_lt bounds.limit)
  have preserved : Archive J t p seeds := archive_below arc fit
    (fun z hz => fr.mem z (.inl (by omega)))
    (fr.keep 165 (by decide) (by unfold Trials.shield;decide))
  have keep₀ : t.mem (word b 0)=word b r := (carry_mem fr (by omega)).trans rows
  have keep₁ : t.mem (word b 1)=word b n := (carry_mem fr (by omega)).trans columns
  have pin := pins.keep (fun i hi => saved i (by rcases hi with h|h|h|h|h|h <;> subst i <;> decide))
  obtain ⟨v,E,M,R,S,I⟩ := finish_exec keys twins pin preserved aj keep₀ keep₁ bounds place
    ((saved 90 (by decide)).trans cap₀) ((saved 91 (by decide)).trans cap₁) capFit (keep_dir keys twins hr fr dir)
  exact ⟨v,.seq go E,⟨fun z hz => (congrFun M z).trans ((fr.widen begin le_rfl).mem z hz),
    fun i hi sh => (R i sh).trans (fr.keep i hi sh)⟩,S,I,plan v (fun z _ => congrFun M z) R⟩

end WMI.Search.Build.Rebase.DynamicLayout

