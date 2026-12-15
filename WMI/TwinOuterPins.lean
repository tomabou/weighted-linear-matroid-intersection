import WMI.TwinDualPlace

/-! Actual spill for the three live outer registers. The existing
counter cell p holds r190, preserving the original Counter ABI. The
two words p−2,p−1 are below every journal/mask/rack write, past both
reverse leases. No register in the inner numerical engine is reserved. -/
namespace WMI.PivotCache.Twin.OuterPins
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {b n j p : ℕ} {s t v : State b}

def saveTail : List Op :=
  [.store 90 190,.alu .sub 90 90 89,.store 90 192,.alu .sub 90 90 89,.store 90 191]

def loadTail : List Op :=
  [.load 190 90,.alu .sub 90 90 89,.load 192 90,.alu .sub 90 90 89,.load 191 90]

def save (j : ℕ) := Cmd.seq (block (Bank.position j)) (block saveTail)
def restore (j : ℕ) := Cmd.seq (block (Bank.position j)) (block loadTail)
def wrap (j : ℕ) (cmd : Cmd) : Cmd := .seq (save j) (.seq cmd (restore j))

def Image (s t : State b) (p : ℕ) : Prop :=
  t.mem (word b p)=s.reg 190 ∧ t.mem (word b (p-2))=s.reg 191 ∧
    t.mem (word b (p-1))=s.reg 192

def Frame (s t : State b) (p : ℕ) : Prop :=
  ∀ a : Word b, (a.val<p-2 ∨ p<a.val) → t.mem a=s.mem a

def Control (z : Reg) : Prop := z≠89 ∧ z≠90 ∧ z≠185 ∧ z≠203
def Kept (s t : State b) : Prop := t.reg 190=s.reg 190 ∧ t.reg 191=s.reg 191 ∧ t.reg 192=s.reg 192

theorem Image.move (H : Image s t p)
    (keep : ∀ a : Word b, p-2≤a.val → a.val≤p → v.mem a=t.mem a)
    (hf : p<2^b) : Image s v p := by
  refine ⟨?_,?_,?_⟩
  · rw [keep _ (by rw [word_exact hf];omega) (word_exact hf).le];exact H.1
  · have he : p-2<2^b := by omega
    rw [keep _ (word_exact he).ge (by rw [word_exact he];omega)];exact H.2.1
  · have he : p-1<2^b := by omega
    rw [keep _ (by rw [word_exact he];omega) (by rw [word_exact he];omega)];exact H.2.2

theorem Image.counter (H : Image s t (Bank.ptr j n)) :
    Spill.Parked t j n (s.reg 190) := H.1

private theorem tail_addresses (B : Bank.At s p) (hp : 2≤p) (hf : p<2^b) :
    Bin.eval .sub (s.reg 90) (s.reg 89)=word b (p-1) ∧
      Bin.eval .sub (Bin.eval .sub (s.reg 90) (s.reg 89)) (s.reg 89)=word b (p-2) := by
  rw [B.1,B.2,wSub hf (by omega),wSub (by omega : p-1<2^b) (by omega)]
  rw [show p-1-1=p-2 by omega]
  exact ⟨rfl,rfl⟩

private theorem pair_ne (hp : 2≤p) (hf : p<2^b) :
    word b (p-2)≠word b (p-1) ∧ word b (p-2)≠word b p ∧ word b (p-1)≠word b p := by
  have gap (x y : ℕ) (hx : x<y) (hy : y≤p) : word b x≠word b y := by
    intro E
    have z := congrArg Fin.val E
    rw [word_exact (by omega),word_exact (by omega)] at z
    omega
  exact ⟨gap _ _ (by omega) (by omega),gap _ _ (by omega) (by omega),gap _ _ (by omega) (by omega)⟩

theorem save_exec (hd : Bank.Header s n) (hp : 2≤Bank.ptr j n) (hf : Bank.ptr j n<2^b) :
    ∃ t, Exec (save j) s (j+11) t ∧ Image s t (Bank.ptr j n) ∧ Frame s t (Bank.ptr j n) ∧
      (∀ z, Control z → t.reg z=s.reg z) := by
  let p := Bank.ptr j n
  let u := execute (Bank.position j) s
  obtain ⟨A,um,reg⟩ := Bank.position_exec j hd
  obtain ⟨p₁,p₂⟩ := tail_addresses A hp hf
  let t := execute saveTail u
  have H : t.mem=((u.write (word b p) (u.reg 190)).write (word b (p-1)) (u.reg 192)
    |>.write (word b (p-2)) (u.reg 191)).mem := by
    change ((u.write (u.reg 90) (u.reg 190)).write
      (Bin.eval .sub (u.reg 90) (u.reg 89)) (u.reg 192)
      |>.write (Bin.eval .sub (Bin.eval .sub (u.reg 90) (u.reg 89)) (u.reg 89)) (u.reg 191)).mem=_
    rw [p₂,p₁,A.2]
  have pp : 2≤p := hp
  have pf : p<2^b := hf
  obtain ⟨a,c,d⟩ := pair_ne pp pf
  refine ⟨t,?_,?_,?_,?_⟩
  · rw [show j+11=(Bank.position j).length+saveTail.length by rw [Spill.position_length];rfl]
    exact .seq (block_exec _ _) (block_exec _ _)
  · refine ⟨?_,?_,?_⟩
    · rw [H,State.write_ne _ _ c.symm,State.write_ne _ _ d.symm,State.write_eq]
      exact reg 190 (by decide) (by decide) (by decide) (by decide)
    · rw [H,State.write_eq]
      exact reg 191 (by decide) (by decide) (by decide) (by decide)
    · rw [H,State.write_ne _ _ a.symm,State.write_eq]
      exact reg 192 (by decide) (by decide) (by decide) (by decide)
  · intro z hz
    have ne (x : ℕ) (h₁ : p-2≤x) (h₂ : x≤p) : z≠word b x := by
      intro h
      rw [h,word_exact (by omega)] at hz
      omega
    rw [H,State.write_ne _ _ (ne _ (by omega) (by omega)),
      State.write_ne _ _ (ne _ (by omega) (by omega)),State.write_ne _ _ (ne _ (by omega) (by omega)),um]
  · intro z hz
    unfold Control at hz
    have hreg : t.reg z=u.reg z := Rows.saved (block_exec saveTail u) z (by
      simp [saveTail,block,Rows.saves,Rows.silent,hz.2.1])
    exact hreg.trans (reg z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2)

theorem restore_exec (hd : Bank.Header t n) (hp : 2≤Bank.ptr j n) (hf : Bank.ptr j n<2^b)
    (H : Image s t (Bank.ptr j n)) :
    ∃ v, Exec (restore j) t (j+11) v ∧ Kept s v ∧ v.mem=t.mem ∧
      ∀ z, Control z → z≠190 → z≠191 → z≠192 → v.reg z=t.reg z := by
  let u := execute (Bank.position j) t
  obtain ⟨A,um,reg⟩ := Bank.position_exec j hd
  obtain ⟨p₁,p₂⟩ := tail_addresses A hp hf
  let v := execute loadTail u
  refine ⟨v,?_,⟨?_,?_,?_⟩,um,?_⟩
  · rw [show j+11=(Bank.position j).length+loadTail.length by rw [Spill.position_length];rfl]
    exact .seq (block_exec _ _) (block_exec _ _)
  · change u.mem (u.reg 90)=_
    rw [A.2,um];exact H.1
  · change u.mem (Bin.eval .sub (Bin.eval .sub (u.reg 90) (u.reg 89)) (u.reg 89))=_
    rw [p₂,um];exact H.2.1
  · change u.mem (Bin.eval .sub (u.reg 90) (u.reg 89))=_
    rw [p₁,um];exact H.2.2
  · intro z hz h₀ h₁ h₂
    unfold Control at hz
    have hreg : v.reg z=u.reg z := Rows.saved (block_exec loadTail u) z (by
      simp [loadTail,block,Rows.saves,Rows.silent,h₀,h₁,h₂,hz.2.1])
    exact hreg.trans (reg z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2)

/-- Run any ready native phase between the fixed charged wrappers.
Its contract needs only the unchanged dimension header at return and the
three physically parked words, not any of the original live registers. -/
theorem wrap_exec (hd : Bank.Header s n) (hp : 2≤Bank.ptr j n) (hf : Bank.ptr j n<2^b)
    {cmd : Cmd} {k : ℕ}
    (body : ∀ u, Image s u (Bank.ptr j n) → Frame s u (Bank.ptr j n) →
      (∀ z, Control z → u.reg z=s.reg z) →
      ∃ t, Exec cmd u k t ∧ Bank.Header t n ∧
        (∀ a : Word b, Bank.ptr j n-2≤a.val → a.val≤Bank.ptr j n → t.mem a=u.mem a)) :
    ∃ t, Exec (wrap j cmd) s (2*j+22+k) t ∧ Kept s t := by
  obtain ⟨u,hu,U,Fu,Ru⟩ := save_exec hd hp hf
  obtain ⟨t,ht,T,M⟩ := body u U Fu Ru
  obtain ⟨v,hv,V,_,_⟩ := restore_exec T hp hf (U.move M hf)
  rw [show 2*j+22+k=(j+11)+(k+(j+11)) by omega]
  exact ⟨v,.seq hu (.seq ht hv),V⟩


section Period
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.Cost.Trace
open WMI.PivotCache.TwinDual
variable {F : Type} [Field F] [DecidableEq F] {q r n H g h d i : ℕ}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {Z : TwinDual.Layout r n}
  {raw : WMI.Contract.Problem F r n} {M : Match raw d (i+1)} {u : Solver.Phase M}
  {probe : Cmd}

/-- The real Period's retained frame covers all three parked words.
No inner callback register-preservation premise is introduced. -/
theorem retained_words {D : Journal.Delivery (n:=n) P probe s u}
    (R : Retained D Z H t) (A : Reserved D Z H)
    (gap : stop Z q H+2≤P.cell n) :
    ∀ a : Word b, P.cell n-2≤a.val → a.val≤P.cell n → t.mem a=s.mem a := by
  intro z lo hi
  have h := A.marks
  unfold maskStart at h
  exact R.2 z (by omega) (by omega) (.inl hi) (.inl (by unfold maskStart;omega))

theorem after_period {D : Journal.Delivery (n:=n) P probe s u}
    {orig : State b} (I : Image orig s (P.cell n))
    (D' : Retained D Z H t) (R : Reserved D Z H)
    (gap : stop Z q H+2≤P.cell n) (f : P.cell n<2^b) :
    Image orig t (P.cell n) :=
  I.move (retained_words D' R gap) f

end Period
end WMI.PivotCache.Twin.OuterPins
