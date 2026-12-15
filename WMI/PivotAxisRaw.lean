import WMI.PivotMaterialize
import WMI.PivotRegisterHeight

/-! # Reading each initial dictionary at the actual numerical packet width

Two lengths are distinct: b is the finite machine width, and 2^H is the
number of lanes. Each initial row-major dictionary is used once. -/
namespace WMI.PivotCache.Bank.Packet
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed

variable {F : Type} [Field F] {b q r n d g : ℕ} {a : Problem F r n}
  {s t : State b} {e : F ≃ Fin q} {ha : a.admissible d}


open WMI.PivotCache.Rebase.Register
variable {Q H : ℕ}
set_option maxHeartbeats 1800000

def cost (q r n g H : ℕ) := setupCost n g + (Mirror.ticks q r (cols r n) (2^H)+(g+32))

theorem cost_le (q g H : ℕ) (hr : 0 < r) (hn : r ≤ n) : cost q r n g H ≤ bill q g*(r*n) := by
  have hl := Nat.log2_le_self (n+2)
  have hp := hr.trans_le hn
  have hh : n ≤ r*n := by simpa using Nat.mul_le_mul_right n hr
  have h₀ : r*cols r n ≤ 3*(r*n) := by
    rw [show 3*(r*n) = r*(3*n) by ring]
    exact Nat.mul_le_mul_left _ (by unfold cols;omega)
  have h₁ := (Nat.le_succ _).trans (Mirror.charge (lanes:=2^H) q hr
      (by unfold cols;omega : 0 < cols r n) (Nat.two_pow_pos H : 0 < 2^H))
  have h₂ := h₁.trans (Nat.mul_le_mul_left _ h₀)
  have h₃ := Nat.mul_le_mul_left (79+2*g) (Nat.mul_pos hr hp)
  rw [Nat.mul_one] at h₃
  rw [bill,show 83+2*g+3*(72+20*q+4*FieldInit.span q) =
    (79+2*g)+4+(72+20*q+4*FieldInit.span q)*3 by ring,
    Nat.add_mul,Nat.add_mul (79+2*g), Nat.mul_assoc (72+20*q+4*FieldInit.span q)]
  unfold cost setupCost
  omega


private theorem app (j : Reg) (xs ys : List Op) :
    Rows.saves j (block (xs++ys))=(Rows.saves j (block xs) && Rows.saves j (block ys)) := by
  induction xs with
  | nil => rfl
  | cons a as ih=>simp [block,Rows.saves,ih,Bool.and_assoc]

private theorem power (g : ℕ) (x : Reg) (k : x≠185) : Rows.saves x (block (AspectGate.power g))=true := by
  induction g with
  | zero => simp [AspectGate.power,block,Rows.saves,Rows.silent,k]
  | succ g ih => simp [AspectGate.power,app,ih,block,Rows.saves,Rows.silent,k]

theorem saves (Q : ℕ) (x : Reg) (j : x=11 ∨ x=12 ∨ x=13 ∨ x=15) :
    Rows.saves x (Height.code Q) = true := by
  rcases j with rfl|rfl|rfl|rfl <;>
    simp [Height.code,Height.headers,Height.prefixCode,Height.first,Height.second,
      Height.finish,Height.scan,Counter.shift,block,Rows.saves,power,Rows.silent]

def setup (Q : ℕ) (side : Bool) (g : ℕ) :=
  Cmd.seq (prepare side g) (.seq (Height.code Q) (.op (.mov 17 247)))

omit [Field F] in
theorem arguments (side : Bool) (g : ℕ) (hr : 0<r)
    (old : Boot.Raw s e a d) (hf : limit r n < 2^b)
    (fit : r^(3*(Q+4))<2^b) (height : H=depth r n Q) :
    ∃ t, Exec (setup Q side g) s (setupCost n g + (Height.clocks Q n+1)) t ∧ t.mem=s.mem ∧
      Start.Args t (src side r n) (raw g n) r (cols r n) (2^H) := by
  obtain ⟨v,hv,hm,A⟩ := prepare_exec side g hr old hf
  have hs := (space hr hf).2.2.2
  have hh : 1 < Cold.scratch r n := by unfold Cold.scratch Cold.right Cold.left; omega
  have h₀ : s.mem (word b 0) = word b r := by
    rw [old.frame _ (by rw [word_exact (by omega)]; omega)]
    simp only [Contract.initial,State.start,word_exact (by omega : 0 < 2^b),(Cold.header e a).1]
    rfl
  have h₁ := header old hs
  have hx : n+2 < 2^b := by unfold Cold.scratch Cold.right Cold.left at hs;omega
  have small : 1<b := by
    by_contra! bad
    have h := Nat.pow_le_pow_right (n:=2) (by decide) bad
    omega
  obtain ⟨w,run,mem,_,_,_,_,lane⟩ := Height.exec ((congrFun hm _).trans h₀)
    ((congrFun hm _).trans h₁) fit hx small
  refine ⟨_,.seq hv (.seq run .op),mem.trans hm,?_⟩
  rw [←height] at lane
  exact ⟨(Rows.saved run _ (saves Q 11 (by decide))).trans A.input,
    (Rows.saved run _ (saves Q 12 (by decide))).trans A.first,
    (Rows.saved run _ (saves Q 13 (by decide))).trans A.cols,
    (Rows.saved run _ (saves Q 15 (by decide))).trans A.rows,lane⟩

def code (e : F ≃ Fin q) (side : Bool) (g Q : ℕ) :=
  Cmd.seq (setup Q side g) (.seq (Mirror.boot e) (block (save g)))

def ticks (q r n g H Q : ℕ) := setupCost n g + (Height.clocks Q n+1) +
  (Mirror.ticks q r (cols r n) (2^H)+(g+32))
def Prepared (e : F ≃ Fin q) (g cw : ℕ) : Prop :=
  ∀ {r n d b H Q : ℕ} {a : Problem F r n} (ha : a.admissible d)
    (side : Bool) (s : State b) (hb : 2^H ≤ b),
    r^(3*(Q+4))<2^b → H=depth r n Q → wordBits cw n ≤ b → limit r n < 2^b → Boot.Raw s e a d →
    (∀ i j, s.mem (word b (src side r n + i.val*cols r n + j.val)) =
      Word.enc e b ((Seed.initial ha side).base i j)) →
    ∃ t, Exec (code e side g Q) s (ticks q r n g H Q) t ∧
      (∀ x : Word b, x.val < ptr g n ∨ top (raw g n) q r (cols r n) (2^H) ≤ x.val →
        t.mem x = s.mem x) ∧
      Suspended e (Seed.initial ha side) t (Nat.two_pow_pos H : 0 < 2^H) hb g n

theorem prepared (enc : F ≃ Fin q) (hg : 8 ≤ g) : ∃ cw, Prepared enc g cw := by
  obtain ⟨cw,_,hb⟩ := Mirror.compiled enc (g+3)
  refine ⟨cw,?_⟩
  intro r n d b H Q a ha side s hL fit height hw hf old M
  have hr := ha.1
  have hn := ha.2.1
  have hsep : src side r n+r*cols r n ≤ raw g n := by
    apply le_trans _ ((below hr hn hg).trans (Nat.le_add_right _ 13))
    unfold src limit second;split <;> omega
  obtain ⟨v,hv,hm,A⟩ := arguments side g hr old hf fit height
  obtain ⟨_,_,run⟩ := hb n b r (cols r n) (2^H) (src side r n) (raw g n)
    (Seed.initial ha side) hw hr (by unfold cols;omega)
    (cols_le hr hn (show 8 ≤ g+3 by omega)) (arena (hr.trans_le hn) g)
    hsep rfl (Nat.two_pow_pos H) hL
  obtain ⟨w,he,_,_,fr,R,hcol,hl⟩ := run v A (by rw [hm];exact M)
  have hd := header old (Seed.space hr hf).2.2.2
  have hlo : ptr g n ≤ Start.address (Mirror.head (raw g n) r) q r (cols r n) := by
    unfold Start.address Start.right Mirror.head raw;omega
  have hhi := Mirror.table_end (raw g n) q r (cols r n) (2^H)
  have hptr : 1 < ptr g n := by
    have h := below hr hn hg
    unfold limit second first at h
    omega
  have hw' : Header w n := by
    unfold Header
    rw [fr _ (Or.inl (by rw [word_exact (by unfold limit second first at hf;omega)]
                         exact hptr.trans_le hlo)),hm]
    exact hd
  obtain ⟨t,ht,hs,U⟩ := suspend (g:=g) (N:=n)
    (show Live enc (Seed.initial ha side) w _ _ _ from
      ⟨R,show 0 ≤ r+1 by omega,hcol,hl⟩) hw'
  refine ⟨t,.seq hv (.seq he ht),?_,U⟩
  intro x hx
  have hl' := raw_le (raw g n) q r (cols r n) (2^H)
  have hr' : raw g n = ptr g n+13 := rfl
  rw [hs _ (by omega),fr _ (by unfold top at hx; omega),hm]

end WMI.PivotCache.Bank.Packet
