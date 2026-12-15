import WMI.CostReducedBankAtlas

/-! Exact native packed bank startup and constant-time context switch
on compact dimensions. The two arena bases and lane count are word
arguments. This module does not put the arenas at powers of k, which
would be unsound for k<r. -/
namespace WMI.Cost.WideOuter.Reduced.PackedBank
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.Cost
noncomputable section

variable {F : Type} [Field F] {b q r k N g p L : ℕ} {s t : State b}
variable {e : F ≃ Fin q} {C : Cache F r (Seed.cols r k)} {x : Bool}
variable {hL : 0<L} {hb : L≤b}

def selectReg (x : Bool) : Reg := if x then 194 else 193

def launch (x : Bool) : List Op := Seed.start ++
  [.mov 11 (if x then 96 else 95),.lit 12 13,.alu .add 12 12 (selectReg x),
    .mov 13 91,.mov 15 92,.mov 17 195]

def stash (x : Bool) : List Op := [.lit 89 1,.mov 90 (selectReg x)] ++ Bank.dump Bank.regs
def restore (x : Bool) : List Op := [.lit 89 1,.mov 90 (selectReg x)] ++ Bank.fill Bank.regs
def setup (e : F ≃ Fin q) (x : Bool) := Cmd.seq (block (launch x)) (.seq (Mirror.boot e) (block (stash x)))

def ceiling (p q r k L : ℕ) := Bank.top (p+13) q r (Seed.cols r k) L
def ticks (q r k L : ℕ) := 30+(Mirror.ticks q r (Seed.cols r k) L+28)

def Resident (e : F ≃ Fin q) (C : Cache F r (Seed.cols r k)) (s : State b)
    (hL : 0<L) (hb : L≤b) (p : ℕ) : Prop :=
  ∃ z, Bank.Live e C z hL hb (p+13) ∧ Bank.Archive z s p Bank.regs ∧
    ∀ w : Word b, p+13≤w.val → w.val<ceiling p q r k L → s.mem w=z.mem w

theorem Resident.keep (H : Resident e C s hL hb p)
    (fr : ∀ w : Word b, p≤w.val → w.val<ceiling p q r k L → t.mem w=s.mem w) :
    Resident e C t hL hb p := by
  obtain ⟨z,Z,a,hm⟩ := H
  have lo := Bank.raw_le (p+13) q r (Seed.cols r k) L
  refine ⟨z,Z,a.frame ?_ ?_,fun w w₀ w₁ => (fr w (by omega) w₁).trans (hm w w₀ w₁)⟩
  · exact (lo.trans Z.ready.fit.le)
  · intro w w₀ w₁
    exact fr w w₀ (w₁.trans_le lo)

omit [Field F] in
theorem launch_args (h₀ : s.mem (word b 0)=word b r) (h₁ : s.mem (word b 1)=word b k)
    (P : s.reg (selectReg x)=word b p) (K : s.reg 195=word b L) :
    Start.Args (execute (launch x) s) (Bank.src x r k) (p+13) r (Seed.cols r k) L ∧
      (execute (launch x) s).mem=s.mem := by
  let v := execute Seed.start s
  have S := seed_cursor h₀ h₁
  have src : v.reg (if x then 96 else 95)=word b (Bank.src x r k) := by
    cases x
    · simpa only [Bool.false_eq_true,ite_false,Bank.src,Seed.loc,Nat.zero_mul,Nat.add_zero] using S.lhs
    · simpa only [ite_true,Bank.src,Seed.loc,Nat.zero_mul,Nat.add_zero] using S.rhs
  unfold launch
  rw [execute_append]
  refine ⟨⟨src,?_,S.width,S.rows,K⟩,rfl⟩
  cases x <;>
    change Bin.eval .add (word b 13) (s.reg (selectReg _))=word b (p+13) <;>
    rw [P,wAdd,Nat.add_comm]

theorem stash_exec (Z : Bank.Live e C s hL hb (p+13)) (P : s.reg (selectReg x)=word b p) :
    Exec (block (stash x)) s 28 (execute (stash x) s) ∧
      Load.Outside s (execute (stash x) s) p 13 ∧ Resident e C (execute (stash x) s) hL hb p := by
  let v := execute [.lit 89 1,.mov 90 (selectReg x)] s
  have H : Bank.At v p := by refine ⟨rfl,?_⟩;cases x <;> exact P
  have fit := (Bank.raw_le (p+13) q r (Seed.cols r k) L).trans Z.ready.fit.le
  obtain ⟨A,M⟩ := Bank.dump_exec Bank.regs Bank.good H fit
    (show ∀ j ∈ Bank.regs, v.reg j=s.reg j from by
      intro j h
      unfold Bank.regs at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  have E : execute (stash x) s = execute (Bank.dump Bank.regs) v := execute_append _ _ _
  exact ⟨block_exec _ _,E.symm ▸ M,⟨s,Z,E.symm ▸ A,fun w h _ => E.symm ▸ M w (.inr h)⟩⟩

theorem restore_exec (Z : Resident e C s hL hb p) (P : s.reg (selectReg x)=word b p) :
    ∃ t, Exec (block (restore x)) s 28 t ∧ t.mem=s.mem ∧ Bank.Live e C t hL hb (p+13) := by
  obtain ⟨z,Z,A,hm⟩ := Z
  let v := execute [.lit 89 1,.mov 90 (selectReg x)] s
  have H : Bank.At v p := by refine ⟨rfl,?_⟩;cases x <;> exact P
  obtain ⟨M,R⟩ := Bank.fill_exec Bank.regs Bank.good (by decide) H (A.equal (show v.mem=s.mem from rfl))
  refine ⟨execute (restore x) s,block_exec _ _,?_,?_⟩
  · unfold restore;rw [execute_append];exact M
  · unfold restore;rw [execute_append]
    exact Z.frame (fun j h => by rw [R j (Bank.good j h).2,ite_eq_left h])
      (fun w h l => (congrFun M w).trans (hm w h l))

theorem mirror_saved (j : Reg) (hj : j=190 ∨ j=191 ∨ j=192 ∨ j=193 ∨ j=194 ∨ j=195) :
    Rows.saves j (Mirror.boot e)=true := by
  have aux : Rows.saves j (.seq (block (Mirror.locate q)) (FieldInit.code e))=true :=
    Mirror.init_saves e _ (by rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  rw [Mirror.boot,Rows.saves,Rows.saves,aux]
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem compiled (e : F ≃ Fin q) (g : ℕ) :
    ∃ cw, ∀ {N b r k p L} (s : State b) (C : Cache F r (Seed.cols r k)) (x : Bool),
      wordBits cw N≤b → 0<r → Seed.cols r k≤(N+2)^g → p+13≤(N+2)^g →
      Seed.limit r k≤p → C.history.length=0 → ∀ (hL : 0<L) (hb : L≤b),
      s.mem (word b 0)=word b r → s.mem (word b 1)=word b k →
      s.reg (selectReg x)=word b p → s.reg 195=word b L →
      (∀ i j, s.mem (word b (Bank.src x r k+i.val*Seed.cols r k+j.val))=Word.enc e b (C.base i j)) →
      ∃ t, Exec (setup e x) s (ticks q r k L) t ∧ Resident e C t hL hb p ∧
        (∀ w : Word b, w.val<p ∨ ceiling p q r k L≤w.val → t.mem w=s.mem w) ∧
        (∀ j : Reg, j=190 ∨ j=191 ∨ j=192 ∨ j=193 ∨ j=194 ∨ j=195 → t.reg j=s.reg j) := by
  obtain ⟨cw,_,A⟩ := Mirror.compiled e g
  refine ⟨cw,?_⟩
  intro N b r k p L s C x width hr hk hp hP empty hL hb h₀ h₁ P Q S
  obtain ⟨arg,mem⟩ := launch_args h₀ h₁ P Q
  have sep : Bank.src x r k+r*Seed.cols r k ≤ p+13 := by
    unfold Bank.src Seed.limit Seed.second at *
    split <;> omega
  obtain ⟨_,_,run⟩ := A N b r (Seed.cols r k) L (Bank.src x r k) (p+13)
    C width hr (by unfold Seed.cols;omega) hk hp sep empty hL hb
  obtain ⟨v,E,_,_,fr,H,cols,lanes⟩ := run _ arg (fun _ _ => by rw [mem];apply S)
  have keep (j : Reg) (hj : j=190 ∨ j=191 ∨ j=192 ∨ j=193 ∨ j=194 ∨ j=195) :
      v.reg j=s.reg j :=
    (Rows.saved E j (mirror_saved j hj)).trans (by
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> cases x <;> rfl)
  have selected : v.reg (selectReg x)=word b p := by
    rw [keep _ (by cases x <;> simp [selectReg]),P]
  obtain ⟨D,fr',R⟩ := stash_exec ⟨H,by rw [empty];omega,cols,lanes⟩ selected
  refine ⟨_,by unfold setup ticks;exact .seq (block_exec _ _) (.seq E D),R,?_,?_⟩
  · intro w h
    have sub := Bank.raw_le (p+13) q r (Seed.cols r k) L
    have tab := Mirror.table_end (p+13) q r (Seed.cols r k) L
    change _≤Bank.top (p+13) q r (Seed.cols r k) L at tab
    have tlo : p≤Start.address (Mirror.head (p+13) r) q r (Seed.cols r k) := by
      unfold Start.address Start.right Mirror.head;omega
    rw [fr' w (by unfold ceiling at h;omega),fr w (by unfold ceiling at h;omega),mem]
  · intro j hj
    rw [Rows.saved D j (by rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> cases x <;> rfl)]
    exact keep j hj

end
end WMI.Cost.WideOuter.Reduced.PackedBank
