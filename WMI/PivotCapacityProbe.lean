import WMI.PivotCapacity

/-! # Runtime full-buffer guard reads the suspended context itself -/
namespace WMI.PivotCache.Bank
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} [Field F] {b q r n L g N : ℕ}
  {s t : State b} {e : F ≃ Fin q} {C : Cache F r n}
  {hL : 0<L} {hb : L≤b}

def fetchCount : List Op :=
  [.load 230 90,.lit 231 2,.alu .add 231 90 231,.load 234 231]

def testFull : List Op := [.alu .eq 230 230 235]

def fullProbe (g : ℕ) : Cmd :=
  .seq (block (position g)) (.seq (block fetchCount) (.seq limitCode (block testFull)))

def probeBill (g r : ℕ) := (position g).length+(4+((5+6*Nat.sqrt r)+1))

theorem position_length (g : ℕ) : (position g).length=g+6 := by
  have h := (lengths g).1
  rw [save,List.length_append,show (dump regs).length=26 from rfl] at h
  omega

theorem probeBill_exact (g r : ℕ) : probeBill g r=g+16+6*Nat.sqrt r := by
  unfold probeBill
  rw [position_length]
  omega

theorem squareFits (H : Suspended e C s hL hb g N) (hr : 0<r) :
    (r+1)*(r+1)<2^b := by
  obtain ⟨z,hz,_,_⟩ := H
  have fit := hz.ready.fit
  have hq : 0<q := Nat.zero_lt_of_lt (e 0).isLt
  have mulq := Nat.mul_le_mul_left (r+1) hq
  rw [Nat.mul_one] at mulq
  have lr := Nat.mul_le_mul_left r mulq
  have ls := Nat.mul_le_mul_right (r+1) (show 1≤r from hr)
  rw [Nat.one_mul] at ls
  have hs : r*(r+1)+(r+1)=(r+1)*(r+1) := by ring
  unfold Start.offset Start.spare Start.scratch Start.address Start.right Start.leftStride Mirror.head at fit
  omega

private theorem fetch (H : Suspended e C s hL hb g N) (h : Header s N) :
    let u := execute fetchCount (execute (position g) s)
    u.reg 230=word b C.history.length ∧ u.reg 234=word b r ∧ u.mem=s.mem := by
  obtain ⟨z,hz,ha,_⟩ := H
  obtain ⟨loc,hm,_⟩ := position_exec g h
  intro u
  let v := execute (position g) s
  have count : (execute fetchCount v).reg 230=v.mem (v.reg 90) := rfl
  have rank : (execute fetchCount v).reg 234=v.mem (Bin.eval .add (v.reg 90) (word b 2)) := rfl
  rw [loc.2,hm] at count rank
  rw [wAdd] at rank
  have H₀ := ha.1
  have H₂ := ha.2.2.1
  exact ⟨count.trans (H₀.trans hz.ready.packed.active),
    rank.trans (H₂.trans hz.ready.packed.anchors.rows),(show u.mem=v.mem from rfl).trans hm⟩

private theorem probeMem {k : ℕ} (h : Exec limitCode s k t) : t.reg 230=s.reg 230 :=
  Rows.saved h _ (limit_saves _ (Or.inl (by decide)))

theorem full_probe (H : Suspended e C s hL hb g N) (h : Header s N) (hr : 0<r) :
    ∃ t, Exec (fullProbe g) s (probeBill g r) t ∧ t.mem=s.mem ∧
      t.reg 230=word b (if C.history.length=Cost.blockSize r then 1 else 0) ∧
      Controls s t := by
  let p := execute (position g) s
  let u := execute fetchCount p
  obtain ⟨rK,rR,hMem⟩ := fetch H h
  have fit := squareFits H hr
  have hK : C.history.length≤r+1 := by obtain ⟨_,h,_,_⟩ := H; exact h.count
  have hr' : r+1≤(r+1)*(r+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hc' : Cost.blockSize r≤r+1 := by
    unfold Cost.blockSize
    have := Nat.sqrt_le_self r
    omega
  obtain ⟨v,hex,hL',hM'⟩ := limit_exec rR fit
  let t := execute testFull v
  have hflag : t.reg 230=word b (if C.history.length=Cost.blockSize r then 1 else 0) := by
    change Bin.eval .eq (v.reg 230) (v.reg 235)=_
    rw [probeMem hex,rK,hL']
    change word b (if (word b C.history.length).val=(word b (Cost.blockSize r)).val then 1 else 0)=_
    rw [word_exact ((hK.trans hr').trans_lt fit),word_exact ((hc'.trans hr').trans_lt fit)]
  have he₀ : Exec (block (position g)) s (position g).length p := block_exec _ _
  have he₁ : Exec (block fetchCount) p 4 u := block_exec _ _
  have he₂ : Exec (block testFull) v 1 t := block_exec _ _
  refine ⟨t,.seq he₀ (.seq he₁ (.seq hex he₂)),hM'.trans hMem,hflag,?_⟩
  obtain ⟨_,_,reg⟩ := position_exec g h
  intro x hx
  have h₀ : x≠89 ∧ x≠90 ∧ x≠185 ∧ x≠203 := by
    simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h|h|h|h|h|h|h|h|h|h <;> subst x <;> decide
  have h₁ : Rows.saves x (block fetchCount)=true := by
    simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h|h|h|h|h|h|h|h|h|h <;> subst x <;> decide
  have h₂ : x.val<235 ∨ 238<x.val := by
    simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h|h|h|h|h|h|h|h|h|h <;> subst x <;> decide
  have h₃ : Rows.saves x (block testFull)=true := by
    simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h|h|h|h|h|h|h|h|h|h <;> subst x <;> decide
  exact (Rows.saved he₂ _ h₃).trans ((Rows.saved hex _ (limit_saves _ h₂)).trans
    ((Rows.saved he₁ _ h₁).trans (reg _ h₀.1 h₀.2.1 h₀.2.2.1 h₀.2.2.2)))

end WMI.PivotCache.Bank

