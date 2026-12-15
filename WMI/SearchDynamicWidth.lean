import WMI.SearchDynamicGeometry
import WMI.CostAspectGate

/-! Runtime width and lane-depth measurement. The word width is
computed by shifts of the all-ones word; the packet depth comes from
the genuine low transpose header, not a host-provided register. -/
namespace WMI.Search.Build.Rebase.DynamicLayout
open WMI.Cost
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Packed.Rows
open WMI.PivotCache WMI.PivotCache.TwinDual WMI.PivotCache.Seed
variable {b r n L H : ℕ} {s : State b}

def measureStart : List Op := [.lit 249 1,.lit 136 0,.alu .sub 248 136 249]
def measureBody : List Op := [.alu .shr 248 248 249,.alu .add 136 136 249]
def measureLoop : Cmd := .loop 248 (block measureBody)
def measure : Cmd := .seq (block measureStart) measureLoop

private theorem measure_loop {s : State b} {r c : ℕ} (hb : 1<b) (hf : r+c<2^b)
    (hm : s.reg 248=word b (2^r-1)) (hc : s.reg 136=word b c)
    (ho : s.reg 249=word b 1) (hR : r≤b) :
    ∃ t, Exec measureLoop s (4*r+1) t ∧ t.reg 136=word b (c+r) ∧ t.mem=s.mem ∧
      (∀ z : Reg, z≠136 → z≠248 → t.reg z=s.reg z) := by
  induction r generalizing s c with
  | zero =>
    refine ⟨s,.stop (by simpa using hm),by simpa using hc,rfl,fun _ _ _ => rfl⟩
  | succ r ih =>
    let u := execute measureBody s
    have hp : 2^(r+1)-1<2^b := by
      have := Nat.pow_le_pow_right (by decide : 2>0) hR
      have := Nat.two_pow_pos (r+1)
      omega
    have hn : s.reg 248 ≠ word b 0 := by
      rw [hm]
      have : 1<2^(r+1) := Nat.one_lt_two_pow (by omega)
      exact wNonzero hp (by omega)
    have hu : u.reg 248=word b (2^r-1) := by
      change Bin.eval .shr (s.reg 248) (s.reg 249) = _
      rw [hm,ho,Bin.eval,word_exact (Nat.one_lt_two_pow (by omega)),ite_eq_left hb,word_exact hp,
        Nat.shiftRight_eq_div_pow,Nat.pow_one]
      congr 1
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos r
      omega
    have hcu : u.reg 136=word b (c+1) := by
      change Bin.eval .add (s.reg 136) (s.reg 249) = _
      rw [hc,ho,wAdd]
    obtain ⟨t,ht,hval,hmem,hreg⟩ := ih (by omega) hu hcu ho (by omega)
    have he : Exec measureLoop s (4*(r+1)+1) t := by
      rw [show 4*(r+1)+1=1+measureBody.length+1+(4*r+1) by simp [measureBody];omega]
      exact .more hn (block_exec _ _) ht
    refine ⟨t,he,?_,hmem,?_⟩
    · rw [hval]; congr 1; omega
    · intro z h0 h1
      rw [hreg _ h0 h1]
      simp [u,measureBody,Op.exec,State.put,h0,h1]


theorem measure_exec (hb : 1<b) :
    ∃ t, Exec measure s (4*b+4) t ∧ t.reg 136=word b b ∧ t.mem=s.mem := by
  let u := execute measureStart s
  have M : u.reg 248=word b (2^b-1) := by
    change Bin.eval .sub (word b 0) (word b 1)=_
    rw [Bin.eval,word_exact (by positivity : 0<2^b),word_exact (Nat.one_lt_two_pow (by omega)),Nat.zero_add]
  obtain ⟨t,E,h,mem,_⟩ := measure_loop (r:=b) (c:=0) hb (by simpa using Nat.lt_two_pow_self) M rfl rfl le_rfl
  refine ⟨t,?_,by simpa using h,mem⟩
  rw [show 4*b+4=3+(4*b+1) by omega]
  exact .seq (block_exec _ _) E

theorem measure_saved (z : Reg) (a : z≠136) (b : z≠248) (c : z≠249) :
    saves z measure=true := by simp [measure,measureStart,measureBody,measureLoop,block,saves,silent,a,b,c]

def laneAt (r n : ℕ) := (n+2)^8+4+cols r n+24

def laneStart : List Op :=
  [.lit 201 1,.load 204 201,.lit 203 2,.alu .add 203 204 203]
def laneFinish : List Op :=
  [.lit 180 28,.alu .add 185 185 180,.alu .add 185 185 130,
    .load 138 185,.alu .shl 137 201 138]
def lane : Cmd := .seq (block laneStart)
  (.seq (block (AspectGate.power 8)) (block laneFinish))

theorem lane_exec (shape : s.reg 130=word b (cols r n)) (hw : Bank.Header s n)
    (image : s.mem (word b (laneAt r n))=word b H) (hL : 2^H≤b) (hb : 1<b) :
    ∃ t, Exec lane s 18 t ∧ t.reg 138=word b H ∧ t.reg 137=word b (2^H) ∧ t.mem=s.mem ∧ t.reg 201=word b 1 := by
  let u := execute laneStart s
  let v := execute (AspectGate.power 8) u
  let t := execute laneFinish v
  have U : u.reg 203=word b (n+2) := by
    change Bin.eval .add (s.mem (word b 1)) (word b 2)=_
    rw [hw,wAdd]
  have ptr := AspectGate.power_exact 8 (s:=u) U
  have C : v.reg 130=word b (cols r n) :=
    (AspectGate.power_frame _ (by decide)).trans shape
  have one : v.reg 201=word b 1 := AspectGate.power_frame _ (by decide)
  have a : t.reg 138=word b H := by
    change v.mem (Bin.eval .add (Bin.eval .add (v.reg 185) (word b 28)) (v.reg 130))=_
    rw [ptr,C,wAdd,wAdd]
    rw [AspectGate.power_mem]
    have H : (n+2)^8+28+cols r n=laneAt r n := by unfold laneAt;omega
    rw [H]
    exact image
  have l : H<b := Nat.lt_two_pow_self.trans_le hL
  have L₀ : t.reg 137=word b (2^H) := by
    change Bin.eval .shl (v.reg 201) (t.reg 138)=_
    rw [a,one,Bin.eval,word_exact (l.trans Nat.lt_two_pow_self),word_exact (hb.trans Nat.lt_two_pow_self),
      ite_eq_left l,Nat.one_shiftLeft]
  exact ⟨t,.seq (block_exec _ _) (.seq (block_exec _ _) (block_exec _ _)),a,L₀,
    AspectGate.power_mem _,one⟩

theorem saves_append (z : Reg) (xs ys : List Op) :
    saves z (block (xs++ys))=(saves z (block xs) && saves z (block ys)) := by
  induction xs with
  | nil => rfl
  | cons a as ih=>simp [block,saves,ih,Bool.and_assoc]

theorem power_saved (z : Reg) (h : z≠185) (q : ℕ) : saves z (block (AspectGate.power q))=true := by
  induction q with
  | zero => simp [AspectGate.power,block,saves,silent,h]
  | succ q ih => simp [AspectGate.power,saves_append,ih,block,saves,silent,h]

theorem lane_saved (z : Reg) (h : z≠201) (h₀ : z≠204) (h₁ : z≠203)
    (h₂ : z≠185) (h₃ : z≠180) (h₄ : z≠138) (h₅ : z≠137) :
    saves z lane=true := by
  have hP := power_saved z h₂ 8
  simp [lane,laneStart,laneFinish,block,saves,silent,hP,h,h₀,h₁,h₂,h₃,h₄,h₅]

end WMI.Search.Build.Rebase.DynamicLayout

