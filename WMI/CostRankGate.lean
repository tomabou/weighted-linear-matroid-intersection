import WMI.CostUnified
import WMI.PackedWalk

/-! Rank one can be dispatched before any wide profile allocation. Both
branches receive exactly the original cold state; the temporary rank
comparison is erased by charged instructions. -/
namespace WMI.Cost.RankGate
open WMI.RAM WMI.Contract WMI.Cold WMI.Packed.Walk
variable {F : Type} [Field F] {b q r n d : ℕ} {a : Problem F r n}
variable {e : F ≃ Fin q}

def prep : List Op :=
  [.lit 248 0,.load 248 248,.lit 249 1,.alu .eq 248 248 249]
def clear : List Op := [.lit 248 0,.lit 249 0]
def code (tiny higher : Cmd) : Cmd :=
  .seq (block prep) (.branch 248 (.seq (block clear) tiny) (.seq (block clear) higher))

private theorem reset_exact (data : List Nat) :
    execute clear (execute prep (initial (b:=b) data)) = initial data := by
  have hreg : (execute clear (execute prep (initial (b:=b) data))).reg = (initial (b:=b) data).reg := by
    funext z
    by_cases h : z=249
    · subst z
      rfl
    by_cases h' : z=248
    · subst z
      rfl
    simp [clear,prep,Op.exec,State.put,h,h']
  exact congrArg (fun f => State.mk f (initial (b:=b) data).mem) hreg

omit [Field F] in
theorem dispatch (tiny higher : Cmd) (hr : r<2^b) (hOne : 1<2^b)
    {t : State b} {k : ℕ}
    (h : Exec (if r=1 then tiny else higher) (initial (inputWords e a)) k t) :
    ∃ n, Exec (code tiny higher) (initial (inputWords e a)) n t ∧ n≤k+8 := by
  let s : State b := initial (inputWords e a)
  let u := execute prep s
  have first : s.mem (word b 0)=word b r := by
    change word b ((inputWords e a)[0]?.getD 0) = _
    rfl
  have test : u.reg 248=word b (if r=1 then 1 else 0) := by
    change Bin.eval .eq (s.mem (word b 0)) (word b 1)=_
    rw [first,Bin.eval,word_exact hr,word_exact hOne]
  have boot : Exec (block clear) u 2 s := by
    have hReset : execute clear u = s := reset_exact (b:=b) (inputWords e a)
    exact hReset ▸ (block_exec clear u)
  by_cases hR : r=1
  · have go : u.reg 248≠word b 0 := by
      rw [test,ite_eq_left hR]
      exact wNonzero hOne (by decide)
    rw [ite_eq_left hR] at h
    exact ⟨_,.seq (block_exec _ _) (.yes go (.seq boot h)),by have : prep.length=4 := rfl;omega⟩
  · have stop : u.reg 248=word b 0 := by rw [test,ite_eq_right hR]
    rw [ite_eq_right hR] at h
    exact ⟨_,.seq (block_exec _ _) (.no stop (.seq boot h)),by have : prep.length=4 := rfl;omega⟩

def Clause (e : F ≃ Fin q) (d : ℕ) (ε : ℝ) (cword ctime : ℕ)
    (pred : ℕ → Prop) (program : Cmd) := ∀ {r n : ℕ} (a : Problem F r n), a.admissible d → pred r →
  let b := wordBits cword n
  ∃ (t : State b) (k : ℕ) (result : Option (Fin r → Fin n)),
    Exec program (initial (inputWords e a)) k t ∧ output b r n t result ∧ a.correct result ∧
    (k:ℝ) ≤ ctime*(n:ℝ)*(r:ℝ)^((3:ℝ)/2+ε)

theorem uniform (e : F ≃ Fin q) (d workExp : ℕ) {ε : ℝ} (hε : 0<ε)
    (tiny higher : Cmd) (C : ℕ)
    (t1 : Clause e d ε (factor (compile (code tiny higher)) q d workExp) C (fun r => r=1) tiny)
    (rest : Clause e d ε (factor (compile (code tiny higher)) q d workExp) C (fun r => 2≤r) higher) :
    EpsilonUniform e d ε := by
  let p := compile (code tiny higher)
  let coeff := factor p q d workExp
  refine ⟨p,coeff,C+9,factor_pos _ _ _ _,by omega,?_⟩
  intro r n a ha b data
  obtain ⟨legal,len,space,value,field⟩ := Cold.uniform e a p d workExp ha.2.1 ha.2.2.1
  have hs : scratch r n<2^b := lt_of_le_of_lt (Nat.le_add_right _ _) space
  have hN : n<2^b := by unfold scratch right left at hs;omega
  have span : (code tiny higher).span<2^b := by
    have h := legal.1
    change (compile (code tiny higher)).length<2^b at h
    rw [compile_length] at h
    exact (Nat.lt_succ_self _).trans h
  have hChoice : ∃ (t : State b) (k : ℕ) (result : Option (Fin r → Fin n)),
      Exec (if r=1 then tiny else higher) (initial data) k t ∧
      output b r n t result ∧ a.correct result ∧
      (k:ℝ) ≤ C*(n:ℝ)*(r:ℝ)^((3:ℝ)/2+ε) := by
    by_cases hr : r=1
    · simpa only [hr,ite_true] using t1 a ha hr
    · have hh : 2≤r := by have := ha.1; omega
      simpa only [hr,ite_false] using rest a ha hh
  obtain ⟨t,k,ans,hE,hOut,hAns,hK⟩ := hChoice
  have hOne : 1 < 2^b := (Nat.succ_le_of_lt ha.1).trans_lt (ha.2.1.trans_lt hN)
  obtain ⟨kt,hExec,hkt⟩ := dispatch tiny higher (ha.2.1.trans_lt hN) hOne hE
  refine ⟨legal,(len ▸ hs).le,value,kt+1,t,ans,hExec.run_compile span,hOut,hAns,?_⟩
  have htmp : (kt+1:ℝ)≤k+9 := by exact_mod_cast (by omega : kt+1≤k+9)
  have hn : (1:ℝ)≤n := by exact_mod_cast ha.1.trans_le ha.2.1
  have hr : (1:ℝ)≤r := by exact_mod_cast ha.1
  have hp : (1:ℝ)≤(r:ℝ)^((3:ℝ)/2+ε) := Real.one_le_rpow hr (by positivity)
  have mul : 1≤(n:ℝ)*(r:ℝ)^((3:ℝ)/2+ε) := by nlinarith
  have poly : (9:ℝ)≤9*((n:ℝ)*(r:ℝ)^((3:ℝ)/2+ε)) := by linarith
  push_cast
  linarith [show ((C:ℝ)+9)*(n:ℝ)*(r:ℝ)^((3:ℝ)/2+ε)=
    C*(n:ℝ)*(r:ℝ)^((3:ℝ)/2+ε)+9*((n:ℝ)*(r:ℝ)^((3:ℝ)/2+ε)) by ring]

end WMI.Cost.RankGate
