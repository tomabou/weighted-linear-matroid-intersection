import WMI.CostWideFull

/-!
# Aspect-ratio decision in the instruction model

The decision code reads the original header and uses no input-specific
advice. The fixed power threshold is calculated exactly; the logarithm
is calculated by word shifts. It returns 1 for the full-width wrapper,
0 for the very-wide wrapper. The combined main theorem still needs
both conditional wrappers' implementations.
-/
namespace WMI.Cost.AspectGate
set_option maxHeartbeats 700000
set_option maxRecDepth 2048
open WMI.RAM WMI.Contract WMI.Cold

variable {F : Type} {Q b r n d q x i : ℕ} {a : Problem F r n} {s t : State b}

def power : ℕ → List Op
  | 0 => [.lit 185 1]
  | q+1 => power q ++ [.alu .mul 185 185 203]

def suffix : List Op := [.alu .shr 188 204 201,.lit 190 0]
def finish : List Op :=
  [.alu .lt 186 185 204,.alu .mul 187 190 190,.alu .lt 187 187 203,
   .alu .eq 186 186 200,.alu .bor 186 186 187]
def code (q : ℕ) := Cmd.seq (block Cold.boot) (.seq (block (power (3*(q+4))))
  (.seq (block suffix) (.seq (.loop 188 (block Counter.shift)) (block finish))))
def clocks (n q : ℕ) := 18+3*(q+4)+4*n.log2

theorem power_length (q : ℕ) : (power q).length = q+1 := by
  induction q with
  | zero => rfl
  | succ q ih => rw [power,List.length_append,ih];rfl

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,←Nat.mul_mod]

private theorem halve {x : ℕ} (h : x < 2^b) (hb : 1 < b) :
    Bin.eval .shr (word b x) (word b 1) = word b (x/2) := by
  have h1 := hb.trans Nat.lt_two_pow_self
  rw [Bin.eval,word_exact h,word_exact h1,ite_eq_left hb,Nat.shiftRight_eq_div_pow,pow_one]

theorem power_frame (q : ℕ) {j : Reg} (hj : j ≠ 185) :
    (execute (power q) s).reg j = s.reg j := by
  induction q with
  | zero => exact State.put_ne _ _ hj
  | succ q ih =>
    rw [power,execute_append]
    exact (State.put_ne _ _ hj).trans ih

theorem power_mem (q : ℕ) : (execute (power q) s).mem = s.mem := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [power,execute_append]
    exact ih

theorem power_exact (q : ℕ) (hr : s.reg 203 = word b r) :
    (execute (power q) s).reg 185 = word b (r^q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [power,execute_append]
    change Bin.eval .mul ((execute (power q) s).reg 185) ((execute (power q) s).reg 203) = _
    rw [power_frame (j:=203) _ (by decide),ih,hr,mul,pow_succ]

theorem log_frame {k : ℕ} {j : Reg} (hj₀ : j ≠ 188) (hj₁ : j ≠ 190)
    (h : Exec (.loop 188 (block Counter.shift)) s k t) : t.reg j = s.reg j := by
  generalize hh : Cmd.loop 188 (block Counter.shift) = c at h
  induction h with
  | stop => rfl
  | more _ hs _ _ ih =>
    injection hh with heq hcode
    subst_vars
    rw [ih rfl]
    cases hs with
    | seq h₁ h₂ =>
      cases h₁
      cases h₂ with
      | seq h₃ h₄ =>
        cases h₃
        cases h₄
        simp only [Op.exec, State.put_ne _ _ hj₀,State.put_ne _ _ hj₁]
  | skip | op | seq | yes | no => cases hh

theorem check (h0 : s.reg 200 = word b 0) (hr : s.reg 203 = word b r)
    (hn : s.reg 204 = word b n) (hp : s.reg 185 = word b (r^(3*(q+4))))
    (hl : s.reg 190 = word b n.log2) (hf : n+1 < 2^b)
    (hpow : r^(3*(q+4)) < 2^b) (hfit : n.log2*n.log2 < 2^b) :
    (execute finish s).reg 186 = word b (if n ≤ r^(3*(q+4)) ∨ n.log2*n.log2 < r then 1 else 0) := by
  have hL : n.log2 < 2^b := (Nat.log2_le_self _).trans_lt (by omega)
  have hR : r<2^b := (Nat.le_self_pow (by omega : 3*(q+4) ≠ 0) r).trans_lt hpow
  have h₁ : 1 < 2^b := by omega
  have hcount : Bin.eval .mul (s.reg 190) (s.reg 190) = word b (n.log2*n.log2) := by rw [hl,mul]
  have hleft : Bin.eval .lt (s.reg 185) (s.reg 204) =
      word b (if r^(3*(q+4)) < n then 1 else 0) := by rw [hp,hn,Bin.eval,word_exact hpow,word_exact (by omega)]
  have hright : Bin.eval .lt (Bin.eval .mul (s.reg 190) (s.reg 190)) (s.reg 203) =
      word b (if n.log2*n.log2 < r then 1 else 0) := by rw [hcount,hr,Bin.eval,word_exact hfit,word_exact hR]
  change Bin.eval .bor (Bin.eval .eq (Bin.eval .lt (s.reg 185) (s.reg 204)) (s.reg 200))
    (Bin.eval .lt (Bin.eval .mul (s.reg 190) (s.reg 190)) (s.reg 203)) = _
  rw [hleft,hright,h0]
  split_ifs with hlt hmid hfull <;>
    simp [Bin.eval,word_val,Nat.mod_eq_of_lt h₁] <;>
    exfalso <;> omega


theorem suffix_ready {m : ℕ} (hn : s.reg 204 = word b n) (h₁ : s.reg 201 = word b 1)
    (hp : s.reg 185 = word b (r^m)) (hf : n<2^b) (hb : 1<b) :
    let u := execute suffix s
    Counter.Scanning u n 0 ∧ u.reg 185 = word b (r^m) ∧ u.mem = s.mem := by
  intro u
  refine ⟨⟨rfl,h₁,?_⟩,hp,rfl⟩
  change Bin.eval .shr (s.reg 204) (s.reg 201) = _
  rw [hn,h₁,halve hf hb]

theorem execution (e : F → Fin Q)
    (hcap : scratch r n ≤ 2^b) (hpow : r^(3*(q+4)) < 2^b)
    (hlog : n.log2*n.log2 < 2^b) (hb : 1<b) :
    let s := Contract.initial (b:=b) (inputWords e a)
    ∃ t, Exec (code q) s (clocks n q) t ∧ t.mem = s.mem ∧
      t.reg 186 = word b (if n ≤ r^(3*(q+4)) ∨ n.log2*n.log2 < r then 1 else 0) := by
  intro s
  have hn : n+1 < 2^b := by unfold scratch right left at hcap;omega
  obtain ⟨hboot,h⟩ := Cold.boot_correct (b:=b) e a hcap
  let v₀ := execute Cold.boot s
  generalize hm : (3*(q+4)) = m
  let v₁ := execute (power m) v₀
  have hp : v₁.reg 185 = word b (r^m) := power_exact _ h.rows
  have hm₀ : v₁.mem = s.mem := (power_mem _).trans h.memory
  have same (j : Reg) (hj : j ≠ 185) : v₁.reg j = v₀.reg j := power_frame _ hj
  obtain ⟨hpos,hp',hmem⟩ := suffix_ready ((same 204 (by decide)).trans h.cols)
    ((same 201 (by decide)).trans h.one) hp (by omega) hb
  obtain ⟨v,hv,hi,hmem'⟩ := Counter.scan hpos hb (by omega)
  rw [Nat.zero_add] at hi
  have hm' (j : Reg) (h₀ : j ≠ 188) (h₁ : j ≠ 190) (h₂ : j ≠ 185) :
      v.reg j = v₀.reg j := by
    rw [log_frame h₀ h₁ hv]
    change (v₁.put 188 _ |>.put 190 _).reg j = _
    rw [State.put_ne _ _ h₁,State.put_ne _ _ h₀,same _ h₂]
  have he := check (q:=q) ((hm' 200 (by decide) (by decide) (by decide)).trans h.zero)
    ((hm' 203 (by decide) (by decide) (by decide)).trans h.rows)
    ((hm' 204 (by decide) (by decide) (by decide)).trans h.cols)
    ((log_frame (by decide) (by decide) hv).trans (by rw [hp',hm]))
    hi hn hpow hlog
  subst m
  have hh : Exec (block (power (3*(q+4)))) v₀ (3*(q+4)+1)
      (execute (power (3*(q+4))) v₀) := by
    have hh := block_exec (power (3*(q+4))) v₀
    rw [power_length] at hh
    exact hh
  rw [show clocks n q=9+((3*(q+4)+1)+(2+((4*n.log2+1)+5))) by unfold clocks;omega]
  exact ⟨_,Exec.seq hboot (Exec.seq hh (Exec.seq (block_exec suffix _) (Exec.seq hv (block_exec finish v)))),
    (hmem'.trans hmem).trans hm₀,he⟩



/-- The two branch predicates are exhaustive and disjoint, including
at both equalities. -/
theorem splitMode : WideFull.Mode n r q ↔ ¬ Full.Mode n r q := by
  unfold WideFull.Mode Full.Mode
  omega

def clear : List Op := (List.finRange 256).map (fun j => Op.lit j 0)

private theorem cleared (xs : List Reg) (s : State b) (j : Reg) :
    (execute (xs.map (fun j => Op.lit j 0)) s).reg j =
      if j ∈ xs then word b 0 else s.reg j := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,execute_cons,ih]
    by_cases h₀ : j ∈ xs
    · simp [h₀]
    · by_cases h₁ : j = a
      · subst a; simp [h₀,Op.exec]
      · simp [h₀,h₁,Op.exec,State.put]

private theorem clear_mem (xs : List Reg) (s : State b) :
    (execute (xs.map (fun j => Op.lit j 0)) s).mem = s.mem := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => exact ih (s.put a (word b 0))

theorem clear_start (s : State b) : execute clear s = State.start s.mem := by
  have hr : (execute clear s).reg = (State.start s.mem).reg := by
    funext j
    rw [clear,cleared,ite_eq_left (List.mem_finRange _)]
    rfl
  have hm : (execute clear s).mem = (State.start s.mem).mem := clear_mem _ _
  cases he : execute clear s
  cases hh : State.start s.mem
  simpa only [he,hh,State.mk.injEq] using And.intro hr hm

/-- A fixed instruction stream. We restore the cold zero-register
interface after the guard so neither branch needs a new entry ABI. -/
def dispatch (q : ℕ) (full wide : Cmd) : Cmd := .seq (code q)
  (.branch 186 (.seq (block clear) full) (.seq (block clear) wide))

/-- Composition theorem at a shared, caller-selected word width.
The required branch refinements are explicitly *Exec* at that very
width, not two independently chosen word-size theorems. -/
theorem dispatch_exec {full wide : Cmd} {time : ℝ} {ok : Option (Fin r → Fin n) → Prop} (e : F → Fin Q)
    (hcap : scratch r n ≤ 2^b) (hpow : r^(3*(q+4)) < 2^b)
    (hlog : n.log2*n.log2 < 2^b) (hb : 1<b)
    (hf : Full.Mode n r q → ∃ t k ans,
      Exec full (Contract.initial (b:=b) (inputWords e a)) k t ∧
      Contract.output b r n t ans ∧ ok ans ∧ (k:ℝ) ≤ time)
    (hw : WideFull.Mode n r q → ∃ t k ans,
      Exec wide (Contract.initial (b:=b) (inputWords e a)) k t ∧
      Contract.output b r n t ans ∧ ok ans ∧ (k:ℝ) ≤ time) :
    ∃ t k ans, Exec (dispatch q full wide) (Contract.initial (inputWords e a)) k t ∧
      Contract.output b r n t ans ∧ ok ans ∧ (k:ℝ) ≤ (clocks n q:ℝ)+258+time := by
  obtain ⟨u,hu,hm,hc⟩ := execution (q:=q) (a:=a) e hcap hpow hlog hb
  have hreset : Exec (block clear) u 256 (Contract.initial (inputWords e a)) := by
    have h₀ := block_exec clear u
    rw [clear_start,hm] at h₀
    rw [show State.start (Contract.initial (b:=b) (inputWords e a)).mem = Contract.initial (inputWords e a) by rfl] at h₀
    simpa only [clear,List.length_map,List.length_finRange] using h₀
  by_cases h : Full.Mode n r q
  · obtain ⟨v,l,ans,hv,hoa,hvok,hl⟩ := hf h
    have hn : u.reg 186 ≠ word b 0 := by
      change n ≤ r^(3*(q+4)) ∨ n.log2*n.log2 < r at h
      rw [hc,ite_eq_left h]
      intro he
      have hv := congrArg Fin.val he
      have h1 : 1 < 2^b := (show 1 ≤ b by omega).trans_lt Nat.lt_two_pow_self
      rw [word_exact h1,word_val,Nat.zero_mod] at hv
      omega
    refine ⟨v,_,ans,Exec.seq hu (Exec.yes hn (Exec.seq hreset hv)),hoa,hvok,?_⟩
    push_cast
    linarith
  · obtain ⟨v,l,ans,hv,hoa,hvok,hl⟩ := hw (splitMode.mpr h)
    have hz : u.reg 186 = word b 0 := by
      change ¬ (n ≤ r^(3*(q+4)) ∨ n.log2*n.log2 < r) at h
      rw [hc,ite_eq_right h]
    refine ⟨v,_,ans,Exec.seq hu (Exec.no hz (Exec.seq hreset hv)),hoa,hvok,?_⟩
    push_cast
    linarith

end WMI.Cost.AspectGate

