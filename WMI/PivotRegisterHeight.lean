import WMI.PivotRegisterDyadic
import WMI.CostAspectGate

/-!
# Run-time dyadic packet width for the native solver

Read r,n from memory. Unlike the Hungarian selector's bit width, the
numerical packet size is the largest dyadic not exceeding logUnit n in
the middle regime, and exactly one elsewhere. Both logarithms are
computed by fixed right-shift loops, even when the result will be
masked to zero. The temporarily borrowed outer counter is restored.
-/

namespace WMI.PivotCache.Rebase.Register.Height
open WMI.Cost WMI.Contract WMI.RAM WMI.Packed.Walk WMI.Packed.Rows
variable {r n Q H b : ℕ} {s t : State b}
def headers : List Op :=
  [.mov 245 190,.lit 201 1,.lit 203 0,.load 203 203,.load 204 201]
def first : List Op :=
  [.alu .lt 186 185 204,.lit 188 2,.alu .add 188 204 188,
   .alu .shr 188 188 201,.lit 190 1]
def second : List Op := [.alu .shr 188 190 201,.lit 190 0]
def finish : List Op :=
  [.alu .mul 246 186 190,.alu .shl 247 201 246,.mov 190 245]
def scan := Cmd.loop 188 (block Counter.shift)
def prefixCode := Cmd.seq (block first) (.seq scan (.seq (block second) scan))
def code (Q : ℕ) := Cmd.seq (block headers) (.seq (block (AspectGate.power (3*(Q+4))))
  (.seq prefixCode (block finish)))
def clocks (Q n : ℕ) := 18+3*(Q+4)+4*(n+2).log2+4*(logUnit n).log2

private theorem shr {x : ℕ} (h : x<2^b) (hb : 1<b) :
    Bin.eval .shr (word b x) (word b 1)=word b (x/2) := by
  rw [Bin.eval,word_exact h,word_exact (hb.trans Nat.lt_two_pow_self),ite_eq_left hb,
    Nat.shiftRight_eq_div_pow,pow_one]

private theorem calc_exec (hu : s.reg 185=word b (r^(3*(Q+4))))
    (hn : s.reg 204=word b n) (one : s.reg 201=word b 1)
    (hp : r^(3*(Q+4))<2^b) (hf : n+2<2^b) (hb : 1<b) :
    ∃ v, Exec prefixCode s (9+4*(n+2).log2+4*(logUnit n).log2) v ∧
      v.mem=s.mem ∧ v.reg 201=word b 1 ∧ v.reg 245=s.reg 245 ∧
      v.reg 186=word b (if r^(3*(Q+4))<n then 1 else 0) ∧
      v.reg 190=word b (logUnit n).log2 := by
  let u := execute first s
  have start : Counter.Scanning u (n+2) 1 := by
    refine ⟨rfl,one,?_⟩
    change Bin.eval .shr (Bin.eval .add (s.reg 204) (word b 2)) (s.reg 201)=_
    rw [hn,one,wAdd,shr hf hb]
  have flag : u.reg 186=word b (if r^(3*(Q+4))<n then 1 else 0) := by
    change Bin.eval .lt (s.reg 185) (s.reg 204)=_
    rw [hu,hn,Bin.eval,word_exact hp,word_exact (by omega)]
  obtain ⟨w,firstRun,k,m⟩ := Counter.scan start hb hf
  have len : w.reg 190=word b (logUnit n) := by rw [k,Nat.add_comm];rfl
  have one' : w.reg 201=word b 1 :=
    (AspectGate.log_frame (by decide) (by decide) firstRun).trans one
  have cap : logUnit n<2^b := by
    have d := (Nat.log2_lt (by omega : n+2 ≠ 0)).mpr hf
    unfold logUnit;have := (Nat.lt_two_pow_self : b<2^b);omega
  have restart : Counter.Scanning (execute second w) (logUnit n) 0 := by
    refine ⟨rfl,one',?_⟩
    change Bin.eval .shr (w.reg 190) (w.reg 201)=_
    rw [len,one',shr cap hb]
  obtain ⟨v,secondRun,k',m'⟩ := Counter.scan restart hb cap
  rw [Nat.zero_add] at k'
  have E := Exec.seq (block_exec first s) (Exec.seq firstRun
    (Exec.seq (block_exec second w) secondRun))
  rw [show first.length=5 by rfl,show second.length=2 by rfl] at E
  rw [show 9+4*(n+2).log2+4*(logUnit n).log2=
    5+((4*(n+2).log2+1)+(2+(4*(logUnit n).log2+1))) by omega]
  exact ⟨v,E,m'.trans m,(saved E _ (by decide)).trans one,saved E _ (by decide),
    (AspectGate.log_frame (by decide) (by decide) secondRun).trans
      ((AspectGate.log_frame (by decide) (by decide) firstRun).trans flag),k'⟩

private theorem result (one : s.reg 201=word b 1)
    (f : s.reg 186=word b (if r^(3*(Q+4))<n then 1 else 0))
    (len : s.reg 190=word b (logUnit n).log2)
    (hf : n+2<2^b) (hb : 1<b) :
    (execute finish s).reg 246=word b (depth r n Q) ∧
    (execute finish s).reg 247=word b (2^depth r n Q) := by
  have d : depth r n Q<b := by
    have e := (Nat.log2_lt (by omega : n+2 ≠ 0)).mpr hf
    have l : logUnit n ≤ b := by unfold logUnit;omega
    have d := (Nat.log2_lt (by unfold logUnit;omega : logUnit n≠0)).mpr
      (lt_of_le_of_lt l Nat.lt_two_pow_self)
    unfold depth;split <;> omega
  have a : Bin.eval .mul (s.reg 186) (s.reg 190)=word b (depth r n Q) := by
    rw [f,len,wMul]
    by_cases h : n ≤ r^(3*(Q+4))
    · simp [depth,h,not_lt.mpr h]
    · simp [depth,h,lt_of_not_ge h]
  refine ⟨a,?_⟩
  change Bin.eval .shl (s.reg 201) (Bin.eval .mul (s.reg 186) (s.reg 190))=_
  rw [a,one,Bin.eval,word_exact (hb.trans Nat.lt_two_pow_self),
    word_exact (d.trans Nat.lt_two_pow_self),ite_eq_left d,Nat.shiftLeft_eq,one_mul]

theorem exec (rows : s.mem (word b 0)=word b r) (cols : s.mem (word b 1)=word b n)
    (hp : r^(3*(Q+4))<2^b) (hf : n+2<2^b) (hb : 1<b) :
    ∃ t, Exec (code Q) s (clocks Q n) t ∧ t.mem=s.mem ∧ t.reg 190=s.reg 190 ∧
      t.reg 191=s.reg 191 ∧ t.reg 192=s.reg 192 ∧
      t.reg 246=word b (depth r n Q) ∧ t.reg 247=word b (2^depth r n Q) := by
  let u := execute headers s
  let m := 3*(Q+4)
  let y := execute (AspectGate.power m) u
  have hu : y.reg 185=word b (r^m) := AspectGate.power_exact _ (s:=u) rows
  have keep (j : Reg) (h : j≠185) : y.reg j=u.reg j := AspectGate.power_frame _ h
  obtain ⟨w,E,mem,one,save,f,l⟩ := calc_exec hu ((keep 204 (by decide)).trans cols)
    (keep 201 (by decide)) hp hf hb
  have P := block_exec (AspectGate.power m) u
  rw [AspectGate.power_length] at P
  have G := Exec.seq (block_exec headers s) (Exec.seq P (Exec.seq E (block_exec finish w)))
  rw [show headers.length=5 by rfl,show finish.length=3 by rfl] at G
  rw [show clocks Q n=5+(m+1+((9+4*(n+2).log2+4*(logUnit n).log2)+3)) by
    unfold clocks;dsimp [m]; omega]
  exact ⟨_,G,mem.trans (AspectGate.power_mem m),save.trans (keep 245 (by decide)),
    (saved E _ (by decide)).trans (keep 191 (by decide)),
    (saved E _ (by decide)).trans (keep 192 (by decide)), result one f l hf hb⟩

theorem clocks_bound (Q n : ℕ) : clocks Q n ≤ 18+3*(Q+4)+8*logUnit n := by
  have := Nat.log2_le_self (logUnit n)
  unfold clocks logUnit at *
  omega

end WMI.PivotCache.Rebase.Register.Height
