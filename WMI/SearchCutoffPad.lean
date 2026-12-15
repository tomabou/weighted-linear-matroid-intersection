import WMI.SearchCutoffScan

/-! # Power-of-two directory count and zero-cut padding -/
namespace WMI.Search.Cuts
open WMI.RAM
variable {b a p n l k q i j r d w g h u v m z : ℕ} {s t y : State b}
variable {xs : List Key}

def init : List Op :=
  [.lit 69 1,.lit 70 4,.lit 73 0,.lit 52 1,.alu .add 77 65 65,.alu .add 78 77 69,
   .alu .lt 79 52 78]
def double : List Op := [.alu .add 52 52 52,.alu .lt 79 52 78]
def grow := Cmd.loop 79 (block double)
def finish : Op := .alu .sub 76 52 77
def pad := Cmd.loop 76 (.seq (block emit) (.op (.alu .sub 76 76 69)))
def algorithm := Cmd.seq (block init) (.seq grow (.seq (.op finish) (.seq pad code)))

def height (r : ℕ) := (r*2).log2+1
def total (r : ℕ) := 2^(height r)
def count (r : ℕ) := total r-r*2

theorem enough (r : ℕ) : r*2<total r := Nat.lt_log2_self
theorem small (hr : 0<r) : total r≤4*r := by
  have h := Nat.log2_self_le (show r*2≠0 by omega)
  unfold total height;rw [Nat.pow_succ];omega

structure Growth (s : State b) (r k : ℕ) : Prop where
  current : s.reg 52=word b (2^k)
  last : s.reg 77=word b (r*2)
  limit : s.reg 78=word b (r*2+1)
  flag : s.reg 79=word b (if 2^k<r*2+1 then 1 else 0)

theorem grow_exec {s : State b} {k : ℕ} (g : Growth s r k) (le : k≤height r) (hr : 0<r)
    (fit : total r<2^b) :
    ∃ t, Exec grow s (4*(height r-k)+1) t ∧ t.reg 52=word b (total r) ∧
      t.reg 77=word b (r*2) ∧ t.mem=s.mem ∧
      ∀ i : Reg, i≠52 → i≠79 → t.reg i=s.reg i := by
  have cap := enough r
  by_cases eq : k=height r
  · subst k
    rw [Nat.sub_self,Nat.mul_zero,Nat.zero_add]
    exact ⟨s,.stop (g.flag.trans (by rw [ite_eq_right (show ¬2^height r<r*2+1 by exact Nat.not_lt.mpr cap)])),
      g.current,g.last,rfl,fun _ _ _ => rfl⟩
  have lit : 2^k<r*2+1 := by
    have h : k≤(r*2).log2 := by unfold height at *;omega
    have e := (Nat.le_log2 (show r*2≠0 by omega)).mp h
    omega
  have pass : s.reg 79≠word b 0 := by rw [g.flag,ite_eq_left lit];exact Trials.nz (by omega)
  have next : Growth (execute double s) r (k+1) := by
    have fresh : Bin.eval .add (s.reg 52) (s.reg 52) = word b (2^(k+1)) := by
      rw [g.current,Parser.add,Nat.pow_succ,Nat.mul_two]
    refine ⟨fresh,g.last,g.limit,?_⟩
    change Bin.eval .lt (Bin.eval .add (s.reg 52) (s.reg 52)) (s.reg 78)=_
    rw [fresh,g.limit,Trials.lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
      (show k+1≤height r by omega)) fit) (by omega)]
  obtain ⟨t,go,cur,last,mem,save⟩ := grow_exec next (by omega) hr fit
  rw [show 4*(height r-k)+1=1+double.length+1+(4*(height r-(k+1))+1) by
      rw [show double.length=2 by rfl];omega]
  refine ⟨t,.more pass (block_exec _ _) go,cur,last,mem,?_⟩
  intro i x y
  rw [save i x y]
  simp [double,execute_cons,execute_nil,Op.exec,State.put_ne _ _ x,State.put_ne _ _ y]
termination_by height r-k
decreasing_by omega

theorem pad_exec (pins : Pins s p n a u v r d q w)
    (amount : s.reg 76=word b m) (zero : s.reg 73=word b 0) (fit : d+2*m<2^b) :
    ∃ t, Exec pad s (8*m+1) t ∧ Pins t p n a u v r (d+2*m) (q+m*w) w ∧
      Parser.Frame s t d (2*m) ∧ Image t d q w (List.replicate m 0) := by
  induction m generalizing d q s with
  | zero =>
    simp only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    exact ⟨s,.stop amount,pins,fun _ _ => rfl,trivial⟩
  | succ m ih =>
    let y := execute emit s
    let z := (Op.alu .sub 76 76 69).exec y
    obtain ⟨post,frame,cell,ptr⟩ := output pins zero (by omega)
    have yp : Pins z p n a u v r (d+2) (q+w) w :=
      ⟨post.src,post.rem,post.base,post.left,post.right,post.rows,post.out,
       post.header,post.stride,post.one,post.four⟩
    have rem : z.reg 76=word b m := by
      change Bin.eval .sub (s.reg 76) (s.reg 69)=_
      rw [amount,pins.one,Parser.sub (by omega) (by omega),Nat.add_sub_cancel]
    obtain ⟨t,rest,last,fr,data⟩ := ih yp rem zero (by omega)
    have nz : s.reg 76≠word b 0 := by rw [amount];exact Emit.nz (by omega) (by omega)
    rw [show 8*(m+1)+1=1+(emit.length+1)+1+(8*m+1) by
        rw [show emit.length=5 by rfl];omega,
      show d+2*(m+1)=d+2+2*m by omega,
      show q+(m+1)*w=q+w+m*w by rw [Nat.succ_mul];omega,List.replicate_succ]
    exact ⟨t,.more nz (.seq (block_exec _ _) .op) rest,last,
      fun i hi => (fr i (by omega)).trans (frame i (by omega)),
      (fr _ (.inl (by rw [word_exact (by omega)];omega))).trans cell,
      (fr _ (.inl (by rw [word_exact (by omega)];omega))).trans ptr,data⟩

end WMI.Search.Cuts
