import WMI.PivotPanelWalk

/-!
# Division-free runtime packet and lane from an entering label
The number of iterations is at most the number of resident packets, rather
than the number of original columns. This can be charged to a full packed
pivot, which already visits its packets. There is no division instruction
or per-instance quotient advice.
-/
namespace WMI.Packed.Locate
open WMI.RAM WMI.Packed.Walk
variable {b L n : ℕ} {s : State b}

def setup : List Op :=
  [.lit 239 0,.mov 240 93,.lit 241 1,.alu .sub 243 252 241,.alu .lt 242 243 240]

def more : List Op :=
  [.alu .sub 240 240 252,.alu .add 239 239 241,.alu .lt 242 243 240]

def code : Cmd := .seq (block setup) (.loop 242 (block more))

private theorem compare {a b' : ℕ} (ha : a<2^b) (hb : b'<2^b) :
    Bin.eval .lt (word b a) (word b b') = word b (if a<b' then 1 else 0) := by
  rw [Bin.eval,word_exact ha,word_exact hb]

structure Ready (s : State b) (L rem count : ℕ) : Prop where
  quotient : s.reg 239 = word b count
  remainder : s.reg 240 = word b rem
  one : s.reg 241 = word b 1
  keep : s.reg 242 = word b (if L-1 < rem then 1 else 0)
  limit : s.reg 243 = word b (L-1)
  radix : s.reg 252 = word b L

private theorem loop_exec {k rem a : ℕ}
    (hl : 0<L) (hL : L<2^b) (hr : rem<L) (hf : k*L+rem < 2^b)
    (H : Ready s L (k*L+rem) a) :
    ∃ t, Exec (.loop 242 (block more)) s (1+5*k) t ∧
      t.reg 239 = word b (a+k) ∧ t.reg 240 = word b rem ∧ t.mem=s.mem := by
  induction k generalizing a s with
  | zero =>
    have h : s.reg 242 = word b 0 := by
      rw [H.keep,Nat.zero_mul,Nat.zero_add,ite_eq_right (by omega)]
    exact ⟨s,.stop h,by simpa using H.quotient,by simpa using H.remainder,rfl⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hf
    have hr' : (k+1)*L+rem-L=k*L+rem := by rw [Nat.succ_mul]; omega
    have hNZ : s.reg 242 ≠ word b 0 := by
      rw [H.keep,Nat.succ_mul,ite_eq_left (by omega)]
      exact wNonzero (by omega : 1<2^b) (by decide)
    let u := execute more s
    have hu : u.reg 240 = word b (k*L+rem) := by
      change Bin.eval .sub (s.reg 240) (s.reg 252) = _
      rw [H.remainder,H.radix,wSub (by rwa [Nat.succ_mul]) (by rw [Nat.succ_mul]; omega),hr']
    have hc : u.reg 239 = word b (a+1) := by
      change Bin.eval .add (s.reg 239) (s.reg 241) = _
      rw [H.quotient,H.one,wAdd]
    have hh : u.reg 242 = word b (if L-1<k*L+rem then 1 else 0) := by
      change Bin.eval .lt (s.reg 243) (u.reg 240) = _
      rw [H.limit,hu,compare (by omega) (by omega)]
    obtain ⟨t,he,hQ,hR,hm⟩ := ih (by omega) ⟨hc,hu,H.one,hh,H.limit,H.radix⟩
    have ex : Exec (.loop 242 (block more)) s (1+5*(k+1)) t := by
      rw [show 1+5*(k+1)=1+more.length+1+(1+5*k) by simp [more]; omega]
      exact .more hNZ (block_exec _ _) he
    exact ⟨t,ex,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hQ,hR,hm⟩

/-- Input r93 = permanent column label, r252 = packed frequency.
Outputs r239 = packet and r240 = lane. -/
theorem locate_exec (hr : s.reg 93 = word b n) (hl : s.reg 252=word b L)
    (hL : 0<L) (hfit : L<2^b) (hf : n<2^b) :
    ∃ t, Exec code s (6+5*(n/L)) t ∧
      t.reg 239 = word b (n/L) ∧ t.reg 240=word b (n%L) ∧ t.mem=s.mem := by
  let u := execute setup s
  have hlim : u.reg 243 = word b (L-1) := by
    change Bin.eval .sub (s.reg 252) (word b 1) = _
    rw [hl,wSub hfit (by omega)]
  have hflag : u.reg 242 = word b (if L-1<n then 1 else 0) := by
    change Bin.eval .lt (u.reg 243) (s.reg 93) = _
    rw [hlim,hr,compare (by omega) hf]
  have eq : (n/L)*L+n%L=n := by rw [Nat.mul_comm (n/L),Nat.div_add_mod]
  have H : Ready u L ((n/L)*L+n%L) 0 := by
    rw [eq]
    exact ⟨rfl,hr,rfl,hflag,hlim,hl⟩
  obtain ⟨t,he,hQ,hR,hm⟩ := loop_exec hL hfit (Nat.mod_lt _ hL) (by rwa [eq]) H
  refine ⟨t,?_,by simpa using hQ,hR,hm⟩
  rw [show 6+5*(n/L)=setup.length+(1+5*(n/L)) by simp [setup]; omega]
  exact .seq (block_exec _ _) he

theorem covers_clock (hL : 0<L) {j n : ℕ} (hj : j < n) :
    6+5*(j/L) ≤ 5*Rows.parts n L+1 := by
  have h : j/L < Rows.parts n L := PivotCache.PanelWalk.covers hL (⟨j,hj⟩ : Fin n)
  omega

theorem saves (z : Reg) (h : z.val<239 ∨ 243<z.val) :
    Rows.saves z code = true := by
  have N (a : Reg) (hr : 239 ≤ a.val ∧ a.val ≤ 243) : z ≠ a := by
    intro e; rw [e] at h; omega
  simp [code,setup,more,block,Rows.saves,Rows.silent,N 239 (by decide),N 240 (by decide),
    N 241 (by decide),N 242 (by decide),N 243 (by decide)]

end WMI.Packed.Locate

