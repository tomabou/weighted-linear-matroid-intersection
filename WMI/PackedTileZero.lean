import WMI.PackedTileAccumulate
import WMI.PivotBank

/-! Cold zcode accumulator for the complete tiled product. The finite-field
zcode code receives an all-one plane, not necessarily the first plane.
Other planes are cleared. No input words or inactive lane contents are
read, and no memory outside the original result rectangle is written. -/
namespace WMI.Packed.Tile.Zero
open WMI.RAM WMI.Packed.Walk WMI.PivotCache
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
variable {F : Type} [Field F] {b q p w addr n : ℕ} {s t : State b} {e : F ≃ Fin q}

def regs (zcode q : ℕ) : List Reg :=
  (List.range q).map (fun i => if i=zcode then 35 else 34)

def decrement : List Op := [.alu .sub 32 32 89]
def loop (zcode q : ℕ) := Cmd.loop 32 (.seq (block (Bank.dump (regs zcode q))) (block decrement))
def prep : List Op :=
  [.lit 34 0,.lit 89 1,.alu .sub 35 34 89,.mov 90 245,.alu .mul 32 240 242]
def code (e : F ≃ Fin q) := Cmd.seq (block prep) (loop (e 0).val q)

structure Ready (s : State b) (addr n : ℕ) : Prop where
  dest : Bank.At s addr
  count : s.reg 32=word b n
  clear : s.reg 34=word b 0
  full : s.reg 35=word b (2^b-1)

structure Ports (s : State b) (addr p w : ℕ) : Prop where
  dst : s.reg 245=word b addr
  rows : s.reg 240=word b p
  cols : s.reg 242=word b w

def ticks (p w q : ℕ) := 6+(2*q+3)*(p*w)

private theorem regs_safe (zcode q : ℕ) : Bank.Safe (regs zcode q) := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  split <;> decide

private theorem dump_len (xs : List Reg) : (Bank.dump xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons r rs ih => simp only [Bank.dump,List.length_cons,ih];omega

private theorem dump_saves (xs : List Reg) (z : Reg) (h : z≠90) :
    Rows.saves z (block (Bank.dump xs))=true := by
  induction xs with
  | nil => rfl
  | cons r rs ih => simp [Bank.dump,block,Rows.saves,Rows.silent,h,ih]

private theorem dump_cursor (xs : List Reg) (R : Bank.At s addr) :
    Bank.At (execute (Bank.dump xs) s) (addr+xs.length) := by
  induction xs generalizing s addr with
  | nil => exact R
  | cons r rs ih =>
    let u := s.write (s.reg 90) (s.reg r)
    let v := u.put 90 (Bin.eval .add (s.reg 90) (s.reg 89))
    have vR : Bank.At v (addr+1) := by
      refine ⟨R.1,?_⟩
      change Bin.eval .add (s.reg 90) (s.reg 89)=_
      rw [R.2,R.1,wAdd]
    have tR := ih vR
    change Bank.At (execute (Bank.dump rs) v) (addr+(rs.length+1))
    rw [show addr+(rs.length+1)=addr+1+rs.length by omega]
    exact tR

private theorem read_archive {z : State b} {xs : List Reg} (A : Bank.Archive s z addr xs)
    (i : ℕ) (hi : i<xs.length) : z.mem (word b (addr+i))=s.reg xs[i] := by
  induction xs generalizing addr i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons x xs ih =>
    cases i with
    | zero => simpa using A.1
    | succ i =>
      have h := ih A.2 i (by simpa using hi)
      simpa only [Nat.succ_eq_add_one,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 _] using h

private theorem plane_at (zcode q j : ℕ) (hi : j<q) :
    (regs zcode q)[j]'(by simpa [regs] using hi)=(if j=zcode then 35 else 34) := by
  simp [regs]

theorem saves (zcode q : ℕ) (z : Reg) (hz : z≠32 ∧ z≠34 ∧ z≠35 ∧ z≠89 ∧ z≠90) :
    Rows.saves z (.seq (block prep) (loop zcode q))=true := by
  simp [prep,loop,decrement,block,Rows.saves,Rows.silent,dump_saves _ _ hz.2.2.2.2,hz.1,hz.2.1,
    hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2]

theorem high (e : F ≃ Fin q) (z : Reg) (hz : 91≤z.val) : Rows.saves z (code e)=true := by
  have ne (r : Reg) (hr : r.val<91) : z≠r := by intro eq;subst z;omega
  exact saves _ _ z ⟨ne 32 (by decide),ne 34 (by decide),ne 35 (by decide),
    ne 89 (by decide),ne 90 (by decide)⟩

private theorem run (R : Ready s addr n) (fit : addr+n*q≤2^b) (hn : n<2^b) (zcode : ℕ) :
    ∃ t, Exec (loop zcode q) s (1+(2*q+3)*n) t ∧ Gather.Outside s t addr (n*q) ∧
      ∀ i<n, ∀ j<q, t.mem (word b (addr+i*q+j)) =
        word b (if j=zcode then 2^b-1 else 0) := by
  induction n generalizing s addr with
  | zero =>
    exact ⟨s,.stop R.count,fun _ _=>rfl,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    have hf : addr+q≤2^b := by rw [Nat.succ_mul] at fit;omega
    have size : (regs zcode q).length=q := by simp [regs]
    let v := execute (Bank.dump (regs zcode q)) s
    obtain ⟨K,F⟩ := Bank.dump_exec (regs zcode q) (regs_safe _ _) R.dest (by simpa [size] using hf) (fun _ _=>rfl)
    have dl : (Bank.dump (regs zcode q)).length=2*q := (dump_len _).trans (congrArg (2*·) size)
    have hv : Exec (block (Bank.dump (regs zcode q))) s (2*q) v := by rw [← dl]; exact block_exec _ _
    have dest : Bank.At v (addr+q) := by
      simpa only [size] using dump_cursor (regs zcode q) R.dest
    let u := execute decrement v
    have nv (j : Reg) (h : j≠90) : v.reg j=s.reg j := Rows.saved hv j (dump_saves _ _ h)
    have cv : u.reg 32=word b n := by
      change Bin.eval .sub (v.reg 32) (v.reg 89)=_
      rw [nv 32 (by decide),dest.1,R.count,wSub hn (by omega)]
      rfl
    have U : Ready u (addr+q) n := ⟨dest,cv,(nv 34 (by decide)).trans R.clear,(nv 35 (by decide)).trans R.full⟩
    obtain ⟨t,E,fr,out⟩ := ih U (by rw [Nat.succ_mul] at fit;omega) (by omega)
    have step : Exec (loop zcode q) s (1+(2*q+3)*(n+1)) t := by
      rw [show 1+(2*q+3)*(n+1)=1+(2*q+1)+1+(1+(2*q+3)*n) by ring]
      exact .more (R.count ▸ wNonzero hn (by omega)) (.seq hv (block_exec _ _)) E
    refine ⟨t,step,?_,?_⟩
    · intro z hz
      have h₂ : z.val<addr+q ∨ addr+q+n*q≤z.val := by
        rw [Nat.succ_mul] at hz
        omega
      have ez : z.val<addr ∨ addr+(regs zcode q).length≤z.val := by
        rw [size]
        rw [Nat.succ_mul] at hz
        omega
      exact (fr z h₂).trans (F z ez)
    · intro i hi j hj
      cases i with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero]
        rw [fr _ (Or.inl (by rw [word_exact (by omega)];omega))]
        change v.mem (word b (addr+j))=_
        have datum := read_archive K j (by simpa [size] using hj)
        rw [plane_at zcode q j hj] at datum
        rw [datum]
        split <;> first | exact R.full | exact R.clear
      | succ i =>
        rw [show addr+(i+1)*q+j=addr+q+i*q+j by ring]
        exact out i (by omega) j hj

private theorem ready (P : Ports s addr p w) (width : 0<b) :
    Ready (execute prep s) addr (p*w) := by
  refine ⟨⟨rfl,P.dst⟩,?_,rfl,?_⟩
  · change Bin.eval .mul (s.reg 240) (s.reg 242)=_
    rw [P.rows,P.cols,wMul]
  · change Bin.eval .sub (word b 0) (word b 1)=_
    rw [Bin.eval,word_exact (Nat.two_pow_pos b),
      word_exact (by have := Nat.lt_two_pow_self (n:=b);omega : 1<2^b),Nat.zero_add]

theorem exec (P : Ports s addr p w) (width : 0<b) (fit : addr+(p*w)*q≤2^b)
    (count : p*w<2^b) (text : (code e).span<2^b) :
    ∃ t, Exec (code e) s (ticks p w q) t ∧ RAM.run (compile (code e)) (ticks p w q+1) (word b 0) s=some t ∧
      Gather.Outside s t addr (p*w*q) ∧
      (∀ lane : Fin b, Call.RowsAt e t lane addr (w*q) (0 : Matrix (Fin p) (Fin w) F)) ∧
      ∀ z : Reg, 91≤z.val → t.reg z=s.reg z := by
  obtain ⟨t,G,fr,value⟩ := run (ready P width) fit count (e 0).val
  have E : Exec (code e) s (ticks p w q) t := by
    rw [show ticks p w q=5+(1+(2*q+3)*(p*w)) by unfold ticks;omega]
    exact .seq (block_exec _ _) G
  refine ⟨t,E,E.run_compile text,fr,?_,fun z hz => Rows.saved E z (high e z hz)⟩
  intro lane i j a
  have jFit : i.val*w+j.val<p*w := Address.digit_lt i.isLt j.isLt
  have eq : addr+i.val*(w*q)+j.val*q+(e a).val=addr+(i.val*w+j.val)*q+(e a).val := by ring
  rw [hit,RowMajor.slot_word,Matrix.zero_apply,eq,value _ jFit _ (e a).isLt]
  by_cases h : (e a).val=(e 0).val
  · have eq := e.injective (Fin.ext h)
    rw [ite_eq_left h,eq,word_exact (by have := Nat.two_pow_pos b;omega),Nat.testBit_two_pow_sub_one]
    simp [lane.isLt]
  · rw [ite_eq_right h]
    have eq : a≠0 := fun eq => h (congrArg (fun v => (e v).val) eq)
    simp [eq]

end WMI.Packed.Tile.Zero
