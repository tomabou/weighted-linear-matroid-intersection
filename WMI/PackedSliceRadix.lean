import WMI.PivotCrossCaller

/-! # Constant-time lookup of unaligned Step endpoints
A single linear pass produces the packet/lane coordinates of every
priority position. The loop is division-free and emits exactly two
words per position. Crossing selectors can then read either endpoint
with one affine address instead of dividing inside every small cut.
-/
namespace WMI.Packed.Slice
open WMI.RAM WMI.Packed.Walk WMI.PivotCache
variable {b addr n L i : ℕ} {s t : State b}

def radixBoot : List Op := [.lit 239 0,.lit 240 0,.lit 241 1]

def radixBody : List Op :=
  [.store 236 239,.alu .add 236 236 241,.store 236 240,.alu .add 236 236 241,
   .alu .add 240 240 241,.alu .eq 242 240 238,.alu .mul 243 242 238,
   .alu .sub 240 240 243,.alu .add 239 239 242,.alu .sub 237 237 241]

def radix : Cmd := .seq (block radixBoot) (.loop 237 (block radixBody))

def Coordinate (s : State b) (addr n L i : ℕ) : Prop :=
  ∀ j<n, s.mem (word b (addr+2*j))=word b ((i+j)/L) ∧
    s.mem (word b (addr+2*j+1))=word b ((i+j)%L)

structure RadixArgs (s : State b) (addr n L i : ℕ) : Prop where
  ptr : s.reg 236=word b addr
  left : s.reg 237=word b n
  lanes : s.reg 238=word b L
  quot : s.reg 239=word b (i/L)
  rem : s.reg 240=word b (i%L)
  one : s.reg 241=word b 1

private theorem div_step (hL : 0<L) :
    (i+1)/L=i/L+(if i%L+1=L then 1 else 0) ∧
      (i+1)%L=(i%L+1)-(if i%L+1=L then 1 else 0)*L := by
  have h := Nat.mod_lt i hL
  have E : i+1=L*(i/L)+(i%L+1) := by have := Nat.div_add_mod i L; omega
  by_cases he : i%L+1=L
  · have eq : i+1=L*(i/L+1) := by rw [Nat.mul_succ];omega
    rw [eq,Nat.mul_div_cancel_left _ hL,Nat.mul_mod_right,ite_eq_left he,he,Nat.one_mul,Nat.sub_self]
    exact ⟨rfl,rfl⟩
  · have hrem : i%L+1<L := by omega
    have hq : (i+1)/L=i/L := calc
      _ = (L*(i/L)+(i%L+1))/L := congrArg (fun z : ℕ => z/L) E
      _ = _ := by rw [Nat.mul_add_div hL,Nat.div_eq_of_lt hrem,Nat.add_zero]
    have hr : (i+1)%L=i%L+1 := calc
      _ = (L*(i/L)+(i%L+1))%L := congrArg (fun z : ℕ => z%L) E
      _ = _ := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hrem]
    exact ⟨by simpa [he] using hq,by simpa [he] using hr⟩

private theorem next_radix (A : RadixArgs s addr (n+1) L i)
    (hL : 0<L) (hLf : L<2^b) (hn : n+1<2^b) :
    RadixArgs (execute radixBody s) (addr+2) n L (i+1) := by
  let flag := if i%L+1=L then 1 else 0
  have hg : i%L+1≤L := Nat.succ_le_of_lt (Nat.mod_lt _ hL)
  have hflag :
      Bin.eval .eq (word b (i%L+1)) (word b L)=word b flag := by
    change word b (if (word b (i%L+1)).val=(word b L).val then 1 else 0)=_
    rw [word_exact (hg.trans_lt hLf),word_exact hLf]
  have hd := div_step (i:=i) hL
  refine ⟨?_,?_,A.lanes,?_,?_,A.one⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 236) (s.reg 241)) (s.reg 241)=_
    rw [A.ptr,A.one,wAdd,wAdd]
  · change Bin.eval .sub (s.reg 237) (s.reg 241)=_
    rw [A.left,A.one,wSub hn (by omega)]
    rfl
  · change Bin.eval .add (s.reg 239)
      (Bin.eval .eq (Bin.eval .add (s.reg 240) (s.reg 241)) (s.reg 238))=_
    rw [A.quot,A.rem,A.one,A.lanes,wAdd,hflag,wAdd,hd.1]
  · change Bin.eval .sub (Bin.eval .add (s.reg 240) (s.reg 241))
      (Bin.eval .mul (Bin.eval .eq (Bin.eval .add (s.reg 240) (s.reg 241)) (s.reg 238)) (s.reg 238))=_
    rw [A.rem,A.one,A.lanes,wAdd,hflag,wMul,wSub (hg.trans_lt hLf) ?_,hd.2]
    by_cases he : i%L+1=L <;> simp [flag,he]

private theorem radix_mem (A : RadixArgs s addr n L i) :
    (execute radixBody s).mem =
      ((s.write (word b addr) (word b (i/L))).write (word b (addr+1)) (word b (i%L))).mem := by
  change ((s.write (s.reg 236) (s.reg 239)).write (Bin.eval .add (s.reg 236) (s.reg 241)) (s.reg 240)).mem = _
  rw [A.ptr,A.quot,A.one,A.rem,wAdd]

private theorem radixLoop (A : RadixArgs s addr n L i) (hL : 0<L) (hLf : L<2^b)
    (hn : n<2^b) (hm : addr+2*n≤2^b) :
    ∃ t, Exec (.loop 237 (block radixBody)) s (1+12*n) t ∧
      Coordinate t addr n L i ∧ Gather.Outside s t addr (2*n) := by
  induction n generalizing s addr i with
  | zero =>
    exact ⟨s,.stop A.left,fun _ h => False.elim (Nat.not_lt_zero _ h),fun _ _ => rfl⟩
  | succ n ih =>
    let u := execute radixBody s
    have mem := radix_mem A
    have hA := next_radix A hL hLf hn
    rw [Nat.mul_succ] at hm
    obtain ⟨t,he,I,fr⟩ := ih hA (by omega) (by omega)
    have hp : (word b addr).val=addr := word_exact (by omega)
    have hp' : (word b (addr+1)).val=addr+1 := word_exact (by omega)
    have sep : word b addr≠word b (addr+1) := by
      intro e
      have hv := congrArg Fin.val e
      rw [hp,hp'] at hv
      omega
    have go : Exec (.loop 237 (block radixBody)) s (1+12*(n+1)) t := by
      rw [show 1+12*(n+1)=1+radixBody.length+1+(1+12*n) by simp [radixBody];omega]
      exact .more (A.left ▸ wNonzero hn n.succ_pos) (block_exec _ _) he
    refine ⟨t,go,?_,?_⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.mul_zero,Nat.add_zero]
        refine ⟨?_,?_⟩
        · rw [fr _ (Or.inl (by rw [hp];omega)),mem,State.write_ne _ _ sep,State.write_eq]
        · rw [fr _ (Or.inl (by rw [hp'];omega)),mem,State.write_eq]
      | succ j =>
        have I' := I j (by omega)
        have h₁ : addr+2*(j+1)=addr+2+2*j := by omega
        have h₂ : i+(j+1)=i+1+j := by omega
        rwa [h₁,h₂]
    · intro a ha
      change a.val<addr ∨ addr+2*(n+1)≤a.val at ha
      rw [fr _ (by omega),mem,State.write_ne _ _ (by intro e;rw [e,hp'] at ha;omega),
        State.write_ne _ _ (by intro e;rw [e,hp] at ha;omega)]

theorem radix_exec (a : s.reg 236=word b addr) (n' : s.reg 237=word b n)
    (l : s.reg 238=word b L) (hL : 0<L) (hLf : L<2^b) (hn : n<2^b)
    (hm : addr+2*n≤2^b) :
    ∃ t, Exec radix s (4+12*n) t ∧ Coordinate t addr n L 0 ∧ Gather.Outside s t addr (2*n) := by
  have A : RadixArgs (execute radixBoot s) addr n L 0 := ⟨a,n',l,by rw [Nat.zero_div];rfl,by rw [Nat.zero_mod];rfl,rfl⟩
  obtain ⟨t,he,I,fr⟩ := radixLoop A hL hLf hn hm
  refine ⟨t,?_,I,fr⟩
  rw [show 4+12*n=radixBoot.length+(1+12*n) by simp [radixBoot];omega]
  exact .seq (block_exec _ _) he

end WMI.Packed.Slice

