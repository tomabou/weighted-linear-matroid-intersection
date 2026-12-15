import WMI.CostReducedInitData
import WMI.PackedRows
import WMI.PackedWalk

/-! Explicit bounded clear above the prepared objectives. The very-wide
selector previously used arbitrary scratch, so no cell is assumed
initially zero. Only the ordinary compact tables are cleared. -/
namespace WMI.Cost.WideOuter.Reduced.Clear
open WMI.RAM WMI.Packed.Walk WMI.Cold
variable {b p n : ℕ} {s : State b}

def body : List Op := [.store 150 153,.alu .add 150 150 152,.alu .sub 151 151 152]
def code := Cmd.loop 151 (block body)

structure Args (s : State b) (p n : ℕ) : Prop where
  ptr : s.reg 150=word b p
  count : s.reg 151=word b n
  one : s.reg 152=word b 1
  zero : s.reg 153=word b 0

theorem exec (A : Args s p n) (nf : n<2^b) (hf : p+n≤2^b) :
    ∃ t, Exec code s (1+5*n) t ∧
      (∀ z : Word b, z.val<p ∨ p+n≤z.val → t.mem z=s.mem z) ∧
      ∀ j<n, t.mem (word b (p+j))=word b 0 := by
  induction n generalizing p s with
  | zero =>
    exact ⟨s,.stop A.count,fun _ _ => rfl,fun _ hz => False.elim (Nat.not_lt_zero _ hz)⟩
  | succ n ih =>
    let u := execute body s
    have um : u.mem=(s.write (word b p) (word b 0)).mem := by
      change (s.write (s.reg 150) (s.reg 153)).mem=_
      rw [A.ptr,A.zero]
    have C : Args u (p+1) n := by
      refine ⟨?_,?_,A.one,A.zero⟩
      · change Bin.eval .add (s.reg 150) (s.reg 152)=_
        rw [A.ptr,A.one,wAdd]
      · change Bin.eval .sub (s.reg 151) (s.reg 152)=_
        rw [A.count,A.one,wSub nf (by omega)]
        rfl
    obtain ⟨t,ht,fr,hz⟩ := ih C (by omega) (by omega)
    refine ⟨t,?_,?_,?_⟩
    · rw [show 1+5*(n+1)=1+body.length+1+(1+5*n) by simp [body];omega]
      exact .more (A.count ▸ wNonzero nf (Nat.succ_pos _)) (block_exec _ _) ht
    · intro a ha
      have ne : a≠word b p := by
        intro E
        rw [E,word_exact (by omega)] at ha
        omega
      rw [fr _ (by omega),um,State.write_ne _ _ ne]
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero,fr _ (.inl (by rw [word_exact (by omega)];omega)),um,State.write_eq]
      | succ j =>
        simpa [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1] using hz j (by omega)

theorem saved (z : Reg) (h : 153<z.val) : WMI.Packed.Rows.saves z code=true := by
  have no (j : Reg) (hj : j.val≤153) : z≠j := by intro x;rw [x] at h;omega
  simp [code,body,block,WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,
    no 150 (by decide),no 151 (by decide)]

end WMI.Cost.WideOuter.Reduced.Clear

