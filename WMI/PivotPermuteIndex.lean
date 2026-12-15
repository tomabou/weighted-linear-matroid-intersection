import WMI.PivotPermuteLookup

/-! Construct the read-only Step inverse map from the physical-to-permanent
order tape. The inverse is derived by one store per physical position,
leaving the sorted order tape unchanged. Work is independent of pivots. -/
namespace WMI.PivotCache.Position
open WMI.RAM WMI.Packed WMI.Packed.Walk

variable {b n fwd inv : ℕ} {s t : State b} {P : Fin n ≃ Fin n}

def Forward (s : State b) (p : ℕ) (P : Fin n ≃ Fin n) : Prop :=
  ∀ i : Fin n, s.mem (word b (p+i.val)) = word b (P i).val

def start : List Op := [.lit 96 0,.lit 98 1]
def writeOne : List Op :=
  [.load 93 95,.alu .add 94 99 93,.store 94 96,
   .alu .add 95 95 98,.alu .add 96 96 98,.alu .sub 97 97 98]
def scan : Cmd := .loop 97 (block writeOne)
def init : Cmd := .seq (block start) scan

structure Ready (s : State b) (fwd inv p k : ℕ) : Prop where
  next : s.reg 95 = word b (fwd+p)
  pos : s.reg 96 = word b p
  remaining : s.reg 97 = word b k
  one : s.reg 98 = word b 1
  dst : s.reg 99 = word b inv

structure Room (b fwd inv n : ℕ) : Prop where
  sourceFit : fwd+n ≤ 2^b
  inverseFit : inv+n ≤ 2^b
  separate : fwd+n ≤ inv ∨ inv+n ≤ fwd
  countFit : n < 2^b

def Prefix (s : State b) (inv p : ℕ) (P : Fin n ≃ Fin n) : Prop :=
  ∀ x : Fin n, (P.symm x).val < p →
    s.mem (word b (inv+x.val)) = word b (P.symm x).val

def Outside (s t : State b) (inv n : ℕ) : Prop :=
  ∀ a : Word b, a.val < inv ∨ inv+n ≤ a.val → t.mem a=s.mem a

theorem scan_exec {p k : ℕ} (A : Ready s fwd inv p k) (R : Room b fwd inv n)
    (d : p+k=n) (H : Forward s fwd P) (pre : Prefix s inv p P) :
    ∃ t, Exec scan s (1+8*k) t ∧ Image t inv P ∧ Forward t fwd P ∧ Outside s t inv n := by
  induction k generalizing p s with
  | zero =>
    refine ⟨s,.stop A.remaining,⟨R.inverseFit,?_⟩,H,fun _ _=>rfl⟩
    intro x
    exact pre x (by have := (P.symm x).isLt;omega)
  | succ k ih =>
    let u := execute writeOne s
    let i : Fin n := ⟨p,by omega⟩
    let y := P i
    have cl : k+1 < 2^b := (show k+1 ≤ n by omega).trans_lt R.countFit
    have mem : u.mem = (s.write (word b (inv+y.val)) (word b p)).mem := by
      change (s.write (Bin.eval .add (s.reg 99) (s.mem (s.reg 95))) (s.reg 96)).mem = _
      rw [A.dst,A.next,A.pos,H i,wAdd]
    have F : Outside s u inv n := by
      intro z hz
      rw [mem,State.write_ne]
      intro eq
      have hy := y.isLt
      have hf := R.inverseFit
      rw [eq,word_exact (by omega)] at hz
      omega
    have H' : Forward u fwd P := by
      intro j
      have hj := j.isLt
      have fs := R.sourceFit
      have sep := R.separate
      rw [F _ (by rw [word_exact (by omega)];omega)]
      exact H j
    have B : Ready u fwd inv (p+1) k := by
      refine ⟨?_,?_,?_,A.one,A.dst⟩
      · change Bin.eval .add (s.reg 95) (s.reg 98) = _
        rw [A.next,A.one,wAdd,Nat.add_assoc]
      · change Bin.eval .add (s.reg 96) (s.reg 98) = _
        rw [A.pos,A.one,wAdd]
      · change Bin.eval .sub (s.reg 97) (s.reg 98) = _
        rw [A.remaining,A.one,wSub cl (by omega)]
        rfl
    have post : Prefix u inv (p+1) P := by
      intro x h
      have hy : (P.symm y).val=p := by simp [y,i]
      by_cases know : (P.symm x).val < p
      · have hl : x≠y := fun e => by rw [e,hy] at know;omega
        have ne : word b (inv+x.val)≠word b (inv+y.val) := by
          intro eq
          have a := congrArg Fin.val eq
          have hb := R.inverseFit
          have hx := x.isLt
          have ha := y.isLt
          rw [word_exact (by omega),word_exact (by omega)] at a
          exact hl (Fin.ext (by omega))
        rw [mem,State.write_ne _ _ ne]
        exact pre x know
      · have eq : x=y := P.symm.injective (Fin.ext (by omega))
        rw [eq,mem,State.write_eq,hy]
    obtain ⟨t,run,I,forw,T⟩ := ih B (by omega) H' post
    refine ⟨t,?_,I,forw,fun z hz => (T z hz).trans (F z hz)⟩
    rw [show 1+8*(k+1) = 1+writeOne.length+1+(1+8*k) by simp [writeOne];omega]
    exact .more (A.remaining ▸ wNonzero cl (by omega)) (block_exec _ _) run

theorem make_inverse (hf : s.reg 95=word b fwd) (hi : s.reg 99=word b inv)
    (hn : s.reg 97=word b n) (R : Room b fwd inv n) (H : Forward s fwd P) :
    ∃ t, Exec init s (3+8*n) t ∧ Image t inv P ∧ Forward t fwd P ∧ Outside s t inv n := by
  let u := execute start s
  have A : Ready u fwd inv 0 n := ⟨hf,rfl,hn,rfl,hi⟩
  obtain ⟨t,run,I,V,F⟩ := scan_exec A R (by simp) (show Forward u fwd P from H)
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  refine ⟨t,?_,I,V,F⟩
  rw [show 3+8*n=2+(1+8*n) by omega]
  exact .seq (block_exec _ _) run

theorem init_saves (z : Reg) (h : z.val < 93 ∨ z=99 ∨ 99 < z.val) :
    Rows.saves z init = true := by
  have ne (j : Reg) (lo : 93 ≤ j.val) (hi : j.val < 99) : z≠j := by
    intro eq; subst j
    rcases h with h|h|h
    · omega
    · subst z; contradiction
    · omega
  simp [init,start,scan,writeOne,block,Rows.saves,Rows.silent,ne 93 (by decide) (by decide),
    ne 94 (by decide) (by decide),ne 95 (by decide) (by decide),ne 96 (by decide) (by decide),
    ne 97 (by decide) (by decide),ne 98 (by decide) (by decide)]

end WMI.PivotCache.Position
