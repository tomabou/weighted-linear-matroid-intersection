import WMI.GXPreflightPins
import WMI.CostReducedCopy

/-! # Directory relocation in charged, disjoint linear time -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Search WMI.Search.Cut WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd N ℓ : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B : Twin.Book F r n}
  {f : V E r → Bool} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}
set_option maxHeartbeats 1800000

variable {start stride : ℕ}

open WideOuter.ReducedCopy

def pointers : List Op :=
  [.mov 150 221,.mov 151 220,.lit 152 1,.alu .add 153 52 52,.mov 155 152]
def move := Cmd.seq (block pointers) WideOuter.ReducedCopy.code

theorem copied {da : ℕ} {vs : List ℕ}
    (im : Cuts.Image s da start stride vs)
    (m : ∀ i<2*vs.length, t.mem (word b (lo+i))=s.mem (word b (da+i))) :
    Cuts.Image t lo start stride vs := by
  induction vs generalizing da lo start with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at m
    refine ⟨?_,(m 1 (by omega)).trans im.2.1,ih im.2.2 ?_⟩
    · simpa only [Nat.add_zero] using (m 0 (by omega)).trans im.1
    · intro i hi
      simpa only [Nat.add_assoc] using m (2+i) (by omega)

theorem moved {C : ℕ} {vs : List ℕ}
    (hdr : s.reg 221=word b (mid lo C)) (dst : s.reg 220=word b lo)
    (count : s.reg 52=word b vs.length)
    (inside : 2*vs.length≤8*C) (room : lease lo C<2^b)
    (im : Cuts.Image s (mid lo C) start stride vs) :
    ∃ t, Exec move s (6+14*vs.length) t ∧ Cuts.Image t lo start stride vs ∧
      (∀ x : Word b, x.val<lo ∨ sorted lo C≤x.val → t.mem x=s.mem x) ∧
      (∀ j, high j ∨ j=221 ∨ j=224 ∨ j=52 ∨ 240≤j.val → t.reg j=s.reg j) := by
  have A : WideOuter.ReducedCopy.Args (execute pointers s) (mid lo C) lo 1 (2*vs.length) := by
    refine ⟨hdr,dst,rfl,?_,rfl⟩
    change Bin.eval .add (s.reg 52) (s.reg 52)=_
    rw [count,wAdd,two_mul]
  unfold lease at room
  have R : WideOuter.ReducedCopy.Room b (mid lo C) lo 1 (2*vs.length) := by
    unfold mid
    exact ⟨by intro i h;omega,by omega,by omega,by decide,by intro i h;omega⟩
  obtain ⟨t,e,m,_,h⟩ := WideOuter.ReducedCopy.copy A R
  have E : Exec move s (6+14*vs.length) t := by
    rw [show 6+14*vs.length=pointers.length+(1+7*(2*vs.length)) by simp [pointers];omega]
    exact .seq (block_exec _ _) e
  refine ⟨t,E,copied im ?_,?_,?_⟩
  · intro i hi
    simpa only [Nat.mul_one] using show
      t.mem (word b (lo+i))=s.mem (word b (mid lo C+i*1)) from h i hi
  · intro x hx
    unfold sorted at hx
    exact m x (by omega)
  · intro j hj
    apply Rank.frame E (f:=fun d => decide (150≤d.val ∧ d.val≤155)) (by decide)
    unfold high Trials.shield at hj
    simp only [Fin.ext_iff] at hj
    simp only [decide_eq_false_iff_not]
    omega

end WMI.PivotCache.Rebase.Register.Preflight
