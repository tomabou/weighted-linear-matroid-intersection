import WMI.TensorElimRAM

/-! Read the coefficient of the current augmented row from its actual
pivot column, then reduce by the normalized augmented pivot row. -/
namespace WMI.TensorPrune.GaussReduce
open WMI.RAM WMI.Packed.Walk WMI.PivotCache.Word
variable {F : Type} [Field F] {b q : ℕ} {s : State b}

def prep (q : ℕ) : List Op :=
  [.alu .add 173 140 143,.load 173 173,.mov 170 140,.mov 171 141,
    .mov 172 142,.mov 174 144,.mov 175 145,.lit 176 q]
def code (q : ℕ) : Cmd := .seq (block (prep q)) ElimRAM.code

omit [Field F] in
theorem cell {e : F ≃ Fin q} {x : ℕ} {xs : List F}
    (X : Cells e s x xs) (j : Fin xs.length) :
    s.mem (word b (x+j.val))=enc e b (xs.get j) := by
  induction xs generalizing x with
  | nil => exact j.elim0
  | cons α xs ih =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · simpa using X.1
    · have hj := ih X.2 j'
      simpa [Fin.val_succ,Nat.add_assoc,Nat.add_comm 1] using hj

theorem exec (e : F ≃ Fin q) {x p times minus d : ℕ}
    (X V : List F) (j : Fin X.length)
    (hX : X.length=d) (hV : V.length=d)
    (hx : s.reg 140=word b x) (hp : s.reg 141=word b p)
    (hn : s.reg 142=word b d) (hj : s.reg 143=word b j.val)
    (ht : s.reg 144=word b times) (hs : s.reg 145=word b minus)
    (hm : Table e (·*·) s times) (hS : Table e (·-·) s minus)
    (hR : ElimRAM.Room b q x p d times minus)
    (hCX : Cells e s x X) (hCV : Cells e s p V) :
    ∃ t, Exec (code q) s (9+17*d) t ∧ Row.Frame s t x d ∧
      Cells e t x (List.zipWith (fun a v => a-(X.get j)*v) X V) := by
  let u := execute (prep q) s
  have hCoef : u.reg 173=enc e b (X.get j) := by
    change s.mem (Bin.eval .add (s.reg 140) (s.reg 143))=_
    rw [hx,hj,wAdd]
    exact cell hCX j
  have hU : ElimRAM.Args e u x p q d times minus (X.get j) :=
    ⟨hx,hp,hn,hCoef,ht,hs,rfl⟩
  have hu : u.mem=s.mem := rfl
  obtain ⟨t,he,hf,_,hc⟩ := ElimRAM.line e (X.get j) hU hR
    (by intro a z; rw [hu]; exact hm a z) (by intro a z; rw [hu]; exact hS a z)
    X V hX hV (Cells.congr hu.symm hCX) (Cells.congr hu.symm hCV)
  have h : Exec (code q) s ((prep q).length+(1+17*d)) t := .seq (block_exec _ _) he
  rw [show (prep q).length+(1+17*d)=9+17*d by simp [prep]; omega] at h
  exact ⟨t,h,hf,hc⟩

end WMI.TensorPrune.GaussReduce
