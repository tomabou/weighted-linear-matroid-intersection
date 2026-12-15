import WMI.TensorElimCommit

/-! Read the scalar pivot from its physical entry, then materialize the
normalized augmented row in disjoint scratch. -/
namespace WMI.TensorPrune.GaussNormalize
open WMI.RAM WMI.Packed.Walk WMI.PivotCache.Word
variable {F : Type} [Field F] {b q : ℕ} {s : State b}

def prep (q : ℕ) : List Op :=
  [.load 71 148,.alu .add 71 147 71,.load 71 71,
    .mov 68 140,.mov 69 141,.mov 73 142,.mov 64 174,.lit 67 1,.lit 70 q]
def code (q : ℕ) : Cmd := .seq (block (prep q)) ElimCommit.normalize

theorem exec (e : F ≃ Fin q) {src dst mul inv p : ℕ} {x : F} (xs : List F)
    (hsrc : s.reg 140=word b src) (hdst : s.reg 141=word b dst)
    (hn : s.reg 142=word b xs.length) (hm : s.reg 174=word b mul)
    (hi : s.reg 147=word b inv) (hp : s.reg 148=word b p)
    (hX : s.mem (word b p)=enc e b x)
    (hI : WMI.PivotCache.Append.Inverses e s inv) (hM : Table e (·*·) s mul)
    (R : ElimCommit.NormRoom b q src dst xs.length mul) (X : Cells e s src xs) :
    ∃ t, Exec (code q) s (10+11*xs.length) t ∧ Row.Frame s t dst xs.length ∧
      Cells e t dst (xs.map (x⁻¹*·)) := by
  let u := execute (prep q) s
  have hI' : u.reg 71=enc e b x⁻¹ := by
    change s.mem (Bin.eval .add (s.reg 147) (s.mem (s.reg 148)))=_
    rw [hi,hp,hX]
    simp only [enc,wAdd]
    exact hI x
  have hU : ElimCommit.NormArgs e u src dst xs.length mul x⁻¹ :=
    ⟨hsrc,hdst,hn,hm,hI',rfl,rfl⟩
  have hmem : u.mem=s.mem := rfl
  obtain ⟨t,he,hf,hC⟩ := ElimCommit.norm_exec hU R (by intro a c; rw [hmem]; exact hM a c)
    (Cells.congr hmem.symm X)
  have h : Exec (code q) s ((prep q).length+(1+11*xs.length)) t := .seq (block_exec _ _) he
  rw [show (prep q).length+(1+11*xs.length)=10+11*xs.length by simp [prep]; omega] at h
  exact ⟨t,h,hf,hC⟩

end WMI.TensorPrune.GaussNormalize
