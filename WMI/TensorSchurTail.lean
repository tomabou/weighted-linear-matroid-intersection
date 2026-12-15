import WMI.TensorSchurTile

/-! Native header from the actual group width and valid-lane count to the
last selected packet of each copied upper row. -/
namespace WMI.TensorPrune.SchurTile
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost.ProfileDriver
variable {F : Type} [Field F] {b q : ℕ} {s : State b}

def tailPrep (q : ℕ) : List Op :=
  [.lit 253 1,.mov 240 182,.mov 241 234,.mov 251 163,.lit 245 q,
    .alu .mul 252 181 245,.alu .sub 244 181 253,.alu .mul 244 244 245,.alu .add 239 117 244]

def tailCode (e : F ≃ Fin q) : Cmd := .seq (block (tailPrep q)) (TailRows.scan e)

omit [Field F] in
theorem prepare_tail {dst width valid L k : ℕ}
    (hD : s.reg 117=word b dst) (hW : s.reg 181=word b width) (hV : s.reg 182=word b valid)
    (hL : s.reg 234=word b L) (hK : s.reg 163=word b k) (hWf : width<2^b) (hWp : 0<width) :
    let u := execute (tailPrep q) s
    TailRows.Args u (dst+(width-1)*q) valid L (width*q) k ∧ u.mem=s.mem := by
  intro u
  have h252 : u.reg 252=word b (width*q) := by
    change Bin.eval .mul (s.reg 181) (word b q) = _
    rw [hW,wMul]
  have h239 : u.reg 239=word b (dst+(width-1)*q) := by
    change Bin.eval .add (s.reg 117)
      (Bin.eval .mul (Bin.eval .sub (s.reg 181) (word b 1)) (word b q))=_
    rw [hD,hW,wSub hWf (by omega),wMul,wAdd]
  exact ⟨⟨⟨h239,hV,hL⟩,hK,h252,rfl⟩,rfl⟩

theorem tail_saves (e : F ≃ Fin q) {r : Reg}
    (h : r.val<239 ∨ 253<r.val) : Rows.saves r (tailCode e)=true := by
  have hn (a : Reg) (ha : 239≤a.val ∧ a.val≤253) : r≠a := by
    intro E
    rw [E] at h
    omega
  simp [tailCode,tailPrep,TailRows.scan,TailRows.bump,block,Rows.saves,Rows.silent,
    Tail.saves e r (by omega),hn 239 (by decide),hn 240 (by decide),hn 241 (by decide),
    hn 244 (by decide),hn 245 (by decide),hn 251 (by decide),hn 252 (by decide),hn 253 (by decide)]

end WMI.TensorPrune.SchurTile
