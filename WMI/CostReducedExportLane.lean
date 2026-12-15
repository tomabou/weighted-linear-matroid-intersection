import WMI.PivotTwinDualLayout
import WMI.PackedPeek
import WMI.PivotPermuteLookup

/-! Constant-field decoding of one canonical logical column from an
arbitrarily permuted resident scalar-width packed row. -/
namespace WMI.Cost.WideOuter.Reduced.ExportLane
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.PivotCache
noncomputable section

variable {F : Type} [Field F] {b q r n p u j k : ℕ} {s t : State b}
variable {e : F ≃ Fin q} {C : Cache F r n} {P : Fin n ≃ Fin n} {hb : 1≤b}

def launch (q : ℕ) : List Op := [.mov 231 93,.lit 232 q,.lit 233 0]
def code (q : ℕ) : Cmd := .seq (block Position.code)
  (.seq (block (launch q)) (Peek.code q))

def bankAddr (u q r n : ℕ) := Start.address (Mirror.head u r) q r n
def rowAddr (u q r n i : ℕ) := bankAddr u q r n+i*(n*q)

theorem stride_one (n q : ℕ) : Rows.stride n q 1=n*q := by
  unfold Rows.stride Rows.parts
  simp

theorem cast_lane (j : Fin n) (hb : 1≤b) :
    (PlaneFlush.lane j (Nat.zero_lt_succ 0) hb : Fin b).val=0 := by
  change j.val%1=0
  omega

omit [Field F] in
theorem plane_addr (f : F) (a : ℕ) : slot (Image.codec e) (word b a) f=word b (a+(e f).val) := by
  change Bin.eval .add (word b a) (word b (e f).val)=_
  rw [wAdd]

theorem canonical (H : Bank.Suspended e (CrossBlock.permute P C) s (Nat.zero_lt_succ 0) hb g k)
    (i : Fin r) (j : Fin n) :
    let u := Bank.raw g k
    Enc (Image.codec e) s (word b (rowAddr u q r n i.val+(P.symm j).val*q))
      ⟨0,by omega⟩ (C.base i j) ∧ rowAddr u q r n i.val+(P.symm j).val*q+q≤2^b := by
  obtain ⟨v,W,_,frame⟩ := H
  intro u
  let J := P.symm j
  change Enc _ s (word b (rowAddr u q r n i.val+J.val*q)) _ _ ∧ rowAddr u q r n i.val+J.val*q+q≤2^b
  have src := W.ready.packed.base i J
  have pos : J.val/1=J.val := Nat.div_one _
  have entry := CrossBlock.permute_base (P:=P) (C:=C) i J
  have addr : rowAddr u q r n i.val+J.val*q+q≤Mirror.table u q r n 1 := by
    have a := Nat.mul_le_mul_right (n*q) (Nat.succ_le_of_lt i.isLt)
    have c := Nat.mul_le_mul_right q (Nat.succ_le_of_lt J.isLt)
    rw [Nat.succ_mul] at a c
    unfold Mirror.table Start.scratch rowAddr bankAddr
    rw [stride_one,Nat.succ_mul]
    omega
  have top := Mirror.table_end u q r n 1
  have end' := W.ready.fit
  change Bank.top u q r n 1<2^b at end'
  change _≤Bank.top u q r n 1 at top
  have Hlo : u≤bankAddr u q r n := by unfold bankAddr Start.address Start.right Mirror.head;omega
  refine ⟨?_,by omega⟩
  have L : PlaneFlush.lane J (Nat.zero_lt_succ 0) hb = (⟨0,by omega⟩:Fin b) :=
    Fin.ext (cast_lane J hb)
  change Enc (Image.codec e) v
    (word b (bankAddr u q r n+i.val*Rows.stride n q 1+(J.val/1)*q))
      (PlaneFlush.lane J (Nat.zero_lt_succ 0) hb)
      (if J.val/1<0 then (CrossBlock.permute P C).eval i J else (CrossBlock.permute P C).base i J) at src
  rw [stride_one,pos,L,ite_eq_right (Nat.not_lt_zero _),entry,Equiv.apply_symm_apply] at src
  intro f
  unfold hit
  rw [plane_addr]
  change (s.mem (word b (rowAddr u q r n i.val+J.val*q+(e f).val))).val.testBit 0=true ↔ _
  have fit : rowAddr u q r n i.val+J.val*q+(e f).val<2^b := by have := (e f).isLt;omega
  have whole : rowAddr u q r n i.val+J.val*q+(e f).val<Bank.top (Bank.raw g k) q r n 1 := by
    change _<Bank.top u q r n 1
    have := (e f).isLt
    omega
  rw [frame _ (by rw [word_exact fit];unfold rowAddr;omega) (by rw [word_exact fit];exact whole)]
  simpa only [hit,plane_addr,rowAddr] using src f

omit [Field F] in
theorem exec_cell (u : ℕ) (map : Position.Image s p P) (hp : s.reg 99=word b p)
    (b' : 0<b) (i : Fin r) (j : Fin n) (H : s.reg 93=word b j.val)
    (row : s.reg 230=word b (rowAddr u q r n i.val))
    (E : Enc (Image.codec e) s (word b (rowAddr u q r n i.val+(P.symm j).val*q)) ⟨0,b'⟩ (C.base i j))
    (fit : rowAddr u q r n i.val+(P.symm j).val*q+q≤2^b) :
    ∃ t, Exec (code q) s (9+7*q) t ∧ t.reg 234=Word.enc e b (C.base i j) ∧ t.mem=s.mem := by
  let v := execute Position.code s
  obtain ⟨run,tag,mem⟩ := Position.lookup map hp H
  let w := execute (launch q) v
  have args : Peek.Input w (rowAddr u q r n i.val) (P.symm j).val q ⟨0,b'⟩ :=
    ⟨row,tag,rfl,rfl⟩
  have old : Enc (Image.codec e) w (word b (rowAddr u q r n i.val+(P.symm j).val*q))
      ⟨0,b'⟩ (C.base i j) := by
    intro f;unfold hit
    rw [show w.mem=s.mem from mem]
    exact E f
  obtain ⟨t,J,cell,keep,_⟩ := Peek.peek_exec e args old fit
  exact ⟨t,by unfold code;rw [show 9+7*q=2+(3+(4+7*q)) by omega]
              exact .seq run (.seq (block_exec _ _) J),cell,keep.trans mem⟩

theorem preserves (z : Reg) (H : z.val<230 ∨ 238<z.val)
    (h₀ : z≠93) (h₁ : z≠94) : Rows.saves z (code q)=true := by
  have h (j : Reg) (l : 230≤j.val) (r : j.val≤238) : z≠j := by
    intro eq;subst z;omega
  rw [code,Rows.saves,Rows.saves,Position.saves _ h₀ h₁,Peek.saves _ _ (by omega)]
  simp [launch,block,Rows.saves,Rows.silent,h 231 (by decide) (by decide),
    h 232 (by decide) (by decide),h 233 (by decide) (by decide)]

end
end WMI.Cost.WideOuter.Reduced.ExportLane
