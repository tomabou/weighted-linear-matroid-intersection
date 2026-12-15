import WMI.SearchBandPad
import WMI.SearchTreeModes

/-!
# Axis ABI.  Constants and register names do not depend on n or r.
-/
namespace WMI.Search.Build.Band.Machine
open WMI.RAM WMI.Packed WMI.Search.Nested WMI.Search.Nested.Dispatch WMI.PivotCache WMI.PivotCache.Seed
open WMI.Cost.WideOuter.Reduced
variable {b p q d h a k l n r g u v w i j : ℕ} {s t : State b}
variable {X : Fin n → Fin w} {Y : Fin n ≃ Fin n}
variable {r₀ r₁ r₂ r₃ : Reg}


def selector (src table dst count : Reg) : List Op :=
  [.lit 185 1,.lit 186 1,.mov 207 src,.mov 208 table,.mov 209 count,
   .lit 205 1,.mov 206 dst]

def pull (src table dst count : Reg) := Cmd.seq (block (selector src table dst count))
  IndexCopy.line

theorem pull_data (ids : ∀ i : Fin n, s.mem (word b (p+i.val))=word b (X i).val)
    (src : s.reg r₀=word b a) (table : s.reg r₁=word b p)
    (dst : s.reg r₂=word b d) (count : s.reg r₃=word b n)
    (p₀ : 210<r₀.val) (p₁ : 210<r₁.val) (p₂ : 210<r₂.val) (p₃ : 210<r₃.val)
    (lo : p+n≤d) (lower : a+w≤d) (fit : d+n<2^b) (big : 1<b) :
    ∃ t, Exec (pull r₀ r₁ r₂ r₃) s (8+18*n) t ∧
      (∀ i : Fin n, t.mem (word b (d+i.val))=s.mem (word b (a+(X i).val))) ∧
      Wrote d (d+n) s t := by
  let x := execute (selector r₀ r₁ r₂ r₃) s
  have ne (z : Reg) (h : 210<z.val) (y : Reg) (hi : y.val≤210) : z≠y :=
    fun eq => by subst z;omega
  have arg : IndexCopy.Args x 1 a p 1 d n := by
    refine ⟨rfl,rfl,?_,?_,?_,rfl,?_⟩
    · simp [x,selector,Op.exec,State.put,ne _ p₀ 185 (by decide),ne _ p₀ 186 (by decide),src]
    · simp [x,selector,Op.exec,State.put,ne _ p₁ 185 (by decide),ne _ p₁ 186 (by decide),ne _ p₁ 207 (by decide),table]
    · simp [x,selector,Op.exec,State.put,ne _ p₃ 185 (by decide),ne _ p₃ 186 (by decide),ne _ p₃ 207 (by decide),ne _ p₃ 208 (by decide),count]
    · simp [x,selector,Op.exec,State.put,ne _ p₂ 185 (by decide),ne _ p₂ 186 (by decide),ne _ p₂ 207 (by decide),ne _ p₂ 208 (by decide),ne _ p₂ 209 (by decide),ne _ p₂ 205 (by decide),dst]
  obtain ⟨t,go,out,fr⟩ := indexed (s:=x) (X:=X) ids arg lo lower fit big
  rw [show 8+18*n=(selector r₀ r₁ r₂ r₃).length+(1+18*n) from by
    rw [show (selector r₀ r₁ r₂ r₃).length=7 by rfl];omega]
  refine ⟨t,.seq (block_exec _ _) go,out,?_,fr.mem⟩
  intro z hz
  have neq (y : Reg) (l₁ : 185≤y.val) (l₂ : y.val≤210) : z≠y := by
    unfold keep at hz;intro eq;subst z;omega
  rw [fr.pins z hz]
  apply Rows.saved (block_exec _ _)
  simp [block,selector,Rows.saves,Rows.silent,
    neq 185 (by decide) (by decide),neq 186 (by decide) (by decide),
    neq 205 (by decide) (by decide),neq 206 (by decide) (by decide),
    neq 207 (by decide) (by decide),neq 208 (by decide) (by decide),
    neq 209 (by decide) (by decide)]

/-- r211 rank, r212 number of free slots per side, r213 number of all
slots, r214 active free-slot masks, r215 physical left selector tape,
r216 padded mask, r217 left tags, r218 right basic tags, r219 right
source tags. Variables r220–225 belong to the rank stage. -/
def bind_mask : List Op :=
  [.mov 150 216,.mov 151 211,.lit 152 1,.lit 153 0,
   .mov 187 214,.alu .add 188 216 211,.mov 189 212,.lit 186 1]

def make_mask := Cmd.seq (block bind_mask) pad

theorem masked (src : s.reg 214=word b a) (base : s.reg 216=word b d)
    (rank : s.reg 211=word b r) (size : s.reg 212=word b n)
    (lo : a+n≤d) (fit : d+r+n<2^b) :
    ∃ t, Exec make_mask s (10+5*r+7*n) t ∧
      (∀ j<r, t.mem (word b (d+j))=word b 0) ∧
      (∀ j<n, t.mem (word b (d+r+j))=s.mem (word b (a+j))) ∧
      Wrote d (d+r+n) s t := by
  let x := execute bind_mask s
  have clear : Clear.Args x d r := ⟨base,rank,rfl,rfl⟩
  have copy : WMI.PivotCache.Gather.Cursor x a (d+r) n := by
    refine ⟨src,?_,rfl,size⟩
    change Bin.eval .add (s.reg 216) (s.reg 211)=_
    rw [base,rank,Parser.add]
  obtain ⟨t,go,zr,yes,fr⟩ := mask clear copy lo fit
  rw [show 10+5*r+7*n=bind_mask.length+(2+5*r+7*n) by rw [show bind_mask.length=8 by rfl];omega]
  refine ⟨t,.seq (block_exec _ _) go,zr,yes,?_,fr.mem⟩
  intro z hz
  have neq (y : Reg) (l₁ : 150≤y.val ∧ y.val≤153 ∨ 185≤y.val ∧ y.val≤210) : z≠y := by
    unfold keep at hz;intro eq;subst z;omega
  rw [fr.pins z hz]
  apply Rows.saved (block_exec _ _)
  simp [block,bind_mask,Rows.saves,Rows.silent,
    neq 150 (by decide),neq 151 (by decide),neq 152 (by decide),neq 153 (by decide),
    neq 186 (by decide),neq 187 (by decide),neq 188 (by decide),neq 189 (by decide)]

end WMI.Search.Build.Band.Machine
