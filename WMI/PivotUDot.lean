import WMI.PivotUStore

/-!
# One corrected entering-column coefficient from staged scalar lanes

The selected baseline and right-factor lanes have already been extracted
by URead. The scalar U mirror holds exactly the old corrections. Reading
one corrected entry, including the current pivot, costs O(k).
-/
namespace WMI.PivotCache.UDot

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
variable {F : Type} [Field F] {b q r n u cap B V ap mp ip : Nat}
variable {e : F ≃ Fin q} {C : Cache F r n} {s : State b}
variable {i : Fin r} {j : Fin n}

structure Args (s : State b) (u cap B V ap mp ip : Nat) (C : Cache F r n) : Prop where
  u : s.reg 180 = word b u
  cap : s.reg 182 = word b cap
  base : s.reg 186 = word b B
  v : s.reg 187 = word b V
  ap : s.reg 189 = word b ap
  mp : s.reg 190 = word b mp
  ip : s.reg 191 = word b ip
  active : s.reg 185 = word b C.history.length

def setup (q : Nat) (row : Reg) : List Op :=
  [.mov 169 row,.alu .mul 60 169 182,.alu .add 60 180 60,.mov 61 187,.mov 62 185,
   .alu .add 167 186 169,.load 63 167,.lit 64 q,.mov 65 189,.mov 66 190,.lit 67 1]

def code (q : Nat) (row : Reg) : Cmd := .seq (block (setup q row)) dot

def reciprocal : List Op := [.alu .add 168 191 63,.load 198 168]
def inverse (q : Nat) : Cmd := .seq (code q 193) (block reciprocal)

theorem dot_saves (z : Reg) (h : z.val<60 ∨ 70<z.val) : Rows.saves z dot = true := by
  have hn (x : Reg) (hx : 60 ≤ x.val) (hy : x.val ≤ 70) : z ≠ x := by intro he; subst z; omega
  simp [dot,dotBody,block,Rows.saves,Rows.silent,hn 60 (by decide) (by decide),
    hn 61 (by decide) (by decide),hn 62 (by decide) (by decide),hn 63 (by decide) (by decide),
    hn 68 (by decide) (by decide),hn 69 (by decide) (by decide),hn 70 (by decide) (by decide)]

theorem preserves (q : Nat) (row z : Reg) (h : (z.val < 60 ∨ 70 < z.val) ∧ z ≠ 167 ∧ z ≠ 169) :
    Rows.saves z (code q row) = true := by
  have hn (x : Reg) (hx : 60 ≤ x.val) (hy : x.val ≤ 70) : z ≠ x := by
    intro he; subst z; have := h.1; omega
  simp [code,setup,block,Rows.saves,Rows.silent,dot_saves z h.1,h.2.1,h.2.2,hn 60 (by decide) (by decide),
    hn 61 (by decide) (by decide),hn 62 (by decide) (by decide),hn 63 (by decide) (by decide),
    hn 64 (by decide) (by decide),hn 65 (by decide) (by decide),hn 66 (by decide) (by decide),
    hn 67 (by decide) (by decide)]

theorem query (G : Args s u cap B V ap mp ip C) (row : Reg) (pos : s.reg row = word b i.val)
    (ha : Table e (·+·) s ap) (hm : Table e (·*·) s mp)
    (Hleft : Cells e s (u+i.val*cap) (C.history.map fun o => o.u i))
    (Hright : Cells e s V (C.history.map fun o => o.v j))
    (base : s.mem (word b (B+i.val)) = enc e b (C.base i j))
    (hk : C.history.length < 2^b) (h1 : 1 < 2^b) :
    ∃ t, Exec (code q row) s (15*C.history.length+12) t ∧
      t.reg 63 = enc e b (C.eval i j) ∧ t.mem = s.mem := by
  let w := execute (setup q row) s
  have hw : Ready e w (u+i.val*cap) V (C.history.map fun o => o.u i).length ap mp (C.base i j) := by
    refine ⟨?_,G.v,by rw [List.length_map]; exact G.active,?_,rfl,G.ap,G.mp,rfl⟩
    · change Bin.eval .add (s.reg 180) (Bin.eval .mul (s.reg row) (s.reg 182)) = _
      rw [G.u,pos,G.cap,wMul,wAdd]
    · change s.mem (Bin.eval .add (s.reg 186) (s.reg row)) = _
      rw [G.base,pos,wAdd]
      exact base
  have hu : w.mem = s.mem := rfl
  have huL := Hleft.congr hu.symm
  have huR := Hright.congr hu.symm
  have ha' : Table e (·+·) w ap := by intro a b; rw [hu]; exact ha a b
  have hm' : Table e (·*·) w mp := by intro a b; rw [hu]; exact hm a b
  obtain ⟨t,h,ht,hs,_⟩ := dot_exec hw ha' hm' huL huR
    (by simp only [List.length_map]) (by rwa [List.length_map]) h1
  rw [C.scalar_query] at ht
  rw [List.length_map] at h
  refine ⟨t,?_,ht,hs.trans hu⟩
  rw [show 15*C.history.length+12 = 11+(15*C.history.length+1) by omega]
  exact .seq (block_exec _ _) h


theorem pivot_inverse (G : Args s u cap B V ap mp ip C) (pos : s.reg 193 = word b i.val)
    (ha : Table e (·+·) s ap) (hm : Table e (·*·) s mp) (hi : Append.Inverses e s ip)
    (Hleft : Cells e s (u+i.val*cap) (C.history.map fun o => o.u i))
    (Hright : Cells e s V (C.history.map fun o => o.v j))
    (base : s.mem (word b (B+i.val)) = enc e b (C.base i j))
    (hk : C.history.length < 2^b) (h1 : 1 < 2^b) :
    ∃ t, Exec (inverse q) s (15*C.history.length+14) t ∧
      t.reg 198 = enc e b (C.eval i j)⁻¹ ∧ t.mem = s.mem := by
  obtain ⟨w,run,val,mem⟩ := query G 193 pos ha hm Hleft Hright base hk h1
  let t := execute reciprocal w
  rw [show 15*C.history.length+14=(15*C.history.length+12)+2 by omega]
  refine ⟨t,.seq run (block_exec reciprocal _),?_,mem⟩
  change w.mem (Bin.eval .add (w.reg 191) (w.reg 63)) = _
  rw [Rows.saved run 191 (preserves _ _ _ (by decide)),G.ip,val,mem]
  simp only [enc,wAdd]
  exact hi _

theorem inverse_saves (q : Nat) (z : Reg)
    (h : (z.val < 60 ∨ 70 < z.val) ∧ z ≠ 167 ∧ z ≠ 169 ∧ z ≠ 168 ∧ z ≠ 198) :
    Rows.saves z (inverse q) = true := by
  simp [inverse,Rows.saves,preserves _ _ _ ⟨h.1,h.2.1,h.2.2.1⟩,
    reciprocal,block,Rows.silent,h.2.2.2.1,h.2.2.2.2]

end WMI.PivotCache.UDot
