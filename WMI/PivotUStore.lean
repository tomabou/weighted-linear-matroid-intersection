import WMI.PivotURead
import WMI.PackedBroadcast

/-!
# Normalize and broadcast one new U coefficient

The scalar and plane destinations belong to the same inactive factor
slot. Compute the field scalar from a corrected column entry and the
current pivot reciprocal, store it once, and broadcast to all lanes
without a loop over lane numbers.
-/
namespace WMI.PivotCache.UStore

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
variable {F : Type} [Field F] {b q z p d subP mulP row pivot : Nat}
variable {e : F ≃ Fin q} {s : State b} {x y : F}

structure Args (e : F ≃ Fin q) (s : State b) (p d subP mulP row pivot : Nat) (x y : F) : Prop where
  rawOut : s.reg 160 = word b p
  planeOut : s.reg 161 = word b d
  subtraction : s.reg 188 = word b subP
  multiplication : s.reg 190 = word b mulP
  position : s.reg 192 = word b row
  pivot : s.reg 193 = word b pivot
  one : s.reg 195 = word b 1
  zero : s.reg 196 = enc e b 0
  unit : s.reg 197 = enc e b 1
  inverse : s.reg 198 = enc e b y
  current : s.reg 63 = enc e b x

def arith (q : Nat) : List Op :=
  [.alu .eq 164 192 193,.alu .mul 165 164 197,.alu .bxor 164 164 195,
   .alu .mul 164 164 196,.alu .bor 165 165 164,.lit 163 q,
   .alu .mul 164 163 165,.alu .add 164 188 164,.alu .add 164 164 63,.load 165 164,
   .alu .mul 164 163 165,.alu .add 164 190 164,.alu .add 164 164 198,.load 165 164,
   .store 160 165]

def setup : List Op := [.mov 30 160,.mov 31 161,.lit 32 1,.lit 34 0,.lit 35 1]

def code (q : Nat) : Cmd := .seq (block (arith q)) (.seq (block setup) (Broadcast.fill true q))

def value (row pivot : Nat) (x y : F) := ((if row = pivot then 1 else 0)-x)*y

theorem arith_exec (H : Args e s p d subP mulP row pivot x y)
    (subT : Table e (·-·) s subP) (mulT : Table e (·*·) s mulP)
    (hrow : row < 2^b) (hpivot : pivot < 2^b) (h1 : 1 < 2^b) (hq : q ≤ 2^b) :
    let t := execute (arith q) s
    Exec (block (arith q)) s 15 t ∧
      t.mem = (s.write (word b p) (enc e b (value row pivot x y))).mem := by
  intro t
  let c := Bin.eval .eq (s.reg 192) (s.reg 193)
  let unit := Bin.eval .bor (Bin.eval .mul c (s.reg 197))
    (Bin.eval .mul (Bin.eval .bxor c (s.reg 195)) (s.reg 196))
  have C : c = word b (if row = pivot then 1 else 0) := by
    unfold c
    rw [H.position,H.pivot,Bin.eval,word_exact hrow,word_exact hpivot]
  have G : unit = enc e b (if row = pivot then 1 else 0) := by
    unfold unit
    rw [C,H.unit,H.one,H.zero]
    have h0 : 0 < 2^b := by omega
    have hzero := (e 0).isLt.trans_le hq
    have hone := (e 1).isLt.trans_le hq
    by_cases he : row=pivot <;> simp [he,Bin.eval,enc,Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt hzero,Nat.mod_eq_of_lt hone]
  let delta := s.mem (Bin.eval .add (Bin.eval .add (s.reg 188) (Bin.eval .mul (word b q) unit)) (s.reg 63))
  have D : delta = enc e b ((if row = pivot then 1 else 0)-x) := by
    unfold delta
    rw [G,H.current,H.subtraction]
    simp only [enc,wMul,wAdd]
    exact subT _ _
  let a := s.mem (Bin.eval .add (Bin.eval .add (s.reg 190) (Bin.eval .mul (word b q) delta)) (s.reg 198))
  have A : a = enc e b (value row pivot x y) := by
    unfold a
    rw [D,H.inverse,H.multiplication]
    simp only [enc,wMul,wAdd]
    exact mulT _ _
  refine ⟨block_exec _ _,?_⟩
  change (s.write (s.reg 160) a).mem = _
  rw [H.rawOut,A]

theorem exec (H : Args e s p d subP mulP row pivot x y)
    (subT : Table e (·-·) s subP) (mulT : Table e (·*·) s mulP)
    (hrow : row < 2^b) (hpivot : pivot < 2^b) (h1 : 1 < 2^b) (hq : q < 2^b)
    (sep : p+1 ≤ d) (fit : d+q ≤ 2^b) :
    ∃ t, Exec (code q) s (29+8*q) t ∧
      t.mem (word b p) = enc e b (value row pivot x y) ∧
      (∀ l : Fin b, Enc (Image.codec e) t (word b d) l (value row pivot x y)) ∧
      (∀ a : Word b, a.val ≠ p → (a.val<d ∨ d+q≤a.val) → t.mem a = s.mem a) := by
  obtain ⟨he,hm⟩ := arith_exec H subT mulT hrow hpivot h1 hq.le
  let u := execute (arith q) s
  let v := execute setup u
  have hReady : Broadcast.Ready v p d 1 := ⟨H.rawOut,H.planeOut,rfl,rfl,rfl⟩
  obtain ⟨t,hx,_,fr,bits⟩ := Broadcast.fill_exec true hReady (fun _ => sep)
    (by simpa using fit) h1 hq
  have pw : (word b p).val = p := word_exact (by omega)
  refine ⟨t,?_,?_,?_,?_⟩
  · rw [show 29+8*q = 15+(setup.length+Broadcast.ticks q 1) by simp [setup,Broadcast.ticks]; omega]
    exact .seq he (.seq (block_exec _ _) hx)
  · rw [fr _ (Or.inl (by omega))]
    change u.mem _ = _
    rw [hm,State.write_eq]
  · intro l z
    have hah := bits 0 (by decide) (e z).val (e z).isLt l
    simp only [Nat.zero_mul,Nat.add_zero,Broadcast.entry,ite_true] at hah
    change _ ↔ z = value row pivot x y
    rw [hit,show slot (Image.codec e) (word b d) z = word b (d+(e z).val) from wAdd _ _,hah]
    change u.mem _ = _ ↔ _
    rw [hm,State.write_eq]
    constructor
    · intro he
      have he := congrArg Fin.val he
      simp only [enc,word_exact ((e _).isLt.trans hq)] at he
      exact (e.injective (Fin.ext he)).symm
    · intro he; rw [he]; rfl
  · intro a ha hb
    rw [fr _ (by simpa using hb)]
    change u.mem _ = _
    rw [hm,State.write_ne _ _ (fun he => ha ((congrArg Fin.val he).trans pw))]


theorem saves (q : Nat) (r : Reg) (h : 166 ≤ r.val) : WMI.Packed.Rows.saves r (code q) = true := by
  have hn (a : Reg) (ha : a.val < 166) : r ≠ a := by intro he; subst r; omega
  simp [code,arith,setup,block,Broadcast.fill,Broadcast.item,Broadcast.inner,Broadcast.before,
    Broadcast.after,Broadcast.one,WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,
    hn 30 (by decide),hn 31 (by decide),hn 32 (by decide),hn 33 (by decide),hn 34 (by decide),
    hn 35 (by decide),hn 36 (by decide),hn 37 (by decide),hn 38 (by decide),hn 163 (by decide),
    hn 164 (by decide),hn 165 (by decide)]

end WMI.PivotCache.UStore
