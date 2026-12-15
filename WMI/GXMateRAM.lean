import WMI.GXWriteLane
import WMI.Signed

/-!
# One scalar mate arc on a bit-sliced target distance

Registers 220..223 match the signed GX pair ABI (weight, left price,
negated right price, match bit). Registers 100,101,102,106 are target
packet address, lane number, wave number and width. On a matched
pair subtracting the match bit turns the exact +1 slack into zero.
All other operations are the same on both orientations.
-/
namespace WMI.GX.Bits.Mate
open WMI.RAM WMI.Packed.Rows WMI.Signed

variable {b p w old delta : ℕ} {s t : State b} {i : Fin b} {x y wt : ℤ} {m : Bool}

def start : List Op := [.mov 110 100,.mov 111 101,.mov 113 106]
def update : List Op := [
  .alu .sub 115 221 222,.alu .sub 115 115 220,.lit 116 1,.alu .add 115 115 116,
  .alu .sub 115 115 223,.alu .add 115 115 102,
  .alu .lt 116 115 114,.alu .sub 115 115 114,.alu .mul 115 115 116,.alu .add 114 114 115]
def program := Cmd.seq (block start)
  (.seq Index.fetch (.seq (block (update ++ start)) Index.scatter))

def len (x y wt : ℤ) (m : Bool) := x+y-wt+1-m.toNat

structure Ports (s : State b) (p w : ℕ) (i : Fin b) (delta : ℕ) (x y wt : ℤ) (m : Bool) : Prop where
  address : (s.reg 100).val = p
  index : (s.reg 101).val = i.val
  time : s.reg 102 = word b delta
  width : (s.reg 106).val = w
  weight : s.reg 220 = enc b wt
  left : s.reg 221 = enc b x
  right : s.reg 222 = enc b (-y)
  matched : s.reg 223 = word b m.toNat
  fits : p+w < 2^b
  big : 1 < b

theorem Ports.atPacket (h : Ports s p w i delta x y wt m) : Index.At (execute start s) p w i :=
  ⟨h.address,h.index,h.width,h.fits,h.big⟩

theorem Ports.preserved (h : Ports s p w i delta x y wt m)
    (fr : ∀ j : Reg, j.val < 110 ∨ 121 < j.val → t.reg j = s.reg j) :
    Ports t p w i delta x y wt m := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,h.fits,h.big⟩ <;> rw [fr _ (by decide)]
  · exact h.address
  · exact h.index
  · exact h.time
  · exact h.width
  · exact h.weight
  · exact h.left
  · exact h.right
  · exact h.matched

theorem saves_start (j : Reg) (hj : j.val < 110 ∨ 121 < j.val) : saves j (block start) = true := by
  have ne (u : Reg) (hu : 110 ≤ u.val ∧ u.val ≤ 121) : j ≠ u := by rintro rfl;omega
  simp [saves,silent,start,block,ne 110 (by decide),ne 111 (by decide),ne 113 (by decide)]

theorem saves_update (j : Reg) (hj : j.val < 110 ∨ 121 < j.val) :
    saves j (block (update ++ start)) = true := by
  have ne (u : Reg) (hu : 110 ≤ u.val ∧ u.val ≤ 121) : j ≠ u := by rintro rfl;omega
  simp [saves,silent,start,update,block,ne 110 (by decide),ne 111 (by decide),
    ne 113 (by decide),ne 114 (by decide),ne 115 (by decide),ne 116 (by decide)]

def choose (c v : Word b) :=
  Bin.eval .add v (Bin.eval .mul (Bin.eval .sub c v) (Bin.eval .lt c v))

theorem choose_min {a v : ℕ} (ha : a < 2^b) (hv : v < 2^b) :
    choose (word b a) (word b v) = word b (min v a) := by
  have he : Bin.eval .lt (word b a) (word b v) = word b (if a<v then 1 else 0) := by
    rw [Bin.eval,word_exact ha,word_exact hv]
  unfold choose
  rw [he,←enc_nat b a,←enc_nat b v,←enc_nat b (if a<v then 1 else 0),
    sub,mul,add,←enc_nat b (min v a)]
  congr 1
  split <;> simp <;> omega

def candidate (s : State b) :=
  Bin.eval .add (Bin.eval .sub
    (Bin.eval .add (Bin.eval .sub (Bin.eval .sub (s.reg 221) (s.reg 222)) (s.reg 220))
      (word b 1)) (s.reg 223)) (s.reg 102)

theorem Ports.value (h : Ports s p w i delta x y wt m) (hn : 0 ≤ len x y wt m) :
    candidate s = word b (delta+(len x y wt m).toNat) := by
  rw [candidate,h.time,h.weight,h.left,h.right,h.matched,←enc_nat b delta,
    ←enc_nat b m.toNat,←enc_one b,sub,sub,add,sub,add,←enc_nat b (delta+_)]
  congr 1
  unfold len at *
  omega

theorem Ports.minimum (h : Ports s p w i delta x y wt m) (hv : s.reg 114 = word b old)
    (hn : 0 ≤ len x y wt m) (ho : old < 2^b)
    (hd : delta+(len x y wt m).toNat < 2^b) :
    ((execute (update ++ start) s).reg 114).val = min old (delta+(len x y wt m).toNat) := by
  change (choose (candidate s) (s.reg 114)).val = _
  rw [h.value hn,hv,choose_min hd ho,word_exact (by omega)]

theorem run (h : Ports s p w i delta x y wt m) (l : Lane s p w i old)
    (hn : 0 ≤ len x y wt m) (ho : old < 2^b)
    (hd : delta+(len x y wt m).toNat < 2^b) :
    let u := min old (delta+(len x y wt m).toNat)
    ∃ t, Exec program s (25*w+20) t ∧ Frame s t p w ∧ Index.Points s t p w i u ∧
      Lane t p w i u := by
  intro u
  obtain ⟨v,e,mem,val,fr⟩ := Index.read h.atPacket (x:=old) l
  have stable : ∀ j : Reg, j.val < 110 ∨ 121 < j.val → v.reg j = s.reg j :=
    fun j hj => (fr _ hj).trans (saved (block_exec _ _) _ (saves_start _ hj))
  have hv := h.preserved stable
  let z := execute (update ++ start) v
  have hold : Index.At z p w i := ⟨hv.address,hv.index,hv.width,hv.fits,hv.big⟩
  obtain ⟨t,et,f,pts⟩ := Index.write hold (hv.minimum val hn ho hd)
  have hm : z.mem = s.mem := mem
  have pt : Index.Points s t p w i u := by
    intro d hd j
    rw [pts _ hd,hm]
  refine ⟨t,?_,⟨?_,fun a ha => (f.mem _ ha).trans (congrFun hm _)⟩,pt,
    pt.hit ((min_le_left _ _).trans_lt l.1)⟩
  · rw [show 25*w+20 = start.length + (11*w+3+((update ++ start).length+(14*w+1))) by
      change 25*w+20=3+(11*w+3+(13+(14*w+1)));omega]
    exact .seq (block_exec _ _) (.seq e (.seq (block_exec _ _) et))
  · intro j hj
    exact (f.reg _ hj).trans ((saved (block_exec _ _) _ (saves_update _ hj)).trans (stable _ hj))

end WMI.GX.Bits.Mate
