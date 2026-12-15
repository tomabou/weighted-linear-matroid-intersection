import WMI.GXDictScan

/-!
# Computing the dictionary parameters and the bias word

The program needs the rank r, not an instruction revealing b.  The
identity H = ((0-1) >> 1) + 1 computes the sign bit from modular
arithmetic. P is computed from the bit length of 5r+1.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build
open WMI.RAM Lane Rank WMI.Cost WMI.Cost.Radix
variable {b p r a f : ℕ} {s t : State b} {side : Bool} {z : Fin r → ℤ}

def prelude : List Op := [.lit 201 1,.lit 188 5,.alu .mul 188 188 31,.alu .add 188 188 201,
  .alu .shr 188 188 201,.lit 190 0]
def parameters (side : Bool) : List Op :=
  [.lit 11 0,.mov 13 201,.lit 14 0,.alu .sub 22 14 13,.alu .shr 22 22 13,.alu .add 22 22 13,
   .alu .add 23 190 13,.alu .shl 25 13 23,.alu .sub 24 25 13,.lit 33 8,
   .lit 34 (4*side.toNat),.alu .add 32 32 34]
def bootCode (side : Bool) := Cmd.seq (block prelude)
  (.seq (.loop 188 (block Counter.shift)) (block (parameters side)))
def construct (side : Bool) := Cmd.seq (bootCode side) (collect side)
def setupFee (r : ℕ) := 4*(5*r+1).log2 + 19
def buildFee (r : ℕ) := setupFee r + scanFee r

structure Input (s : State b) (p r f a : ℕ) : Prop where
  dict : s.reg 10 = word b p
  fwd : s.reg 30 = word b f
  count : s.reg 31 = word b r
  prices : s.reg 32 = word b a

theorem signbit (hb : 1 < b) :
    Bin.eval .add (Bin.eval .shr (Bin.eval .sub (word b 0) (word b 1))
      (word b 1)) (word b 1) = word b (half b) := by
  have h := hb.trans Nat.lt_two_pow_self
  have mid : Bin.eval .shr (word b (2^b-1)) (word b 1) = word b ((2^b-1)/2) := by
    rw [Bin.eval,word_exact h,word_exact (by omega : 2^b-1 < 2^b),
      ite_eq_left hb,Nat.shiftRight_eq_div_pow,pow_one]
  rw [show Bin.eval .sub (word b 0) (word b 1) = word b (2^b-1) by
    rw [Bin.eval,word_exact h,word_val,Nat.zero_mod,Nat.zero_add],mid,addWord]
  congr 1
  have := half_size (show 0 < b by omega);omega

theorem fromParams (h : Input s p r f a) (side : Bool)
    (hb : bits r < b) (one : s.reg 201 = word b 1)
    (degree : s.reg 190 = word b (5*r+1).log2) :
    Visiting (execute (parameters side) s) p r 0 f a r side := by
  let t := execute (parameters side) s
  have big : 1 < b := by unfold bits at hb;omega
  have rad : radix r < 2^b := Nat.pow_lt_pow_right (by decide : 1 < 2) hb
  have len : t.reg 23 = word b (bits r) := by
    change Bin.eval .add (s.reg 190) (s.reg 201) = _
    rw [degree,one,addWord];rfl
  have base : t.reg 25 = word b (radix r) := by
    change Bin.eval .shl (s.reg 201) (t.reg 23) = _
    rw [one,len,Bin.eval,word_exact (big.trans Nat.lt_two_pow_self),
      word_exact (hb.trans Nat.lt_two_pow_self),ite_eq_left hb,Nat.one_shiftLeft];rfl
  refine ⟨⟨⟨one,rfl,?_,len,?_,base⟩,h.dict,rfl⟩,?_,rfl,h.fwd,h.count⟩
  · change Bin.eval .add (Bin.eval .shr (Bin.eval .sub (word b 0) (s.reg 201))
      (s.reg 201)) (s.reg 201) = _
    rw [one,signbit big]
  · change Bin.eval .sub (t.reg 25) (s.reg 201) = _
    rw [base,one,WMI.Search.Parser.sub (by have := (radix_size r).1;omega) rad]
  · change Bin.eval .add (s.reg 32) (word b (4*side.toNat)) = _
    rw [h.prices,addWord]

theorem initialExec (h : Input s p r f a) (side : Bool) (hb : bits r < b) :
    ∃ t, Exec (bootCode side) s (setupFee r) t ∧
      Visiting t p r 0 f a r side ∧ t.mem = s.mem := by
  have big : 1 < b := by unfold bits at hb;omega
  have rad : radix r < 2^b := Nat.pow_lt_pow_right (by decide : 1 < 2) hb
  have fit := (radix_size r).1.trans rad
  have start : Counter.Scanning (execute prelude s) (5*r+1) 0 := by
    refine ⟨rfl,rfl,?_⟩
    change Bin.eval .shr (Bin.eval .add (Bin.eval .mul (word b 5) (s.reg 31)) (word b 1))
      (word b 1) = _
    rw [h.count,timesWord,addWord,Bin.eval,word_exact fit,word_exact (big.trans Nat.lt_two_pow_self),
      ite_eq_left big,Nat.shiftRight_eq_div_pow,pow_one]
  obtain ⟨u,e,hdeg,mem⟩ := Counter.scan start big fit
  rw [Nat.zero_add] at hdeg
  have args : Input u p r f a :=
    ⟨(preserved e (j:=10) (by decide)).trans h.dict,(preserved e (j:=30) (by decide)).trans h.fwd,
     (preserved e (j:=31) (by decide)).trans h.count,(preserved e (j:=32) (by decide)).trans h.prices⟩
  refine ⟨_,?_,fromParams args side hb (preserved e (j:=201) (by decide)) hdeg,mem⟩
  rw [show setupFee r = prelude.length + (4*(5*r+1).log2 + 1 + (parameters side).length) by
    change 4*(5*r+1).log2 + 19 = 6 + (4*(5*r+1).log2 + 1 + 12);omega]
  exact .seq (block_exec _ _) (.seq e (block_exec _ _))

theorem constructed (h : Input s p r f a) (hb : bits r < b) (room : p+2*r < 2^b)
    (ag : Agenda s p r f a side (List.ofFn z)) :
    ∃ t k, ∃ zs : List ℕ, Exec (construct side) s k t ∧ k ≤ buildFee r ∧
      Visiting t p r zs.length (f+r) a 0 side ∧
      Words t p zs ∧ Exact b z zs ∧ Frame s t p (2*r) := by
  obtain ⟨u,e,hu,mem⟩ := initialExec h side hb
  have mid : Agenda u p r f a side (List.ofFn z) := by
    unfold Agenda atPrice at ag ⊢
    rw [mem]
    exact ag
  obtain ⟨t,k,zs,et,hk,ht,wt,ot,fr⟩ := build hu mid room
  exact ⟨_,_,zs,.seq e et,Nat.add_le_add_left hk _,ht,wt,ot,
    fun i hi => (fr i hi).trans (congrFun mem i)⟩

end WMI.GX.Net.Physical.Book.Link.Build
