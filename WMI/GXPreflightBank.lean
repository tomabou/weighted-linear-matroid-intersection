import WMI.GXPreflightFast
import WMI.GXPreflightTags

/-! # A permanent-tag price array in linear local time, apart from word and rank bit lengths -/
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

set_option maxRecDepth 4096

def addr (lo C : ℕ) (side : Bool) := tokens lo C+side.toNat*C

def openBank (side : Bool) : List Op :=
  [.lit 226 1,.alu .shr 226 241 226,.alu .sub 30 (if side then 244 else 243) 226,
   .mov 10 221,.mov 31 245,.mov 32 240,
   .lit 227 side.toNat,.alu .mul 227 227 226,.alu .add 227 224 227]

def openQuery (side : Bool) : List Op :=
  [.lit 10 6,.alu .mul 10 10 245,.alu .add 10 221 10,.lit 11 2,.alu .add 10 10 11,.mov 11 37,
   .mov 30 227,.mov 31 226,.lit 32 (4*side.toNat),.alu .add 32 240 32,.lit 33 8,.lit 34 0]

def bank (side : Bool) := Cmd.seq (block (openBank side)) (.seq (Pairs.fast side)
  (.seq (block (openQuery side)) (Lookup.loop side)))

def costOne (r C b : ℕ) := 9+(Pairs.fee r b+(12+Lookup.bill r C))

theorem enter (R : Envelope lo r n b) (H : Status s r n lo start stride) (side : Bool) :
    let v := execute (openBank side) s
    let C := Seed.cols r n
    Input v (mid lo C) r (SlotsInit.index side r n) (keybase r n) ∧
      v.reg 226=word b C ∧ v.reg 227=word b (addr lo C side) ∧ v.mem=s.mem := by
  intro v C
  have big : 1<b := by have := R.span;unfold Radix.baseBits at this;omega
  have room : lo+28*C<2^b := R.fit
  have count : v.reg 226=word b C := by
    change Bin.eval .shr (s.reg 241) (word b 1)=_
    have e : s.reg 241=word b (2*C) := H.count
    rw [e,Bin.eval,word_exact (big.trans Nat.lt_two_pow_self),word_exact (by omega),
        ite_eq_left big,Nat.shiftRight_eq_div_pow,pow_one,Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨⟨H.midLoc,?_,H.rows,H.original⟩,count,?_,rfl⟩
  · have inverse : s.reg (if side then 244 else 243)=word b (SlotsInit.index side r n+C) := by
      cases side
      · exact H.left
      · exact H.right
    have lim : SlotsInit.index side r n+2*C≤SlotsInit.stop r n := (SlotsInit.bounds side r n).2
    have := R.low
    rw [show v.reg 30=Bin.eval .sub (s.reg (if side then 244 else 243)) (v.reg 226) by cases side <;> rfl,
      inverse,count,wSub (by omega) (by omega),Nat.add_sub_cancel]
  · change Bin.eval .add (s.reg 224) (Bin.eval .mul (word b side.toNat) (v.reg 226))=_
    rw [H.tokenLoc,count,wMul,wAdd];rfl

def anchor (j : Reg) := high j ∨ j=221 ∨ j=224 ∨ j=52 ∨ 240≤j.val
def movable (j : Reg) := decide (j.val≤41 ∨ 130≤j.val ∧ j.val≤152 ∨
    j.val=188 ∨ j.val=190 ∨ j.val=201 ∨ 225≤j.val ∧ j.val≤227)

theorem fixed (side : Bool) : Rank.check movable (bank side)=true := by cases side <;> decide

theorem ret {xs : List ℕ} (H : Status s r n lo start stride)
    (count : s.reg 226=word b (Seed.cols r n))
    (destination : s.reg 227=word b (addr lo (Seed.cols r n) side))
    (L : Constants s r) (sz : s.reg 37=word b xs.length) :
    let C := Seed.cols r n
    Lookup.Ready (execute (openQuery side) s) (Pairs.output (mid lo C) r) r xs.length
      (keybase r n) (addr lo C side) 0 C side := by
  intro C
  refine ⟨⟨⟨L.one,L.zero,L.high,L.shift,L.mask,L.radixWord⟩,?_,sz⟩,?_,rfl,destination,rfl,count⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 221) (Bin.eval .mul (word b 6) (s.reg 245))) (word b 2)=_
    rw [H.midLoc,H.rows,wMul,wAdd,wAdd];rfl
  · change Bin.eval .add (s.reg 240) (word b (4*side.toNat))=_
    rw [H.original,wAdd]

theorem Status.keep (A : Status s r n lo start stride)
    (K : ∀ j, anchor j → t.reg j=s.reg j) : Status t r n lo start stride :=
  ⟨⟨(K _ (.inl (.inr (.inr (.inr (.inl rfl)))))).trans A.base,
    (K _ (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))).trans A.head,
    (K _ (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))).trans A.step⟩,
   (K _ (.inr (.inl rfl))).trans A.midLoc,(K _ (.inr (.inr (.inl rfl)))).trans A.tokenLoc,
   (K _ (.inr (.inr (.inr (.inl rfl))))).trans A.num,
   (K _ (.inr (.inr (.inr (.inr (by decide)))))).trans A.original,
   (K _ (.inr (.inr (.inr (.inr (by decide)))))).trans A.count,
   (K _ (.inr (.inr (.inr (.inr (by decide)))))).trans A.ord,
   (K _ (.inr (.inr (.inr (.inr (by decide)))))).trans A.left,
   (K _ (.inr (.inr (.inr (.inr (by decide)))))).trans A.right,
   (K _ (.inr (.inr (.inr (.inr (by decide)))))).trans A.rows⟩

theorem keep₀ (j : Reg) (hj : anchor j) (ne : j≠141) : movable j=false := by
  unfold anchor high Trials.shield at hj
  have hn : j.val≠141 := fun h=> ne (Fin.ext h)
  simp only [Fin.ext_iff] at hj
  simp only [movable,decide_eq_false_iff_not]
  omega

end WMI.PivotCache.Rebase.Register.Preflight
