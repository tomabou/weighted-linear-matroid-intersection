import WMI.GXPlateSource
import WMI.GXPlatePaint

/-!
# Matching the target sweep with the source descriptors

One side builds exactly its own two sets of prices. The availability
bits and the signed-price planes written by this program are the ones
that will later be read by each packed relaxation.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Plate
open WMI.RAM Rank Lane Lane.Stream Ink WMI.Cost.Trace
open WMI.Contract WMI.GX.Net.Priority WMI.PivotCache WMI.Search

variable {E K : Type} [Field K] [DecidableEq E] {r b q D a p msk z w j x : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u : Stage c E E} {s : State b} {F : Bool → ℕ} {side : Bool}
variable {t : State b}
variable {es : List Event} {f : V E r → Bool}
variable {nd : u.q.labels.Nodup} {space : Space u.q.labels.length r b}

def Marked (u : Stage c E E) (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b)
    (es : List Event) (side : Bool) (t : State b) (p msk z w q : ℕ) :=
  let G := u.book nd space
  let Z := costAt u es side
  let tag := tagAt G u.p (roles side)
  let vals := valueAt G Z (roles side)
  Records layout t p (extent u.q.labels.length r (roles side))
    (fun j => Read G side msk q (z+w*j)
      (serial (Z ∘ rowTag u side) (Ink.price side u.q.labels.length (tag j) (vals j)))
      (active side u.q.labels.length (tag j)))

def switch (side : Bool) : List Op := [.mov 30 56,.mov 31 (if side then 40 else 52)]
def both (side : Bool) := Cmd.seq (Ink.program side) (.seq (block (switch side)) (source side))
def budget (side : Bool) (n r : ℕ) := buildFee r + Ink.total r (extent n r (target side)) + 7 +
  fee (queryFee r+7) (extent n r (roles side))

def paintRegs (j : Reg) := modifies j || decide (j.val=36 ∨ j.val=37 ∨ j.val=43 ∨ j.val=44 ∨
  j.val=54 ∨ j.val=55 ∨ 110 ≤ j.val ∧ j.val ≤ 121)

theorem paint_ok (side : Bool) : check paintRegs (Ink.program side) = true := by
  cases side <;> decide

structure Extra (F : Bool → ℕ) (G : Physical.Book E K r b) (side : Bool)
    (s : State b) (p msk z w q : ℕ) : Prop extends Header G side s msk q where
  forward : s.reg 56 = word b (Atlas.forward F r (roles side))
  out : s.reg 42 = word b p
  zero : s.reg 61 = word b z
  stride : s.reg 66 = word b w

omit [DecidableEq E] in
theorem switch_ok {k : ℕ} {xs : List ℕ}
    (extra : Extra F (u.book nd space) side s p msk z w q)
    (feed : Feed s D r (F side) a msk
      (priceBase (u.book nd space) (target side)) u.q.labels.length)
    (run : Exec (Ink.program side) s k t)
    (opn : Open t D r xs.length) (reader : Reader t a side) :
    let v := execute (switch side) t
    Header (u.book nd space) side v msk q ∧ Open v D r xs.length ∧ Reader v a side ∧
    v.reg 40 = word b u.q.labels.length ∧
    Cursor v (Atlas.forward F r (roles side)) p z w
      (extent u.q.labels.length r (roles side)) ∧ v.mem = t.mem := by
  intro v
  have fr := frame run (paint_ok side)
  have back (j : Reg) (hj : j ≠ 30) (hk : j ≠ 31) : v.reg j = t.reg j := by
    unfold v switch
    rw [execute_cons,execute_cons]
    exact (State.put_ne _ _ hk).trans (State.put_ne _ _ hj)
  have head : Header (u.book nd space) side v msk q := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    all_goals rw [back _ (by decide) (by decide),fr _ (by decide)]
    all_goals first | exact extra.price | exact extra.trigger | exact extra.lo | exact extra.count |
      exact extra.avail | exact extra.jump | exact extra.step
  have num := (fr 40 (by decide)).trans feed.labels
  refine ⟨head,⟨⟨opn.one,opn.zero,opn.high,opn.shift,opn.mask,opn.radixWord⟩,
    opn.base,opn.size⟩,⟨reader.priceBase,reader.stride,reader.zero⟩,num,
    ⟨opn.one,(fr 56 (by decide)).trans extra.forward,?_,
      (fr 42 (by decide)).trans extra.out,(fr 61 (by decide)).trans extra.zero,
      (fr 66 (by decide)).trans extra.stride⟩,rfl⟩
  cases side
  · exact (fr 52 (by decide)).trans feed.rank
  · exact num

theorem executeBoth (R : Base u s a D es f F) (side : Bool)
    (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b)
    (wide : planes r ≤ b)
    (mask : msk+Ink.size b (extent u.q.labels.length r (target side)) (planes r) < space.base)
    (slack : D+2*r ≤ msk)
    (extra : Extra F (u.book nd space) side s p msk z w q)
    (feed : Feed s D r (F side) a msk
      (priceBase (u.book nd space) (target side)) u.q.labels.length)
    (split : D+2*r ≤ p) (room : p+10*extent u.q.labels.length r (roles side) ≤ msk) :
    let G := u.book nd space
    let base := priceBase G (target side)
    let N := extent u.q.labels.length r (target side)
    let M := extent u.q.labels.length r (roles side)
    ∃ t k, Exec (both side) s k t ∧ k ≤ budget side u.q.labels.length r ∧
      Marked u nd space es side t p msk z w q ∧
      Painted u nd space es side t msk ∧
      ∃ v y, Frame s v D (2*r) ∧ Away v y msk base N (planes r) ∧ Frame y t p (10*M) := by
  intro G base N M
  obtain ⟨t,k,run,hk,img,⟨v,fr,aw⟩,xs,words,keys,opn,reader⟩ :=
    R.paint side nd space wide mask slack feed
  obtain ⟨head,opn',reader',num,cur,mem⟩ := switch_ok extra feed run (xs:=xs) opn reader
  obtain ⟨_,clean,_,small⟩ := R.inputs nd space side
  have H := price_room G (target side) wide mask
  have low : D < 2^b := R.limit
  have high : msk < 2^b := by have := H.split;have := H.high;omega
  let mid := execute (switch side) t
  have old (x : Word b) (hx : x.val < D) : mid.mem x = s.mem x :=
    (congrFun mem x).trans ((aw.low H x (by omega)).trans (fr _ (.inl hx)))
  have src := (R.stream nd space (roles side)).keep low old
  obtain ⟨out,l,program,lim,hold,res⟩ := encode head opn' reader' num cur src small
    (base:=costAt u es side ∘ rowTag u side) (fun i => clean _) keys
    (by unfold Words;rw [mem];exact words) split (by omega)
  have outFr : Frame t out p (10*M) := fun j hj => (hold.mem _ hj).trans (congrFun mem j)
  refine ⟨_,_,.seq run (.seq (block_exec _ _) program),?_,res,?_,v,t,fr,aw,outFr⟩
  · unfold budget
    change k+(2+l) ≤ _
    omega
  · intro j hj
    have pair := img j hj
    have lt : j/b < packets N b := packet space.positive hj
    have bound : msk+j/b*planes r < 2^b := by
      have hx := Nat.mul_le_mul_right (planes r) lt.le
      have ht := H.split
      have hv := H.high
      change msk+packets N b*planes r < base at ht
      change base+_ < 2^b at hv
      omega
    refine ⟨⟨pair.price.1,?_⟩,?_⟩
    · intro k hk
      have fit := (G.space.plan (target side)).space (j/b) lt.le (moving (target side))
        (by unfold moving;split <;> decide)
      rw [packetLoc] at fit ⊢
      have cap := H.split
      change msk+_ < priceBase G (target side) at cap
      have smallWord : priceBase G (target side)+j/b*planes r+k < 2^b := by omega
      have right : p+10*M ≤ priceBase G (target side)+j/b*planes r+k := by unfold M;omega
      rw [outFr _ (.inr (by rw [word_exact smallWord];exact right))]
      have x := pair.price.2 k hk
      rw [packetLoc] at x;exact x
    · rw [outFr _ (by rw [word_exact bound];right;unfold M;omega)]
      exact pair.bit

end WMI.GX.Net.Physical.Book.Link.Build.Plate
