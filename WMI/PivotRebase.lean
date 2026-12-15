import WMI.PivotTwinRound
import WMI.GXWriteLane

/-!
# In-place singleton reset in the permanent-column representation

A digit transition replaces only the last r permanent columns with
an identity block. Unlike a row of zeros in the field, an empty plane
packet need not have all bits zero. Use a one-hot scatter at the actual
symbol index, including when the old and new columns share a packet.
-/
namespace WMI.PivotCache.Rebase
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.GX.Bits
variable {F : Type} [Field F] {b q r n g h L d i j k p m ds a : ℕ}
  {s t v : State b} {e : F ≃ Fin q}

def site (a ds q L i j : ℕ) := a+i*ds+j/L*q
def channel (b L j : ℕ) (hL : 0<L) (hb : L≤b) : Fin b :=
  ⟨j%L,(Nat.mod_lt _ hL).trans_le hb⟩

def Stores (e : F ≃ Fin q) (s : State b) (a ds i j : ℕ) (hL : 0<L) (hb : L≤b) (x : F) :=
  Enc (Image.codec e) s (word b (site a ds q L i j)) (channel b L j hL hb) x

structure Shape (b q r n L a ds : ℕ) : Prop where
  small : 1 < b
  alphabet : q ≤ b
  lanes : 0 < L
  limit : L ≤ b
  count : r+(n+r) < 2^b
  stride : Rows.parts (r+(n+r)) L * q ≤ ds
  fit : a + r*ds < 2^b

variable {u z : ℕ} {x : F}

theorem Shape.endRow (H : Shape b q r n L a ds) (hj : j < r+(n+r)) (i : ℕ) :
    site a ds q L i j + q ≤ a+(i+1)*ds := by
  have he : j/L < Rows.parts (r+(n+r)) L := PanelWalk.covers H.lanes (⟨j,hj⟩ : Fin (r+(n+r)))
  have ht := (Nat.mul_le_mul_right q he).trans H.stride
  unfold site
  rw [Nat.succ_mul] at ht ⊢
  omega

theorem Shape.fits (H : Shape b q r n L a ds) (hi : i < r) (hj : j < r+(n+r)) :
    site a ds q L i j + q < 2^b :=
  (H.endRow hj _).trans_lt ((Nat.add_le_add_left (Nat.mul_le_mul_right ds hi) _).trans_lt H.fit)

theorem Shape.separate (H : Shape b q r n L a ds) (hj : j < r+(n+r)) (hz : z < r+(n+r))
    (diff : u ≠ i ∨ z ≠ j) :
    site a ds q L u z + q ≤ site a ds q L i j ∨
    site a ds q L i j + q ≤ site a ds q L u z ∨
    site a ds q L u z = site a ds q L i j ∧ channel b L z H.lanes H.limit ≠
      channel b L j H.lanes H.limit := by
  rcases lt_trichotomy u i with lo|rfl|hi
  · exact .inl ((H.endRow hz u).trans ((Nat.add_le_add_left
      (Nat.mul_le_mul_right ds lo) a).trans (Nat.le_add_right _ _)))
  · rcases lt_trichotomy (z/L) (j/L) with lo|eq|hi
    · left
      have ht := Nat.mul_le_mul_right q lo
      rw [Nat.succ_mul] at ht
      unfold site;omega
    · refine .inr (.inr ⟨by unfold site;rw [eq],?_⟩)
      intro he
      have rem : z%L = j%L := congrArg Fin.val he
      have hz₁ := Nat.div_add_mod z L
      rw [eq,rem,Nat.div_add_mod] at hz₁
      exact diff.elim (fun h => h rfl) (fun h => h hz₁.symm)
    · right;left
      have ht := Nat.mul_le_mul_right q hi
      rw [Nat.succ_mul] at ht
      unfold site;omega
  · exact .inr (.inl ((H.endRow hj i).trans ((Nat.add_le_add_left
      (Nat.mul_le_mul_right ds hi) a).trans (Nat.le_add_right _ _))))

omit [Field F] in
theorem written (x : F) {lane : Fin b}
    (pt : Index.Points s t p q lane (2^(e x).val)) :
    Enc (Image.codec e) t (word b p) lane x := by
  intro y
  unfold hit slot
  rw [wAdd]
  change bit (t.mem (word b (p+(e y).val))) lane = true ↔ y=x
  rw [pt _ (e y).isLt,ite_eq_left rfl,Nat.testBit_two_pow]
  simp [Fin.val_inj,e.injective.eq_iff,eq_comm]

omit [Field F] in
theorem other {q : ℕ} {e : F ≃ Fin q} {hL : 0<L} {hb : L≤b}
    {lane : Fin b} {v : ℕ} (pt : Index.Points s t p q lane v)
    (fr : Frame s t p q) (H : Stores e s a ds u z hL hb x)
    (fits : site a ds q L u z + q < 2^b)
    (diff : site a ds q L u z + q ≤ p ∨
      p+q ≤ site a ds q L u z ∨ site a ds q L u z = p ∧ channel b L z hL hb ≠ lane) :
    Stores e t a ds u z hL hb x := by
  intro y
  rw [←H y]
  unfold hit slot
  rw [wAdd]
  change bit (t.mem (word b (site a ds q L u z+(e y).val))) (channel b L z hL hb) = true ↔
      bit (s.mem (word b (site a ds q L u z+(e y).val))) (channel b L z hL hb) = true
  have hv := (e y).isLt
  have lim := word_exact (b:=b) (show site a ds q L u z + (e y).val < 2^b by omega)
  rcases diff with low|high|⟨same,ne⟩
  · rw [fr.mem _ (Or.inl (by rw [lim];omega))]
  · rw [fr.mem _ (Or.inr (by rw [lim];omega))]
  · rw [same,pt _ hv,ite_eq_right ne]


def carry (L k : ℕ) := if k%L+1=L then 1 else 0
theorem carry_next (hl : 0<L) (k : ℕ) :
    (k+1)/L = k/L + carry L k ∧
    carry L k * L ≤ k%L+1 ∧ (k+1)%L = k%L+1-carry L k * L := by
  have hm := Nat.mod_lt k hl
  have h := Nat.div_add_mod k L
  rw [Nat.mul_comm L] at h
  unfold carry
  split
  · have eq : (k+1)/L = k/L+1 :=
      Nat.div_eq_of_lt_le (by rw [Nat.succ_mul];omega)
        (by rw [Nat.succ_mul,Nat.succ_mul];omega)
    rw [Nat.mod_eq_sub_div_mul (x:=k+1),eq,Nat.one_mul,Nat.succ_mul]
    omega
  · have eq : (k+1)/L = k/L :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul];omega)
    rw [Nat.mod_eq_sub_div_mul (x:=k+1),eq,Nat.zero_mul]
    omega

def next : List Op :=
  [.alu .add 97 97 88,.alu .eq 95 97 252,.alu .mul 89 95 252,
   .alu .sub 97 97 89,.alu .mul 95 95 90,.alu .add 96 96 95,
   .alu .add 99 99 88,.alu .sub 94 94 88]

structure Row (s : State b) (q r n L a ds i : ℕ) : Prop where
  one : s.reg 88 = word b 1
  symbols : s.reg 90 = word b q
  init : s.reg 91 = word b (site a ds q L i (n+r))
  index : s.reg 92 = word b ((n+r)%L)
  rem : s.reg 93 = word b (r-i)
  count : s.reg 98 = word b i
  rank : s.reg 213 = word b r
  stride : s.reg 215 = word b ds
  lanes : s.reg 252 = word b L

structure Cursor (s : State b) (q r n L a ds i j : ℕ) : Prop where
  row : Row s q r n L a ds i
  todo : s.reg 94 = word b (r-j)
  col : s.reg 99 = word b j
  ptr : s.reg 96 = word b (site a ds q L i (n+r+j))
  lane : s.reg 97 = word b ((n+r+j)%L)

private theorem eq_test {x y : ℕ} (hx : x < 2^b) (hy : y < 2^b) :
    Bin.eval .eq (word b x) (word b y) = word b (if x=y then 1 else 0) := by
  rw [Bin.eval,word_exact hx,word_exact hy]

theorem advance (H : Shape b q r n L a ds) (U : Cursor s q r n L a ds i j) (hj : j<r) :
    Cursor (execute next s) q r n L a ds i (j+1) := by
  let h := U.row
  let k := n+r+j
  have ht : L < 2^b := H.limit.trans_lt Nat.lt_two_pow_self
  have hk := (Nat.succ_le_of_lt (Nat.mod_lt k H.lanes)).trans_lt ht
  have add : Bin.eval .add (s.reg 97) (s.reg 88) = word b (k%L+1) := by
    rw [U.lane,h.one,wAdd]
  have flag : Bin.eval .eq (Bin.eval .add (s.reg 97) (s.reg 88)) (s.reg 252) =
      word b (carry L k) := by rw [add,h.lanes,eq_test hk ht];rfl
  have carry' := carry_next H.lanes k
  have bound := H.count
  refine ⟨⟨h.one,h.symbols,h.init,h.index,h.rem,h.count,h.rank,h.stride,h.lanes⟩,?_,?_,?_,?_⟩
  · change Bin.eval .sub (s.reg 94) (s.reg 88) = _
    rw [U.todo,h.one,wSub (by omega) (by omega),Nat.sub_sub]
  · change Bin.eval .add (s.reg 99) (s.reg 88) = _
    rw [U.col,h.one,wAdd]
  · change Bin.eval .add (s.reg 96) (Bin.eval .mul
      (Bin.eval .eq (Bin.eval .add (s.reg 97) (s.reg 88)) (s.reg 252)) (s.reg 90)) = _
    rw [U.ptr,flag,h.symbols,wMul,wAdd]
    change word b (a+i*ds+k/L*q+carry L k*q) = word b (a+i*ds+(k+1)/L*q)
    rw [carry'.1,Nat.add_mul,Nat.add_assoc]
  · change Bin.eval .sub (Bin.eval .add (s.reg 97) (s.reg 88)) (Bin.eval .mul
      (Bin.eval .eq (Bin.eval .add (s.reg 97) (s.reg 88)) (s.reg 252)) (s.reg 252)) =
          word b ((k+1)%L)
    rw [flag,add,h.lanes,wMul,wSub hk carry'.2.1,carry'.2.2]


def setup (q : ℕ) : List Op :=
  [.mov 110 96,.mov 111 97,.lit 113 q,.alu .eq 112 98 99]

def select (e : F ≃ Fin q) := Cmd.branch 112
  (.op (.lit 114 (2^(e 1).val)))
  (block [.lit 114 (2^(e 0).val),.mov 114 114])

def put (e : F ≃ Fin q) := Cmd.seq (block (setup q)) (.seq (select e) Index.scatter)

theorem write (H : Shape b q r n L a ds) (U : Cursor s q r n L a ds i j) (hi : i < r)
    (hj : j < r) (e : F ≃ Fin q) :
    let p := site a ds q L i (n+r+j)
    let idx := channel b L (n+r+j) H.lanes H.limit
    ∃ t, Exec (put e) s (8+14*q) t ∧ Cursor t q r n L a ds i j ∧ Frame s t p q ∧
      Index.Points s t p q idx (2^(e (if i=j then 1 else 0)).val) := by
  intro p idx
  let v := execute (setup q) s
  have lim := H.count
  have eq : v.reg 112 = word b (if i=j then 1 else 0) := by
    change Bin.eval .eq (s.reg 98) (s.reg 99) = _
    rw [U.row.count,U.col,eq_test (by omega) (by omega)]
  let f : F := if i=j then 1 else 0
  have chosen : ∃ u, Exec (select e) v 3 u ∧ u.reg 114=word b (2^(e f).val) ∧
      u.reg 110=v.reg 110 ∧ u.reg 111=v.reg 111 ∧ u.reg 113=v.reg 113 ∧ u.mem=s.mem := by
    by_cases he : i=j
    · rw [ite_eq_left he] at eq
      have nz : v.reg 112 ≠ word b 0 := by rw [eq];exact wNonzero (by omega) (by omega)
      unfold f;rw [ite_eq_left he]
      exact ⟨_,.yes nz .op,rfl,rfl,rfl,rfl,rfl⟩
    · rw [ite_eq_right he] at eq
      unfold f;rw [ite_eq_right he]
      exact ⟨_,.no eq (block_exec _ _),rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨u,chosen,code,ptr,lane,num,mem⟩ := chosen
  have sx : p+q < 2^b := H.fits hi (by omega)
  have bit : Index.At u p q idx := by
    refine ⟨?_,?_,?_,sx,H.small⟩
    · rw [ptr,show v.reg 110 = word b p from U.ptr,word_exact (by omega)]
    · rw [lane,show v.reg 111 = word b idx.val from U.lane,word_exact (idx.isLt.trans Nat.lt_two_pow_self)]
    · rw [num,show v.reg 113 = word b q from rfl,word_exact (by omega)]
  have ok : (u.reg 114).val = 2^(e f).val := by
    rw [code,word_exact (Nat.pow_lt_pow_right (by decide) ((e f).isLt.trans_le H.alphabet))]
  obtain ⟨t,go,fr,pt⟩ := Index.write bit ok
  have putExec : Exec (put e) s (8+14*q) t := by
    rw [show 8+14*q=(setup q).length+(3+(14*q+1)) by simp [setup];omega]
    exact .seq (block_exec _ _) (.seq chosen go)
  have rr (z : Reg) (hz : z.val < 110 ∨ 121 < z.val) : t.reg z = s.reg z := by
    apply Rows.saved putExec
    have ne (i : Reg) (hi : 110 ≤ i.val ∧ i.val ≤ 121) : z ≠ i := by rintro rfl;omega
    simp [put,select,setup,block,Rows.saves,Rows.silent,Index.untouched z hz,ne 110 (by decide),
      ne 111 (by decide),ne 112 (by decide),ne 113 (by decide),ne 114 (by decide)]
  refine ⟨t,putExec,?_,⟨rr,fun z hz => (fr.mem z hz).trans (congrFun mem z)⟩,?_⟩
  · refine ⟨⟨(rr _ (by decide)).trans U.row.one,(rr _ (by decide)).trans U.row.symbols,
      (rr _ (by decide)).trans U.row.init,(rr _ (by decide)).trans U.row.index,
      (rr _ (by decide)).trans U.row.rem,(rr _ (by decide)).trans U.row.count,
      (rr _ (by decide)).trans U.row.rank,(rr _ (by decide)).trans U.row.stride,
      (rr _ (by decide)).trans U.row.lanes⟩,(rr _ (by decide)).trans U.todo,
      (rr _ (by decide)).trans U.col,(rr _ (by decide)).trans U.ptr,(rr _ (by decide)).trans U.lane⟩
  · unfold Index.Points at pt
    rw [mem] at pt
    exact pt

end WMI.PivotCache.Rebase
