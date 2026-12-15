import WMI.SearchLeafModeRAM
import WMI.SearchCutoffFromRankExec
import Mathlib.Data.Nat.Bitwise

/-! # Real sorted-record input to one leaf scatter step
Each step loads the actual sorted index, both normalized priority
words and the already evaluated directed-mate bit. The exhausted cursor
is reused by the caller; no expanded per-record cut tape is generated.
-/
namespace WMI.Search.LeafCursor.Native
open WMI.RAM WMI.Packed WMI.Packed.Walk

variable {b d j e m p a cut k best : ℕ} {s t : State b}

structure Point where
  tag : ℕ
  side : Bool
  tier : ℕ
  opposite : ℕ
  mate : Bool

def Point.idx (v : Point) := 2*v.tag+v.side.toNat
def Point.alt (v : Point) := 2*v.tag+(!v.side).toNat
def Point.rank (v : Point) := 2*v.tier
def Point.other (v : Point) := 2*v.opposite+1

structure Stream (s : State b) (d j e m p a : ℕ) : Prop where
  sorted : s.reg 60=word b d
  left : s.reg 61=word b j
  keys : s.reg 62=word b e
  gate : s.reg 63=word b a
  modes : s.reg 64=word b m
  ranks : s.reg 65=word b p
  one : s.reg 66=word b 1
  four : s.reg 67=word b 4
  row : s.reg 68=word b 32

structure Image (s : State b) (d e a : ℕ) (x : Point) : Prop where
  idx : s.mem (word b d)=word b x.idx
  tier : s.mem (word b (e+4*x.idx))=word b x.tier
  opposite : s.mem (word b (e+4*x.alt))=word b x.opposite
  mate : s.mem (word b (a+x.idx))=word b x.mate.toNat

def begin : List Op :=
  [.load 69 60,.alu .add 60 60 66,.alu .sub 61 61 66,
   .alu .band 102 69 66,.alu .shr 70 69 66,.alu .bxor 72 69 66,
   .alu .mul 73 69 67,.alu .add 73 62 73,.load 103 73,
   .alu .add 103 103 103,.mov 56 103,
   .alu .mul 73 72 67,.alu .add 73 62 73,.load 104 73,
   .alu .add 104 104 104,.alu .add 104 104 66,
   .alu .add 101 63 69,.load 101 101,
   .alu .mul 71 70 68,.alu .add 105 64 71,.alu .add 106 65 71]

def step : Cmd := .seq (block begin) (.seq LeafCursor.command ModeRAM.command)

theorem record_ops (x : Point) (w : x.idx<2^b) (bwide : 1<b) :
    Bin.eval .band (word b x.idx) (word b 1)=word b x.side.toNat ∧
    Bin.eval .shr (word b x.idx) (word b 1)=word b x.tag ∧
    Bin.eval .bxor (word b x.idx) (word b 1)=word b x.alt := by
  obtain ⟨O,I⟩ := Cuts.indices (x:=⟨x.side,x.tag,x.tier,0⟩) w bwide
  refine ⟨O,I,?_⟩
  have p : (word b 1).val=1 := word_exact (bwide.trans Nat.lt_two_pow_self)
  rw [Bin.eval,word_exact w,p]
  have one (n : ℕ) : (2*n ^^^ 1)=2*n+1 := by
    exact Nat.xor_one_of_even ⟨n,by omega⟩
  have alt (n : ℕ) : ((2*n+1) ^^^ 1)=2*n := by
    rw [Nat.xor_one_of_odd (show Odd (2*n+1) from ⟨n,rfl⟩)]
    omega
  cases h : x.side
  · simp [Point.idx,Point.alt,h,one]
  · simpa [Point.idx,Point.alt,h] using congrArg (word b) (alt x.tag)

theorem fetch {x : Point} (S : Stream s d (j+1) e m p a)
    (R : Image s d e a x) (count : j+1<2^b) (idx : x.idx<2^b) (bwide : 1<b) :
    let z := execute begin s
    Stream z (d+1) j e m p a ∧
      (∀ rr : Reg, rr.val<56 → z.reg rr=s.reg rr) ∧ z.reg 56=word b x.rank ∧
      z.mem=s.mem ∧
      z.reg 101=word b x.mate.toNat ∧ z.reg 102=word b x.side.toNat ∧
      z.reg 103=word b x.rank ∧ z.reg 104=word b x.other ∧
      z.reg 105=word b (m+32*x.tag) ∧ z.reg 106=word b (p+32*x.tag) := by
  intro z
  have ⟨ha,hp,hx⟩ := record_ops x idx bwide
  let y := s.mem (s.reg 60)
  have rk : y=word b x.idx := by unfold y;rw [S.sorted,R.idx]
  have hit : s.mem (Bin.eval .add (s.reg 62) (Bin.eval .mul y (s.reg 67)))=word b x.tier := by
    rw [S.keys,S.four,rk,wMul,wAdd,Nat.mul_comm x.idx,R.tier]
  have mate' : s.mem (Bin.eval .add (s.reg 63) y)=word b x.mate.toNat := by
    rw [S.gate,rk,wAdd,R.mate]
  have opposite' : s.mem (Bin.eval .add (s.reg 62)
      (Bin.eval .mul (Bin.eval .bxor y (s.reg 66)) (s.reg 67)))=word b x.opposite := by
    rw [S.keys,S.one,S.four,rk,hx,wMul,wAdd,Nat.mul_comm x.alt,R.opposite]
  have current : z.reg 103=word b x.rank := by
    let q₀ := s.mem (Bin.eval .add (s.reg 62) (Bin.eval .mul y (s.reg 67)))
    change Bin.eval .add q₀ q₀=_
    unfold q₀
    rw [hit,wAdd,Point.rank,Nat.two_mul]
  have label : Bin.eval .shr y (s.reg 66)=word b x.tag := by rw [rk,S.one,hp]
  refine ⟨⟨?_,?_,S.keys,S.gate,S.modes,S.ranks,S.one,S.four,S.row⟩,?_,current,rfl,mate',?_,
    current,?_,?_,?_⟩
  · change Bin.eval .add (s.reg 60) (s.reg 66)=_
    rw [S.sorted,S.one,wAdd]
  · change Bin.eval .sub (s.reg 61) (s.reg 66)=_
    rw [S.left,S.one,wSub count (by omega)]
    rfl
  · intro rr hr
    exact Rows.saved (block_exec _ _) rr (by
      have ne (w : Reg) (hw : 56≤w.val) : rr≠w := by intro E;subst w;omega
      simp [begin,block,Rows.saves,Rows.silent,ne 69 (by decide),ne 60 (by decide),
        ne 61 (by decide),ne 102 (by decide),ne 70 (by decide),ne 72 (by decide),ne 73 (by decide),
        ne 103 (by decide),ne 56 (by decide),ne 104 (by decide),ne 101 (by decide),ne 71 (by decide),
        ne 105 (by decide),ne 106 (by decide)])
  · change Bin.eval .band y (s.reg 66)=_
    rw [rk,S.one,ha]
  · let Q := s.mem (Bin.eval .add (s.reg 62)
      (Bin.eval .mul (Bin.eval .bxor y (s.reg 66)) (s.reg 67)))
    change Bin.eval .add (Bin.eval .add Q Q) (s.reg 66)=_
    unfold Q
    rw [opposite',S.one,wAdd,wAdd,Point.other,Nat.two_mul]
  · change Bin.eval .add (s.reg 64) (Bin.eval .mul (Bin.eval .shr y (s.reg 66)) (s.reg 68))=_
    rw [S.modes,S.row,label,wMul,wAdd,Nat.mul_comm x.tag]
  · change Bin.eval .add (s.reg 65) (Bin.eval .mul (Bin.eval .shr y (s.reg 66)) (s.reg 68))=_
    rw [S.ranks,S.row,label,wMul,wAdd,Nat.mul_comm x.tag]

structure Round (s : State b) (a : ℕ) (xs : List ℕ) (best : ℕ) : Prop where
  atCut : s.reg 53=word b a
  count : s.reg 54=word b xs.length
  last : s.reg 55=word b best
  one : s.reg 51=word b 1
  two : s.reg 52=word b 2

theorem next {x : Point} {xs : List ℕ} {u : ℕ}
    (S : Stream s d (j+1) e m p a) (I : Image s d e a x)
    (A : Round s u xs best) (T : Tape s u xs) (sorted : xs.Pairwise (·≤·))
    (fcount : j+1<2^b) (fidx : x.idx<2^b) (bwide : 1<b)
    (fcut : xs.length<2^b) (fseed : best<2^b) (fhere : x.rank<2^b) (fother : x.other<2^b)
    (fm : m+32*x.tag+32≤2^b) (fp : p+32*x.tag+32≤2^b)
    (sep : m+32*x.tag+32≤p+32*x.tag ∨ p+32*x.tag+32≤m+32*x.tag) :
    ∃ t tick passed rest, xs=passed++rest ∧
      Exec step s tick t ∧ tick≤74+9*passed.length ∧
      (∀ y∈passed, y≤x.rank) ∧ (∀ y∈rest, x.rank<y) ∧
      Stream t (d+1) j e m p a ∧ Round t (u+2*passed.length) rest (passed.getLastD best) ∧
      ModeRAM.Out t x.side (m+32*x.tag) (p+32*x.tag) x.rank
        (ModeRAM.target x.side x.mate (passed.getLastD best) x.other) ∧
      ModeRAM.Frame s t x.side (m+32*x.tag) (p+32*x.tag) := by
  let z := execute begin s
  obtain ⟨Q,saveZ,ar,mem,mt,si,rr,opp,ma,ra⟩ := fetch S I fcount fidx bwide
  have W : LeafCursor.Args z u xs.length best x.rank :=
    ⟨(saveZ 53 (by decide)).trans A.atCut,(saveZ 54 (by decide)).trans A.count,
      (saveZ 55 (by decide)).trans A.last,ar,(saveZ 51 (by decide)).trans A.one,
      (saveZ 52 (by decide)).trans A.two⟩
  have bz : 1<2^b := bwide.trans Nat.lt_two_pow_self
  obtain ⟨v,l,passed,rest,sp,go,paid,lo,hi,B,mv⟩ :=
    LeafCursor.advance W (show Tape z u xs from T) fcut fhere bz sorted
  have saveV (rr : Reg) (h : rr.val<53 ∨ rr=56 ∨ 59<rr.val) :=
    Rows.saved go rr (LeafCursor.saves rr h)
  have V : ModeRAM.Args v x.side x.mate (passed.getLastD best) x.rank x.other
      (m+32*x.tag) (p+32*x.tag) :=
    ⟨(saveV 101 (by decide)).trans mt,(saveV 102 (by decide)).trans si,(saveV 103 (by decide)).trans rr,
      (saveV 104 (by decide)).trans opp,B.best,(saveV 105 (by decide)).trans ma,(saveV 106 (by decide)).trans ra⟩
  have fbest : (passed.getLastD best)<2^b := by
    cases hp : passed with
    | nil => exact fseed
    | cons y ys =>
      have HM : (y::ys).getLastD best∈y::ys := by
        simpa only [List.getLastD_cons] using (List.getLastD_mem_cons (a:=y) (l:=ys))
      rw [hp] at lo
      exact (lo _ HM).trans_lt fhere
  obtain ⟨t,l',write,paid',out,fr⟩ := ModeRAM.emit_all V fbest fother bz fm fp sep
  have outsave (j : Reg) (h : j.val<107) := Rows.saved write j (ModeRAM.saves j (.inl h))
  have stream (rr : Reg) (h : 60≤rr.val ∧ rr.val≤68) : t.reg rr=z.reg rr :=
    (outsave rr (by omega)).trans (saveV rr (.inr (.inr (by omega))))
  refine ⟨t,21+(l+l'),passed,rest,sp,.seq (block_exec _ _) (.seq go write),by omega,lo,hi,?_,?_,out,?_⟩
  · exact ⟨(stream 60 (by decide)).trans Q.sorted,(stream 61 (by decide)).trans Q.left,
      (stream 62 (by decide)).trans Q.keys,(stream 63 (by decide)).trans Q.gate,
      (stream 64 (by decide)).trans Q.modes,(stream 65 (by decide)).trans Q.ranks,
      (stream 66 (by decide)).trans Q.one,(stream 67 (by decide)).trans Q.four,
      (stream 68 (by decide)).trans Q.row⟩
  · exact ⟨(outsave 53 (by decide)).trans B.atCut,(outsave 54 (by decide)).trans B.left,
      (outsave 55 (by decide)).trans B.best,(outsave 51 (by decide)).trans B.one,
      (outsave 52 (by decide)).trans B.two⟩
  · intro q off
    exact (fr q off).trans ((congrFun mv q).trans (congrFun mem q))

end WMI.Search.LeafCursor.Native
