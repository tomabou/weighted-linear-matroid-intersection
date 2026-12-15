import WMI.SearchNavSpec
import WMI.PackedWalk
import WMI.PackedRows

/-! One fixed, register-only descent in the actual padded DFS geometry.
An interior cut needs one comparison per level. -/
namespace WMI.Search.Build.Nav
open WMI.RAM WMI.Packed.Walk
variable {b : ℕ} {G : Grid b} {d h j p i : ℕ} {s t : State b}

def setup : List Op := [.lit 40 0,.mov 42 36,.mov 44 39,.lit 45 1,.lit 46 6,.lit 47 2,.lit 48 1]
def snap : List Op := [.alu .shr 49 44 45,.alu .add 34 40 49,.alu .eq 33 34 35]
def accept : List Op := [.alu .add 41 40 44,.alu .mul 43 46 49,.alu .sub 43 43 47,
  .alu .mul 43 43 37,.alu .add 43 42 43,.lit 48 0]
def route : Op := .alu .lt 33 35 34
def below : List Op := [.alu .mul 43 46 49,.alu .sub 43 43 45,.alu .mul 43 43 37,.alu .add 42 42 43]
def above : List Op := [.mov 40 34,.alu .add 42 42 37]
def reduce : Op := .mov 44 49
def descend : Cmd := .seq (.op route) (.seq (.branch 33 (block below) (block above)) (.op reduce))
def body : Cmd := .seq (block snap) (.branch 33 (block accept) descend)
def loop : Cmd := .loop 48 body
def code : Cmd := .seq (block setup) loop

structure Header (G : Grid b) (s : State b) (d i : ℕ) : Prop where
  index : s.reg 35=word b i
  root : s.reg 36=word b d
  stride : s.reg 37=word b G.step
  whole : s.reg 39=word b (2^G.height)

structure Cursor (G : Grid b) (s : State b) (i h j p : ℕ) : Prop where
  index : s.reg 35=word b i
  stride : s.reg 37=word b G.step
  start : s.reg 42=word b p
  low : s.reg 40=word b j
  width : s.reg 44=word b (2^h)
  one : s.reg 45=word b 1
  six : s.reg 46=word b 6
  two : s.reg 47=word b 2
  busy : s.reg 48=word b 1

structure Middle (s : State b) (i h j : ℕ) : Prop where
  half : s.reg 49=word b (2^h)
  middle : s.reg 34=word b (j+2^h)
  flag : s.reg 33=word b (if i=j+2^h then 1 else 0)

structure Result (G : Grid b) (s : State b) (i h j p : ℕ) : Prop where
  index : s.reg 35=word b i
  low : s.reg 40=word b j
  high : s.reg 41=word b (j+2^(h+1))
  start : s.reg 42=word b p
  line : s.reg 43=word b (leftBase G p h)

theorem header_init (A : Header G s d i) : Cursor G (execute setup s) i G.height 0 d :=
  ⟨A.index,A.stride,A.root,rfl,A.whole,rfl,rfl,rfl,rfl⟩

theorem snap_exec (A : Cursor G s i (h+1) j p)
    (width : 1 < b) (inside : 2^(h+1) < 2^b) (idx : i < 2^b) (fit : j+2^h < 2^b) :
    let u := execute snap s
    Cursor G u i (h+1) j p ∧ Middle u i h j := by
  intro u
  have shift : Bin.eval .shr (s.reg 44) (s.reg 45)=word b (2^h) := by
    rw [A.width,A.one,Bin.eval,word_exact (width.trans Nat.lt_two_pow_self),
      ite_eq_left width,word_exact inside,Nat.shiftRight_eq_div_pow,Nat.pow_succ]
    congr 1
    omega
  have hj : Bin.eval .add (s.reg 40) (Bin.eval .shr (s.reg 44) (s.reg 45))=word b (j+2^h) := by
    rw [shift,A.low,wAdd]
  have flag : Bin.eval .eq (Bin.eval .add (s.reg 40) (Bin.eval .shr (s.reg 44) (s.reg 45))) (s.reg 35)=
      word b (if i=j+2^h then 1 else 0) := by
    rw [hj,A.index,Bin.eval,word_exact fit,word_exact idx]
    by_cases same : i=j+2^h
    · simp [same]
    · simp [same,Ne.symm same]
  exact ⟨⟨A.index,A.stride,A.start,A.low,A.width,A.one,A.six,A.two,A.busy⟩,⟨shift,hj,flag⟩⟩

theorem accept_exec (A : Cursor G s i (h+1) j p)
    (M : Middle s i h j) (fit : 6*2^h < 2^b) :
    let u := execute accept s
    Result G u i h j p ∧ u.reg 48=word b 0 := by
  intro u
  have mul : Bin.eval .mul (s.reg 46) (s.reg 49)=word b (6*2^h) := by
    rw [A.six,M.half,wMul]
  have sub : Bin.eval .sub (Bin.eval .mul (s.reg 46) (s.reg 49)) (s.reg 47)=word b (6*2^h-2) := by
    rw [mul,A.two,wSub fit (by have := Nat.two_pow_pos h;omega)]
  refine ⟨⟨A.index,A.low,?_,A.start,?_⟩,rfl⟩
  · change Bin.eval .add (s.reg 40) (s.reg 44)=_
    rw [A.low,A.width,wAdd]
  · change Bin.eval .add (s.reg 42) (Bin.eval .mul
      (Bin.eval .sub (Bin.eval .mul (s.reg 46) (s.reg 49)) (s.reg 47)) (s.reg 37))=_
    rw [sub,A.start,A.stride,wMul,wAdd,left_eq]

theorem descend_exec (A : Cursor G s i (h+1) j p) (M : Middle s i h j)
    (idx : i < 2^b) (fit : j+2^h < 2^b) (big : 6*2^h < 2^b) (width : 1 < b) :
    ∃ u k, Exec descend s k u ∧ k ≤ 8 ∧
      if i < j+2^h then Cursor G u i h j (p+delta G h+G.step+G.step+G.step)
      else Cursor G u i h (j+2^h) (p+G.step) := by
  let v := route.exec s
  have turn : v.reg 33=word b (if i < j+2^h then 1 else 0) := by
    change Bin.eval .lt (s.reg 35) (s.reg 34)=_
    rw [A.index,M.middle,Bin.eval,word_exact idx,word_exact fit]
  by_cases low : i < j+2^h
  · have yes : v.reg 33≠word b 0 := by
      rw [turn,ite_eq_left low]
      exact wNonzero (width.trans Nat.lt_two_pow_self) (by decide)
    let w := execute below v
    let u := reduce.exec w
    have out : u.reg 42=word b (p+delta G h+G.step+G.step+G.step) := by
      change Bin.eval .add (s.reg 42) (Bin.eval .mul
        (Bin.eval .sub (Bin.eval .mul (s.reg 46) (s.reg 49)) (s.reg 45)) (s.reg 37))=_
      rw [A.start,A.six,M.half,A.one,A.stride,wMul,wSub big (by have := Nat.two_pow_pos h;omega),
        wMul,wAdd,lower_eq]
    refine ⟨u,8,.seq .op (.seq (.yes yes (block_exec below v)) .op),by decide,?_⟩
    rw [ite_eq_left low]
    exact ⟨A.index,A.stride,out,A.low,M.half,A.one,A.six,A.two,A.busy⟩
  · have no : v.reg 33=word b 0 := by rw [turn,ite_eq_right low]
    let w := execute above v
    let u := reduce.exec w
    have out : u.reg 42=word b (p+G.step) := by
      change Bin.eval .add (s.reg 42) (s.reg 37)=_
      rw [A.start,A.stride,wAdd]
    refine ⟨u,5,.seq .op (.seq (.no no (block_exec above v)) .op),by decide,?_⟩
    rw [ite_eq_right low]
    exact ⟨A.index,A.stride,out,M.middle,M.half,A.one,A.six,A.two,A.busy⟩


theorem locate (A : Cursor G s i h j p) (position : PlaceAt G d h j p)
    (width : 1 < b) (power : 6*2^G.height < 2^b) (low : j < i) (high : i < j+2^h) :
    ∃ t tick H J P, Exec loop s tick t ∧ tick ≤ 14*h+1 ∧
      PlaceAt G d (H+1) J P ∧ i=J+2^H ∧ Result G t i H J P := by
  induction h generalizing j p s with
  | zero => simp at high;omega
  | succ h ih =>
    have edge := position.between.1
    have w : (2:ℕ)^(h+1) ≤ 2^G.height := by omega
    have w' : 2^h ≤ 2^G.height := by
      rw [Nat.pow_succ] at w
      omega
    have wide : (2:ℕ)^G.height < 2^b := by omega
    have idx : i < 2^b := by omega
    have mid : j+2^h < 2^b := by
      rw [Nat.pow_succ] at edge
      omega
    have big : 6*2^h < 2^b := (Nat.mul_le_mul_left _ w').trans_lt power
    let u := execute snap s
    obtain ⟨B,M⟩ := snap_exec A width (w.trans_lt wide) idx mid
    have run : s.reg 48≠word b 0 := by
      rw [A.busy]
      exact wNonzero (width.trans Nat.lt_two_pow_self) (by decide)
    by_cases same : i=j+2^h
    · have yes : u.reg 33≠word b 0 := by
        rw [M.flag,ite_eq_left same]
        exact wNonzero (width.trans Nat.lt_two_pow_self) (by decide)
      obtain ⟨header,stops⟩ := accept_exec B M big
      refine ⟨_,14,h,j,p,.more run (.seq (block_exec _ _) (.yes yes (block_exec _ _))) (.stop stops),
        by omega,position,same,header⟩
    · have no : u.reg 33=word b 0 := by rw [M.flag,ite_eq_right same]
      obtain ⟨v,k,E,K,P⟩ := descend_exec B M idx mid big width
      have step : Exec body s (3+(1+k)) v := .seq (block_exec snap s) (.no no E)
      by_cases goes : i < j+2^h
      · rw [ite_eq_left goes] at P
        obtain ⟨t,tick,H,J,F,tail,tc,loc,eq,data⟩ := ih P position.lo low goes
        exact ⟨t,_,H,J,F,.more run step tail,by omega,loc,eq,data⟩
      · rw [ite_eq_right goes] at P
        have q : i < j+2^h+2^h := by simpa only [Nat.pow_succ,Nat.mul_two,Nat.add_assoc] using high
        obtain ⟨t,tick,H,J,F,tail,tc,loc,eq,data⟩ := ih P position.hi (by omega) q
        exact ⟨t,_,H,J,F,.more run step tail,by omega,loc,eq,data⟩

theorem finds (A : Header G s d i) (width : 1 < b) (power : 6*2^G.height < 2^b)
    (low : 0 < i) (high : i < 2^G.height) :
    ∃ t tick H J P, Exec code s tick t ∧ tick ≤ 14*G.height+8 ∧
      PlaceAt G d (H+1) J P ∧ i=J+2^H ∧ Result G t i H J P := by
  obtain ⟨t,k,H,J,P,E,K,L,I,O⟩ := locate (header_init A) (.root : PlaceAt G d G.height 0 d)
    width power low (by simpa using high)
  exact ⟨_,_,H,J,P,.seq (block_exec setup s) E,by change 7+k ≤ _;omega,L,I,O⟩

def Protected (i : Reg) := i.val < 33 ∨ 34 < i.val ∧ i.val < 40 ∨ 49 < i.val

theorem keeps {tick : ℕ} (run : Exec code s tick t) (i : Reg) (hi : Protected i) :
    t.reg i=s.reg i := by
  apply WMI.Packed.Rows.saved run
  have no (r : Reg) (h : ¬Protected r) : i≠r := by rintro rfl;exact h hi
  simp [code,setup,loop,body,snap,accept,descend,route,below,above,reduce,block,
    WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,
    no 33 (by unfold Protected;decide),no 34 (by unfold Protected;decide),no 40 (by unfold Protected;decide),no 41 (by unfold Protected; decide),
    no 42 (by unfold Protected;decide),no 43 (by unfold Protected;decide),no 44 (by unfold Protected;decide),no 45 (by unfold Protected; decide),
    no 46 (by unfold Protected;decide),no 47 (by unfold Protected;decide),no 48 (by unfold Protected;decide),no 49 (by unfold Protected;decide)]

private def readOnly : Cmd → Bool
  | .skip => true
  | .op (.store ..) => false
  | .op _ => true
  | .seq a c | .branch _ a c => readOnly a && readOnly c
  | .loop _ c => readOnly c

private theorem mem_safe {cmd : Cmd} {tick : ℕ} (E : Exec cmd s tick t)
    (clean : readOnly cmd=true) : t.mem=s.mem := by
  induction E with
  | skip | stop => rfl
  | @op s o => cases o <;> first | rfl | contradiction
  | seq f g ihF ihG =>
    obtain ⟨A,B⟩ := (Bool.and_eq_true _ _).mp clean
    exact (ihG B).trans (ihF A)
  | yes _ _ ih => exact ih ((Bool.and_eq_true _ _).mp clean).1
  | no _ _ ih => exact ih ((Bool.and_eq_true _ _).mp clean).2
  | more _ _ _ ihF ihG => exact (ihG clean).trans (ihF clean)

theorem memory {tick : ℕ} (E : Exec code s tick t) : t.mem=s.mem :=
  mem_safe E (by decide)

theorem finds_line (A : Header G s d i) (width : 1 < b) (power : 6*2^G.height < 2^b)
    (low : 0 < i) (high : i < 2^G.height) :
    ∃ t tick H J P, Exec code s tick t ∧ tick≤14*G.height+8 ∧
      PlaceAt G d (H+1) J P ∧ i=J+2^H ∧ Result G t i H J P ∧
      whereAt G d i=some ⟨H,J,P⟩ ∧ t.reg 43=word b (lineAt G d i) ∧
      t.mem=s.mem ∧ ∀ j : Reg, Protected j → t.reg j=s.reg j := by
  obtain ⟨t,k,H,J,P,E,K,L,I,O⟩ := finds A width power low high
  have atV : whereAt G d i=some ⟨H,J,P⟩ := by unfold whereAt;rw [I];exact midpoint_at L
  have exactLine : t.reg 43=word b (lineAt G d i) := by rw [I,lineAt_of L];exact O.line
  exact ⟨_,_,_,_,_,E,K,L,I,O,atV,exactLine,memory E,keeps E⟩


theorem power_of_sized {U : ℕ} (B : Sized G U d) (pos : 0 < G.height) :
    6*2^G.height<2^b := by
  have P : 2≤(2:ℕ)^G.height :=
    Nat.pow_le_pow_right (by decide : 0< (2:ℕ)) pos
  have R : 6*2^G.height≤2*(span G.height+1) := by unfold span;omega
  have E : 2≤G.step := by have := B.gap;omega
  have S := Nat.mul_le_mul_right (span G.height+1) E
  have T : (span G.height+1)*G.step≤G.out d := by
    unfold Grid.out atEnd
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have width := B.spanFit
  have S' : 2*(span G.height+1)≤(span G.height+1)*G.step := by simpa only [Nat.mul_comm] using S
  exact (R.trans (S'.trans T)).trans_lt (by omega)

theorem finds_sized {U : ℕ} (A : Header G s d i) (B : Sized G U d)
    (low : 0 < i) (high : i < 2^G.height) :
    ∃ t tick H J P, Exec code s tick t ∧ tick≤14*G.height+8 ∧
      PlaceAt G d (H+1) J P ∧ i=J+2^H ∧ Result G t i H J P ∧
      whereAt G d i=some ⟨H,J,P⟩ ∧ t.reg 43=word b (lineAt G d i) ∧
      t.mem=s.mem ∧ ∀ j : Reg, Protected j → t.reg j=s.reg j := by
  have pos : 0<G.height := by
    by_contra! hz
    have eq : G.height=0 := by omega
    rw [eq,Nat.pow_zero] at high
    omega
  have power := power_of_sized B pos
  have width : 1<b := by
    by_contra! h
    have P := Nat.pow_le_pow_right (by decide : 0<2) h
    have R := Nat.two_pow_pos G.height
    omega
  exact finds_line A width power low high

end WMI.Search.Build.Nav
