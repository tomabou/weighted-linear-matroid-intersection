import WMI.PivotDual
import WMI.PivotLabels

/-!
# Linear-time scalar setup of both permanent slot maps

In physical order the first r slots contain the newly copied identity.
The remaining slots enumerate every non-copy label, including the original
identity padding. Each visit writes the forward and inverse arrays together.
-/
namespace WMI.PivotCache.SlotsInit
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk
open WMI.PivotCache.Labels

variable {b r n i j p m : ℕ} {s t z : State b}

def order (r n : ℕ) : Fin r ⊕ Fin n ≃ Fin (r+n) :=
  (Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (Nat.add_comm n r)))

def number (r n i : ℕ) := if i<r then n+i else i-r

theorem val (x : Fin r ⊕ Fin n) : (order r n x).val = number r n (slot x) := by
  cases x with
  | inl i =>
    change n+i.val = number r n i.val
    rw [number,ite_eq_left i.isLt]
  | inr j =>
    change j.val = number r n (r+j.val)
    unfold number;split <;> omega

theorem lt (hi : i < r+n) : number r n i < r+n := by unfold number;split <;> omega

theorem ne (hi : i < r+n) (hj : j < i) : number r n j ≠ number r n i := by
  unfold number;split_ifs <;> omega

theorem label (x : Fin n ⊕ Fin r) :
    order r (n+r) (.inr (finSumFinEquiv x)) = Seed.index r n (.inl x) := by
  apply Fin.ext
  cases x <;> rfl

theorem copy (i : Fin r) :
    order r (n+r) (.inl i) = Seed.index r n (.inr i) := rfl

def pick : Cmd := .seq (.op (.alu .lt 115 112 102)) (.branch 115
  (.op (.alu .add 115 114 112)) (.op (.alu .sub 115 112 102)))

def write : List Op :=
  [.alu .add 116 100 112,.store 116 115,.alu .add 116 101 115,.store 116 112,
   .alu .add 112 112 94,.alu .sub 113 113 94]
def body : Cmd := .seq pick (block write)
def loop : Cmd := .loop 113 body

structure Cursor (s : State b) (p r n i : ℕ) : Prop where
  fwd : s.reg 100 = word b p
  inv : s.reg 101 = word b (p+(r+n))
  row : s.reg 102 = word b r
  col : s.reg 114 = word b n
  one : s.reg 94 = word b 1
  pos : s.reg 112 = word b i
  todo : s.reg 113 = word b (r+n-i)

structure Partial (z s : State b) (p r n i : ℕ) : Prop where
  past : ∀ j < i, s.mem (word b (p+j)) = word b (number r n j) ∧
    s.mem (word b (p+(r+n)+number r n j)) = word b j
  frame : Load.Outside z s p (2*(r+n))

theorem pick_exec (C : Cursor s p r n i) (hi : i < r+n) (fit : r+n < 2^b) :
    ∃ t k, Exec pick s k t ∧ k ≤ 4 ∧ Cursor t p r n i ∧ t.mem=s.mem ∧
      t.reg 115 = word b (number r n i) := by
  let u := s.put 115 (Bin.eval .lt (s.reg 112) (s.reg 102))
  have h : u.reg 115 = word b (if i<r then 1 else 0) := by
    change Bin.eval .lt (s.reg 112) (s.reg 102) = _
    rw [C.pos,C.row,Bin.eval,word_exact (hi.trans fit),word_exact (by omega)]
  have first : Exec (.op (.alu .lt 115 112 102)) s 1 u := .op
  by_cases hh : i<r
  · rw [ite_eq_left hh] at h
    have hz : u.reg 115 ≠ word b 0 := by rw [h]; exact wNonzero (by omega) (by omega)
    refine ⟨(Op.alu .add 115 114 112).exec u,4,.seq first (.yes (d:=.op (.alu .sub 115 112 102)) hz (.op (o:=.alu .add 115 114 112))),by decide,
      ⟨C.fwd,C.inv,C.row,C.col,C.one,C.pos,C.todo⟩,rfl,?_⟩
    change Bin.eval .add (s.reg 114) (s.reg 112) = _
    rw [C.col,C.pos,wAdd,number,ite_eq_left hh]
  · rw [ite_eq_right hh] at h
    refine ⟨(Op.alu .sub 115 112 102).exec u,3,.seq first (.no (c:=.op (.alu .add 115 114 112)) h (.op (o:=.alu .sub 115 112 102))),by decide,
      ⟨C.fwd,C.inv,C.row,C.col,C.one,C.pos,C.todo⟩,rfl,?_⟩
    change Bin.eval .sub (s.reg 112) (s.reg 102) = _
    rw [C.pos,C.row,wSub (hi.trans fit) (by omega),number,ite_eq_right hh]

theorem store (C : Cursor s p r n i) (T : s.reg 115 = word b (number r n i)) (a : Word b) :
    (execute write s).mem a =
      if a = word b (p+(r+n)+number r n i) then word b i else
      if a = word b (p+i) then word b (number r n i) else s.mem a := by
  change (if a = Bin.eval .add (s.reg 101) (s.reg 115) then s.reg 112 else
    if a = Bin.eval .add (s.reg 100) (s.reg 112) then s.reg 115 else s.mem a) = _
  rw [C.inv,T,wAdd,C.fwd,C.pos,wAdd]

theorem step (C : Cursor s p r n i) (P : Partial z s p r n i) (hi : i < r+n)
    (fit : p+2*(r+n) ≤ 2^b) :
    ∃ t k, Exec body s k t ∧ k ≤ 10 ∧ Cursor t p r n (i+1) ∧ Partial z t p r n (i+1) := by
  obtain ⟨v,k,hv,hk,V,hm,T⟩ := pick_exec C hi (by omega)
  have hj := lt hi
  have a := word_exact (b:=b) (show p+i < 2^b by omega)
  have b' := word_exact (b:=b) (show p+(r+n)+number r n i < 2^b by omega)
  have stay (x : Word b) (hx : x.val ≠ p+i) (hy : x.val ≠ p+(r+n)+number r n i) :
      (execute write v).mem x = s.mem x := by
    rw [store V T,ite_eq_right (show x ≠ word b (p+(r+n)+number r n i) by
      intro h;rw [h,b'] at hy;contradiction),ite_eq_right (show x ≠ word b (p+i) by
      intro h;rw [h,a] at hx;contradiction),hm]
  refine ⟨_,k+6,.seq hv (block_exec _ _),by omega,⟨V.fwd,V.inv,V.row,V.col,V.one,?_,?_⟩,?_,?_⟩
  · change Bin.eval .add (v.reg 112) (v.reg 94) = _
    rw [V.pos,V.one,wAdd]
  · change Bin.eval .sub (v.reg 113) (v.reg 94) = _
    rw [V.todo,V.one,wSub (by omega) (by omega),Nat.sub_sub]
  · intro j h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with he|he
    · have hn := lt (he.trans hi)
      have hn' := ne hi he
      have h₁ := word_exact (b:=b) (show p+j < 2^b by omega)
      have h₂ := word_exact (b:=b) (show p+(r+n)+number r n j < 2^b by omega)
      rw [stay _ (by rw [h₁]; omega) (by rw [h₁]; omega),
        stay _ (by rw [h₂]; omega) (by rw [h₂]; omega)]
      exact P.past j he
    · subst j
      have hn : word b (p+i) ≠ word b (p+(r+n)+number r n i) := by
        intro hh;have hh' := congrArg Fin.val hh;rw [a,b'] at hh';omega
      rw [store V T,store V T,ite_eq_right hn,ite_eq_left rfl,ite_eq_left rfl]
      exact ⟨rfl,rfl⟩
  · intro x hx
    exact (stay x (by omega) (by omega)).trans (P.frame x hx)

theorem scan (C : Cursor s p r n i) (P : Partial z s p r n i) (count : i+m=r+n)
    (fit : p+2*(r+n) ≤ 2^b) :
    ∃ t k, Exec loop s k t ∧ k ≤ 12*m+1 ∧ Partial z t p r n (r+n) := by
  induction m generalizing s i with
  | zero =>
    have hx : i=r+n := by omega
    subst i
    exact ⟨s,1,.stop (by rw [C.todo,Nat.sub_self]),by omega,P⟩
  | succ m ih =>
    have hz : s.reg 113 ≠ word b 0 := by rw [C.todo];exact wNonzero (by omega) (by omega)
    obtain ⟨v,k,hv,hk,V,S⟩ := step C P (by omega) fit
    obtain ⟨t,j,ht,hj,T⟩ := ih V S (by omega)
    exact ⟨t,_,.more hz hv ht,by omega,T⟩

open WMI.PivotCache.Seed WMI.Cost
variable {F : Type} {d q : ℕ} {e : F ≃ Fin q} {a : Problem F r n}

def index (side : Bool) (r n : ℕ) := limit r n+(if side then 2 else 0)*cols r n
def inv (side : Bool) (r n : ℕ) := index side r n+cols r n
def stop (r n : ℕ) := limit r n+4*cols r n

def anchors (side : Bool) : List Op :=
  [.mov 102 92,.alu .mul 112 92 91,.alu .add 100 96 112,
   .lit 112 (if side then 2 else 0),.alu .mul 112 112 91,.alu .add 100 100 112,
   .alu .add 101 100 91]
def reset : List Op := [.lit 112 0,.mov 113 91,.alu .sub 114 91 102]

def select (side : Bool) := Seed.start ++ anchors side
def launch (side : Bool) := select side ++ reset
def init (side : Bool) := Cmd.seq (block (launch side)) loop

theorem addresses (side : Bool) (H : Boot.Raw s e a d) (hr : 0 < r)
    (fit : limit r n < 2^b) :
    let t := execute (select side) s
    t.reg 100 = word b (index side r n) ∧ t.reg 101 = word b (inv side r n) ∧
      t.reg 102 = word b r ∧ t.reg 91 = word b (cols r n) ∧
      t.reg 94 = word b 1 ∧ t.mem = s.mem := by
  intro t
  let v := execute start s
  have C := openCursor H hr fit
  have hw : v.reg 91 = word b (cols r n) := C.width
  have hr' : v.reg 92 = word b r := C.rows
  have hd : v.reg 96 = word b (second r n) := by
    simpa only [loc,Nat.zero_mul,Nat.add_zero] using C.rhs
  have ht : t = execute (anchors side) v := execute_append _ _ _
  have h₁ : t.reg 100 = word b (index side r n) := by
    rw [ht]
    change Bin.eval .add (Bin.eval .add (v.reg 96) (Bin.eval .mul (v.reg 92) (v.reg 91)))
      (Bin.eval .mul (word b (if side then 2 else 0)) (v.reg 91)) = _
    rw [hd,hw,hr',wMul,wMul,wAdd,wAdd]
    rfl
  refine ⟨h₁,?_,?_,?_,?_,?_⟩
  · have : t.reg 101 = Bin.eval .add (t.reg 100) (v.reg 91) := by rw [ht];rfl
    rw [this,h₁,hw,wAdd]; rfl
  · rw [ht]; exact hr'
  · rw [ht]; exact hw
  · rw [ht]; exact C.one
  · rw [ht];rfl

theorem cursor (side : Bool) (H : Boot.Raw s e a d) (hr : 0 < r)
    (fit : limit r n < 2^b) :
    Cursor (execute (launch side) s) (index side r n) r (n+r) 0 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := addresses side H hr fit
  rw [launch,execute_append]
  refine ⟨h₁,h₂,h₃,?_,h₅,rfl,h₄⟩
  change Bin.eval .sub ((execute (select side) s).reg 91)
    ((execute (select side) s).reg 102) = _
  rw [h₃,h₄,wSub (Seed.space hr fit).2.2.1 (by unfold cols;omega)]
  rw [cols,Nat.add_sub_cancel_left]

theorem bounds (side : Bool) (r n : ℕ) :
    limit r n ≤ index side r n ∧ index side r n+2*cols r n ≤ stop r n := by
  unfold index stop;split <;> simp <;> omega

theorem initialized (side : Bool) (H : Boot.Raw s e a d)
    (hr : 0 < r) (fit : stop r n < 2^b) :
    ∃ t k, Exec (init side) s k t ∧ k ≤ 35+12*cols r n ∧
      Load.Outside s t (index side r n) (2*cols r n) ∧
      Labels.Image t (index side r n) (inv side r n) (order r (n+r)) := by
  have hf : limit r n < 2^b := by unfold stop at fit;omega
  have h := (bounds side r n).2.trans fit.le
  have P : Partial s (execute (launch side) s) (index side r n) r (n+r) 0 := by
    refine ⟨by intro j hj;omega,?_⟩
    intro x _
    rw [launch,execute_append]
    exact congrFun (addresses side H hr hf).2.2.2.2.2 x
  obtain ⟨t,k,he,hk,pt⟩ := scan (cursor side H hr hf) P (Nat.zero_add _) h
  refine ⟨t,34+k,.seq (block_exec _ _) he,?_,pt.frame,⟨le_rfl,?_⟩,?_,?_⟩
  · unfold cols;omega
  · change index side r n+cols r n+cols r n ≤ _
    omega
  · intro x
    rw [val]
    exact (pt.past _ (slot_lt x)).1
  · intro x
    rw [val]
    exact (pt.past _ (slot_lt x)).2

theorem stop_le {g : ℕ} (hr : 0 < r) (hn : r ≤ n) (hg : 8 ≤ g) :
    stop r n ≤ Bank.ptr g n := by
  have hx : Cold.scratch r n + 4*cols r n ≤ (n+2)^6 := by
    have h : 16 ≤ (n+2)^4 := (by decide : 16 ≤ 3^4).trans (Nat.pow_le_pow_left (by omega) _)
    have aux := Nat.mul_le_mul_right ((n+2)^2) h
    rw [← Nat.pow_add] at aux
    apply le_trans _ aux
    unfold Cold.scratch Cold.right Cold.left cols
    nlinarith [Nat.mul_le_mul_right n hn]
  have ht := limit_le hr hn 0
  have hu : 2 ≤ (n+2)^2 := (by decide : 2 ≤ 3^2).trans (Nat.pow_le_pow_left (by omega) _)
  have hv := Nat.mul_le_mul_right ((n+2)^6) hu
  rw [← Nat.pow_add] at hv
  have hw := hv.trans (Nat.pow_le_pow_right (by omega) hg)
  unfold stop Bank.ptr
  norm_num at ht hv hw
  omega

end WMI.PivotCache.SlotsInit
