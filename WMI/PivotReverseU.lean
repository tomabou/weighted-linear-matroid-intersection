import WMI.PivotReverseStride
import WMI.PivotCrossTransposeCache
import WMI.PivotMirror

/-! # Append just one row of the transposed correction factor

The primal pivot already writes the kth scalar U entries in the mirror.
A charged strided pass extracts those scalars. The entire transposed U is
never rebuilt per pivot; only row k is packed into its resident bank.
Unwritten tail lanes need not be read as field symbols.
-/
namespace WMI.PivotCache.ReverseU
open WMI.RAM WMI.Packed WMI.Packed.Load WMI.Packed.Walk
variable {F : Type} [Field F] {b q r n L u scan base k : ℕ} {s t : State b}
  {e : F ≃ Fin q} {C : Cache F r n}

def Image (e : F ≃ Fin q) (C : Cache F r n) (s : State b) (base L : ℕ)
    (hL : 0<L) (hb : L≤b) : Prop :=
  ∀ (h : Fin C.history.length) (i : Fin r),
    Enc (Packed.Image.codec e) s (word b (base+h.val*Rows.stride r q L+(i.val/L)*q))
      ⟨i.val%L,(Nat.mod_lt _ hL).trans_le hb⟩ (C.left i h)

structure Args (s : State b) (u scan base rank lanes k q : ℕ) : Prop where
  raw : s.reg 244 = word b u
  temp : s.reg 245 = word b scan
  dst : s.reg 246 = word b base
  stride : s.reg 247 = word b (Rows.stride rank q lanes)
  rank : s.reg 248 = word b rank
  lanes : s.reg 249 = word b lanes
  count : s.reg 85 = word b (k+1)

structure Room (b q r L u scan base k : ℕ) : Prop where
  hq : q<2^b
  rank : r<2^b
  count : k+1<2^b
  space : u+r*(r+1)≤scan
  order : scan+r≤base
  endFit : base+(k+1)*Rows.stride r q L≤2^b
  slot : k≤r

def setCopy : List Op :=
  [.lit 157 1, .alu .sub 153 85 157, .alu .add 154 248 157,
   .alu .add 155 244 153, .mov 156 245, .mov 158 248]

def setPack (q : ℕ) : List Op :=
  [.mov 11 245,.alu .mul 12 153 247,.alu .add 12 246 12,
   .mov 13 248,.lit 14 q,.lit 15 1,.lit 16 1,.mov 17 249]

def code (q : ℕ) := Cmd.seq (block setCopy)
  (.seq ReverseStride.code (.seq (block (setPack q)) Rows.table))

def ticks (q r L : ℕ) := 6+((1+7*r)+(8+Rows.ticks 1 r q L))

theorem saves (q : ℕ) (z : Reg) (h : 24≤z.val) (h' : z.val<153 ∨ 159<z.val) :
    Rows.saves z (code q)=true := by
  have lo (a : Reg) (ha : a.val<24) : z≠a := by intro eq; subst z; omega
  have hi (a : Reg) (ha : 153≤a.val ∧ a.val≤159) : z≠a := by intro eq; subst z; omega
  have rest : Rows.saves z Rows.table=true := by
    unfold Rows.table Rows.row Rows.line Rows.chunk Rows.prep Rows.choose Rows.advance
    unfold Load.packer Load.body Load.setup Load.read Load.finish Load.init
    simp [block,Rows.saves,Rows.silent,lo 0 (by decide),lo 1 (by decide),lo 2 (by decide),
      lo 3 (by decide),lo 4 (by decide),lo 5 (by decide),lo 6 (by decide),lo 7 (by decide),lo 8 (by decide),
      lo 9 (by decide),lo 10 (by decide),lo 11 (by decide),lo 12 (by decide),lo 15 (by decide),
      lo 19 (by decide),lo 23 (by decide)]
  simp [code,setCopy,setPack,block,Rows.saves,Rows.silent,
    ReverseStride.saves z (by omega),rest,hi 153 (by decide),hi 154 (by decide),
    hi 155 (by decide),hi 156 (by decide),hi 157 (by decide),hi 158 (by decide),
    lo 11 (by decide),lo 12 (by decide),lo 13 (by decide),lo 14 (by decide),lo 15 (by decide),
    lo 16 (by decide),lo 17 (by decide)]

private theorem slot_below (R : Room b q r L u scan base k) (i : Fin r) :
    u+k+i.val*(r+1)<scan := by
  have a := Address.digit_lt i.isLt (Nat.lt_succ_of_le R.slot)
  unfold Address.digit at a
  simp only [Nat.succ_eq_add_one] at a
  have := R.space
  omega

omit [Field F] in
theorem write_row (A : Args s u scan base r L k q) (R : Room b q r L u scan base k)
    (hL : 0<L) (hb : L≤b) (v : Fin r→F)
    (raw : ∀ i : Fin r, s.mem (word b (u+i.val*(r+1)+k))=Word.enc e b (v i)) :
    ∃ t, Exec (code q) s (ticks q r L) t ∧
      (∀ x : Word b, (x.val<scan ∨ scan+r≤x.val) →
        (x.val<base+k*Rows.stride r q L ∨ base+(k+1)*Rows.stride r q L≤x.val) →
        t.mem x=s.mem x) ∧
      ∀ i : Fin r,
        Enc (Packed.Image.codec e) t (word b (base+k*Rows.stride r q L+(i.val/L)*q))
          ⟨i.val%L,(Nat.mod_lt _ hL).trans_le hb⟩ (v i) := by
  let w := execute setCopy s
  have wK : w.reg 153=word b k := by
    change Bin.eval .sub (s.reg 85) (word b 1)=_
    rw [A.count,wSub R.count (by omega)]
    rfl
  have st := R.endFit
  rw [Nat.succ_mul] at st
  have tmpFit : scan+r≤2^b := R.order.trans (by omega)
  have wa : ReverseStride.Ready w (u+k) scan (r+1) r := by
    refine ⟨?_,A.temp,rfl,A.rank,?_⟩
    · change Bin.eval .add (s.reg 244) (w.reg 153)=_
      rw [A.raw,wK,wAdd]
    · change Bin.eval .add (s.reg 248) (word b 1)=_
      rw [A.rank,wAdd]
  obtain ⟨x,ex,fr,data⟩ := ReverseStride.exec wa tmpFit R.rank
    (fun i hi => slot_below R ⟨i,hi⟩)
  let y := execute (setPack q) x
  have kept (j : Reg) (hj : j.val<155 ∨ 159<j.val) : x.reg j=w.reg j :=
    Rows.saved ex j (ReverseStride.saves j hj)
  have pack : Rows.Ready y scan (base+k*Rows.stride r q L) r 1 q L := by
    refine ⟨?_,?_,?_,rfl,rfl,rfl,?_⟩
    · change x.reg 245=_
      exact (kept 245 (by decide)).trans A.temp
    · change Bin.eval .add (x.reg 246) (Bin.eval .mul (x.reg 153) (x.reg 247))=_
      rw [kept 246 (by decide),kept 153 (by decide),kept 247 (by decide)]
      change Bin.eval .add (s.reg 246) (Bin.eval .mul (w.reg 153) (s.reg 247))=_
      rw [A.dst,wK,A.stride,wMul,wAdd]
    · change x.reg 248=_
      exact (kept 248 (by decide)).trans A.rank
    · change x.reg 249=_
      exact (kept 249 (by decide)).trans A.lanes
  obtain ⟨t,run,out,field⟩ := Rows.table_exec pack R.hq hL hb
    (by have := R.order; omega) (by rw [Nat.one_mul]; omega) R.rank (by have := R.count;omega)
  refine ⟨t,.seq (block_exec _ _) (.seq ex (.seq (block_exec _ _) run)),?_,?_⟩
  · intro a h₁ h₂
    rw [out a (by dsimp [Outside] at *; rw [Nat.one_mul]; rw [Nat.succ_mul] at h₂; omega)]
    change x.mem a=_
    rw [fr a h₁]
    rfl
  · intro i a
    unfold hit slot
    change (t.mem (Bin.eval .add (word b (base+k*Rows.stride r q L+(i.val/L)*q))
      (word b (e a).val))).val.testBit (i.val%L)=true ↔ a=v i
    rw [wAdd]
    have f := field 0 (by decide) i.val i.isLt (e a).val (e a).isLt
    simp only [Nat.zero_mul,Nat.add_zero] at f
    rw [f]
    change x.mem (word b (scan+i.val))=_ ↔ _
    rw [data i.val i.isLt]
    change s.mem (word b (u+k+i.val*(r+1)))=_ ↔ _
    rw [show u+k+i.val*(r+1)=u+i.val*(r+1)+k by omega,raw]
    change word b (e (v i)).val=word b (e a).val ↔ a=v i
    constructor
    · intro hit
      have eq := congrArg Fin.val hit
      rw [word_exact ((e (v i)).isLt.trans R.hq),word_exact ((e a).isLt.trans R.hq)] at eq
      exact e.injective (Fin.ext eq.symm)
    · intro hit
      rw [hit]

theorem charge (q r L : ℕ) (hr : 0<r) (hL : 0<L) :
    ticks q r L+1 ≤ (44+20*q)*r := by
  have hn := Rows.ticks_le (rows:=1) (cols:=r) (q:=q) hL hr
  rw [Nat.one_mul] at hn
  unfold ticks
  rw [Nat.add_mul]
  have hr' := Nat.mul_le_mul_right 17 (show 1≤r by omega)
  rw [Nat.one_mul] at hr'
  nlinarith only [hn,hr']

omit [Field F] in
private theorem word_at {xs : List F} {p : ℕ} (H : Word.Cells e s p xs) (j : Fin xs.length) :
    s.mem (word b (p+j.val))=Word.enc e b xs[j.val] := by
  induction xs generalizing p with
  | nil => exact False.elim (Nat.not_lt_zero _ j.isLt)
  | cons f fs ih =>
    rcases j with ⟨h,hh⟩
    cases h with
    | zero => simpa using H.1
    | succ h =>
      have H' := ih H.2 ⟨h,by simpa using hh⟩
      simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using H'

theorem empty (s : State b) (base : ℕ) (hL : 0<L) (hb : L≤b) :
    Image e C.flush s base L hL hb := fun h => False.elim (Nat.not_lt_zero _ h.isLt)

omit [Field F] in
theorem append (A : Args s u scan base r L C.history.length q)
    (R : Room b q r L u scan base C.history.length) (hL : 0<L) (hb : L≤b)
    (old : Image e C s base L hL hb) (o : Outer F r n)
    (raw : ∀ i : Fin r,
      Word.Cells e s (u+i.val*(r+1)) ((C.push o).history.map fun f => f.u i)) :
    ∃ t, Exec (code q) s (ticks q r L) t ∧ Image e (C.push o) t base L hL hb ∧
      ∀ x : Word b, (x.val<scan ∨ scan+r≤x.val) →
        (x.val<base+C.history.length*Rows.stride r q L ∨
          base+(C.history.length+1)*Rows.stride r q L≤x.val) → t.mem x=s.mem x := by
  let k := C.history.length
  have getNew (l : Fin (C.push o).history.length) (hl : l.val=k) : (fun i => (C.push o).left i l) = o.u := by
    funext i
    have hlen : l.val < (C.history++[o]).length := l.isLt
    change ((C.history++[o])[l.val]'hlen).u i=o.u i
    have large : C.history.length≤l.val := by simp [hl,k]
    rw [List.getElem_append_right large]
    have zero : l.val-C.history.length=0 := by simp [hl,k]
    have singleton : ([o][l.val-C.history.length]'(by simp [zero]))=o := by
      have h : ∀ j (hj : j < [o].length), ([o][j]'hj)=o := by
        intro j hj
        have eq : j=0 := by simpa using hj
        subst j
        rfl
      exact h _ _
    rw [singleton]
  have getOld (l : Fin (C.push o).history.length) (hl : l.val<k) :
      (fun i => (C.push o).left i l) = (fun i => C.left i (⟨l.val,hl⟩ : Fin k)) := by
    funext i
    have hlen : l.val < (C.history++[o]).length := l.isLt
    change ((C.history++[o])[l.val]'hlen).u i=(C.history[l.val]'hl).u i
    rw [List.getElem_append_left hl]
  have rawNew (i : Fin r) : s.mem (word b (u+i.val*(r+1)+k))=Word.enc e b (o.u i) := by
    have h := word_at (raw i) ⟨k,by simp [Cache.push,k]⟩
    simpa only [List.getElem_map,Cache.push,List.getElem_append_right (Nat.le_refl k),
      Nat.sub_self,List.getElem_singleton] using h
  obtain ⟨t,run,fr,new⟩ := write_row A R hL hb o.u rawNew
  refine ⟨t,run,?_,fr⟩
  intro l i
  have lBound : l.val<k+1 := by simpa [Cache.push,k] using l.isLt
  by_cases hn : l.val=k
  · have eq := congrFun (getNew l hn) i
    simpa only [eq,hn] using new i
  · have hl : l.val<k := by omega
    have eq := congrFun (getOld l hl) i
    rw [eq]
    intro a
    unfold hit slot
    change (t.mem (Bin.eval .add (word b (base+l.val*Rows.stride r q L+(i.val/L)*q))
      (word b (e a).val))).val.testBit (i.val%L)=true ↔ _
    rw [wAdd]
    have adr := Rows.bit_address (q:=q) i.isLt (e a).isLt hL
    have hs := Nat.mul_le_mul_right (Rows.stride r q L) (Nat.succ_le_of_lt hl)
    rw [Nat.succ_mul] at hs
    dsimp only [k] at hs
    have hf := R.endFit
    rw [Nat.succ_mul] at hf
    have le := R.order
    have exactAddr := word_exact (b:=b)
      (show base+l.val*Rows.stride r q L+(i.val/L)*q+(e a).val<2^b by omega)
    rw [fr _ (Or.inr (by rw [exactAddr];omega)) (Or.inl (by rw [exactAddr];omega))]
    have H := old ⟨l.val,hl⟩ i a
    unfold hit slot at H
    rw [wAdd] at H
    exact H

end WMI.PivotCache.ReverseU
