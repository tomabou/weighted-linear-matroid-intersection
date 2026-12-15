import WMI.CostLeafLocate
import WMI.PackedWalk

/-! Emit a counted tape with either zero positions or the first live
position in the packed row. The only remaining premise at this layer
is a resident contiguous support row, with inactive bits zero. -/
namespace WMI.Cost.Leaf

open WMI.RAM WMI.Packed.Walk WMI.Search.Lanes
open WMI.TensorPrune.Leaf (scan finish Located)
open WMI.TensorPrune.Order

variable {b base packets L n dst jbits : ℕ} {s : State b}

/-- A support bit means an active nonzero column; unused lanes cannot
create a false positive. Values are indexed in weight-sorted order. -/
def Support (s : State b) (base packets L n : ℕ) (live : Fin n → Prop) :=
  ∀ j < packets, ∀ i < b,
    (s.mem (word b (base+j))).val.testBit i = true ↔
      i<L ∧ ∃ h : j*L+i<n, live ⟨j*L+i,h⟩

theorem Support.classify {t : State b} {live : Fin n → Prop}
    (h : Support s base packets L n live) (loc : Located s t base packets)
    (hl : 0<L) (hL : L≤b) (hn : n≤packets*L) :
    (t.reg 0 = word b 0 ∧ ∀ e, ¬live e) ∨
    ∃ (p i : ℕ) (he : p*L+i<n), p<packets ∧ i<L ∧ t.reg 0 ≠ word b 0 ∧
      (t.reg 2).val = base+p ∧ (t.reg 14).val=i ∧
      live ⟨p*L+i,he⟩ ∧ ∀ e, live e → p*L+i≤e.val := by
  obtain ⟨p,hp,haddr,hpre,hout⟩ := loc.hit
  have input (e : Fin n) (he : live e) :
      let u := e.val/L
      let v := e.val%L
      u<packets ∧ v<L ∧ (s.mem (word b (base+u))).val.testBit v = true := by
    intro u v
    have hv : v<L := Nat.mod_lt _ hl
    have hh : u*L+v=e.val := by
      unfold u v
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have hu : u<packets := by
      by_contra! hp
      have hm := Nat.mul_le_mul_right L hp
      have he := e.isLt
      omega
    exact ⟨hu,hv,(h u hu v (by omega)).mpr ⟨hv,by rw [hh];exact ⟨e.isLt,he⟩⟩⟩
  by_cases hh : p<packets
  · rw [ite_eq_left hh] at hout
    let i := (t.reg 14).val
    have hbit := hout.2.2.1
    rw [hout.1] at hbit
    obtain ⟨hi,he,hval⟩ := (h p hh i hout.2.2.bound).mp hbit
    right
    refine ⟨p,i,he,hh,hi,hout.2.1,haddr,rfl,hval,?_⟩
    intro e he'
    obtain ⟨hq,hj,hz⟩ := input e he'
    let q := e.val/L
    let j := e.val%L
    change (s.mem (word b (base+q))).val.testBit j = true at hz
    have hx : q*L+j=e.val := by unfold q j; rw [Nat.mul_comm];exact Nat.div_add_mod _ _
    have ord : p≤q := by
      by_contra! heq
      rw [hpre q heq] at hz
      simp at hz
    by_cases hep : p=q
    · have hji : i≤j := by
        by_contra! hj'
        rw [←hep,←hout.1,hout.2.2.2 _ hj'] at hz
        simp at hz
      rw [hep,←hx]
      omega
    · have hm := Nat.mul_le_mul_right L (show p+1≤q by omega)
      rw [Nat.add_mul,Nat.one_mul] at hm
      omega
  · rw [ite_eq_right hh] at hout
    left
    refine ⟨hout,?_⟩
    intro e he
    obtain ⟨hq,hj,hz⟩ := input e he
    rw [hpre _ (by omega)] at hz
    simp at hz

def noHit : List Op := [.lit 213 0,.store 210 213]
def hit : List Op :=
  [.lit 213 1,.alu .sub 214 2 211,.alu .mul 214 214 212,.alu .add 214 214 14,
   .alu .add 215 210 213,.store 215 214,.store 210 213]
def emit : Cmd := .branch 0 (block hit) (block noHit)
def code : Cmd := .seq (finish scan) emit

structure Args (s : State b) (base packets L dst jbits : ℕ) : Prop where
  source : (s.reg 90).val = base
  packets : (s.reg 91).val = packets
  halving : (s.reg 1).val = 2^jbits
  out : s.reg 210 = word b dst
  start : s.reg 211 = word b base
  lanes : s.reg 212 = word b L

theorem emit_empty {u : State b} (hz : u.reg 0 = word b 0)
    (ho : u.reg 210 = word b dst) (hd : dst+2≤2^b) :
    ∃ t, Exec emit u 3 t ∧ WMI.Cost.Merge.Counted t dst [] ∧
      WMI.Cost.Merge.Frame u t dst 2 := by
  let t := execute noHit u
  refine ⟨t,.no hz (block_exec noHit u),⟨?_,trivial⟩,?_⟩
  · change (u.write (u.reg 210) (word b 0)).mem (word b dst) = _
    rw [ho,State.write_eq]; rfl
  · intro p hp
    change (u.write (u.reg 210) (word b 0)).mem p = _
    rw [ho, State.write_ne]
    intro hf
    rw [hf,word_exact (by omega)] at hp
    omega

theorem emit_hit {u : State b} {p i : ℕ} (hz : u.reg 0 ≠ word b 0)
    (ho : u.reg 210 = word b dst) (hd : dst+2≤2^b) (_hb : 1<2^b)
    (hbase : u.reg 211 = word b base) (hfit : base+p<2^b)
    (hptr : (u.reg 2).val = base+p) (hlanes : u.reg 212 = word b L)
    (hlf : L<2^b) (hi : (u.reg 14).val=i) (_hix : p*L+i<2^b) :
    ∃ t, Exec emit u 9 t ∧ WMI.Cost.Merge.Counted t dst [p*L+i] ∧
      WMI.Cost.Merge.Frame u t dst 2 := by
  let w := (u.write (word b (dst+1)) (word b (p*L+i))).write (word b dst) (word b 1)
  have haddr : u.reg 2 = word b (base+p) := Fin.ext (by rw [hptr,word_exact hfit])
  have hn : word b (dst+1) ≠ word b dst := by
    intro he
    have hv := congrArg Fin.val he
    rw [word_exact (by omega),word_exact (by omega)] at hv
    omega
  have dist : Bin.eval .sub (u.reg 2) (u.reg 211) = word b p := by
    rw [haddr,hbase,wSub hfit (by omega)]
    congr 1
    omega
  have key : Bin.eval .add (Bin.eval .mul (Bin.eval .sub (u.reg 2) (u.reg 211))
      (u.reg 212)) (u.reg 14) = word b (p*L+i) := by
    rw [dist,hlanes]
    have hprod : Bin.eval .mul (word b p) (word b L) = word b (p*L) := by
      rw [Bin.eval,word_exact (by omega),word_exact hlf]
    rw [hprod,←word_round (u.reg 14),hi,wAdd]
  have hw : (execute hit u).mem = w.mem := by
    change ((u.write (Bin.eval .add (u.reg 210) (word b 1))
      (Bin.eval .add (Bin.eval .mul (Bin.eval .sub (u.reg 2) (u.reg 211))
      (u.reg 212)) (u.reg 14))).write (u.reg 210) (word b 1)).mem = w.mem
    rw [ho,key,wAdd]
  refine ⟨_,.yes hz (block_exec hit u),⟨?_,⟨?_,trivial⟩⟩,?_⟩
  · rw [hw];exact State.write_eq _ _ _
  · rw [hw]; change ((u.write _ _).write _ _).mem _ = _
    rw [State.write_ne _ _ hn,State.write_eq]
  · intro p hp
    rw [hw]
    change ((u.write _ _).write _ _).mem _ = _
    rw [State.write_ne,State.write_ne]
    · intro h;rw [h,word_exact (by omega)] at hp;omega
    · intro h;rw [h,word_exact (by omega)] at hp;omega

theorem counted_leaf {live : Fin n → Prop} (A : Args s base packets L dst jbits)
    (h : Support s base packets L n live) (hl : 0<L) (hL : L≤b) (hn : n≤packets*L)
    (hw : 1<b) (hb₁ : 2^jbits<b) (hb₂ : b≤2^jbits*2) (hd : dst+2≤2^b)
    (hs : base+packets<2^b) (hN : n≤2^b) :
    ∃ t k, Exec code s k t ∧ k≤6*packets+9*(jbits+1)+21 ∧
      WMI.Cost.Merge.Frame s t dst 2 ∧
      ((WMI.Cost.Merge.Counted t dst [] ∧ ∀ e, ¬live e) ∨
       ∃ e : Fin n, WMI.Cost.Merge.Counted t dst [e.val] ∧ live e ∧ ∀ f, live f → e≤f) := by
  obtain ⟨k,u,hu,hk,loc⟩ :=
    locate_exec s hw hs A.source A.packets A.halving hb₁ hb₂
  have saved (z : Reg) (hz : 93<z.val) : u.reg z = s.reg z :=
    WMI.Packed.Rows.saved hu z (locate_saved z hz)
  have out : u.reg 210 = word b dst := (saved 210 (by decide)).trans A.out
  by_cases hh : u.reg 0 = word b 0
  · obtain ⟨t,ht,hc,hf⟩ := emit_empty hh out hd
    refine ⟨t,_,.seq hu ht,by omega,fun a ha => (hf a ha).trans (congrFun loc.mem a),?_⟩
    rcases h.classify loc hl hL hn with ⟨_,empty⟩ | ⟨_,_,_,_,_,hn,_,_,_,_⟩
    · exact .inl ⟨hc,empty⟩
    · exact False.elim (hn hh)
  · rcases h.classify loc hl hL hn with ⟨hno,_⟩ | ⟨p,i,hpi,hp,hi,hyes,ha,hi',hv,hmin⟩
    · exact False.elim (hh hno)
    obtain ⟨t,ht,hc,hf⟩ := emit_hit hyes out hd (Nat.one_lt_two_pow (by omega))
      ((saved 211 (by decide)).trans A.start) (by omega) ha
      ((saved 212 (by decide)).trans A.lanes) (hL.trans_lt (Nat.lt_two_pow_self)) hi' (hpi.trans_le hN)
    exact ⟨t,_,.seq hu ht,by omega,fun a ha => (hf a ha).trans (congrFun loc.mem a),
      .inr ⟨⟨_,hpi⟩,hc,hv,hmin⟩⟩

end WMI.Cost.Leaf

