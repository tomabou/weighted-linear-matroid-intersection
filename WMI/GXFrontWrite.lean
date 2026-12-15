import WMI.GXFrontEmit

/-!
# One flat loop for the complete compact frontier

Register 101 points at the first frontier word (stride two);
100 is the first global index of the packet and 106 is the word
width. The destination pointer in 2 advances only on actual hits.
The loop preserves the branchable word 107 as well as all of the
open and active masks.
-/
namespace WMI.GX.Bits.Front.Emit
open WMI.RAM WMI.Search.Lanes WMI.Packed.Rows
variable {b k off a dst : ℕ} {s t u : State b}

def positions (s : State b) (a off : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => (indices (s.mem (word b a))).map (off+·) ++ positions s (a+2) (off+b) k

theorem positions_keep (h : ∀ m : Word b, m.val < dst → t.mem m = s.mem m)
    (sep : a+2*k ≤ dst) (space : dst < 2^b) : positions t a off k = positions s a off k := by
  induction k generalizing a off with
  | zero => rfl
  | succ k ih =>
    rw [positions,positions,h _ (by rw [word_exact (by omega)];omega),
      ih (a:=a+2) (off:=off+b) (by omega)]

theorem append_written {xs ys : List ℕ} (h : Written s dst xs)
    (tail : Written t (dst+xs.length) ys) (space : dst+xs.length < 2^b)
    (fr : ∀ p : Word b, p.val < dst+xs.length → t.mem p = s.mem p) :
    Written t dst (xs ++ ys) := by
  induction xs generalizing dst with
  | nil => exact tail
  | cons j xs ih =>
    rw [List.length_cons] at tail space fr
    rw [Written] at h
    rw [List.cons_append,Written,fr _ (by rw [word_exact (by omega)];omega),h.1]
    have he : dst+(xs.length+1) = dst+1+xs.length := by omega
    rw [he] at tail space fr
    exact ⟨rfl,ih h.2 tail space fr⟩

def inc : List Op := [.lit 108 2,.alu .add 101 101 108,.alu .add 100 100 106,
  .lit 108 1,.alu .sub 109 109 108]
def visit := Cmd.seq (.op (.load 0 101)) (.seq packet (block inc))
def walk := Cmd.loop 109 visit
def unit (b : ℕ) := 9*((b-1).log2+1)+12
def clocks (b k n : ℕ) := 9*k+n*unit b+1

structure Input (s : State b) (a off dst k : ℕ) : Prop where
  big : 1 < b
  stride : (s.reg 1).val = 2^((b-1).log2)
  cursor : (s.reg 2).val = dst
  offset : (s.reg 100).val = off
  bitmap : (s.reg 101).val = a
  width : (s.reg 106).val = b
  count : (s.reg 109).val = k
  gap : a+2*k ≤ dst
  valid : off + k*b < 2^b

theorem saved_walk (z : Reg) (hz : 17 < z.val) (ha : z ≠ 100) (hc : z ≠ 101)
    (hd : z ≠ 108) (he : z ≠ 109) : saves z walk = true := by
  have hn : z ≠ 0 := by rintro rfl;revert hz;decide
  simp [walk,visit,packet,saves,block,silent,inc,stable z hz,hn,ha,hc,hd,he]

theorem Input.step (h : Input s a off dst (k+1)) (len : ℕ)
    (e : Exec packet ((Op.load 0 101).exec s) (len*unit b+1) u)
    (stride : u.reg 1 = s.reg 1) (output : (u.reg 2).val = dst+len) :
    Input (execute inc u) (a+2) (off+b) (dst+len) k := by
  have keep (z : Reg) (hz : 17 < z.val) : u.reg z = s.reg z := by
    rw [saved e z (stable _ hz),Op.exec,State.put_ne _ _ (by rintro rfl;revert hz;decide)]
  have hb := h.big
  have hg := h.gap
  have hv := h.valid
  have hd : dst < 2^b := h.cursor ▸ (s.reg 2).isLt
  have hw : 2 < 2^b := by have := Nat.lt_two_pow_self (n:=b);omega
  rw [Nat.succ_mul] at hv
  refine ⟨hb,(congrArg Fin.val stride).trans h.stride,output,?_,?_,?_,?_,by omega,by omega⟩
  · change (Bin.eval .add (u.reg 100) (u.reg 106)).val = _
    rw [keep _ (by decide),keep _ (by decide),Bin.eval,h.offset,h.width,word_exact (by omega)]
  · change (Bin.eval .add (u.reg 101) (word b 2)).val = _
    rw [keep _ (by decide),Bin.eval,h.bitmap,word_exact hw,word_exact (by omega)]
  · exact (congrArg Fin.val (keep 106 (by decide))).trans h.width
  · change (Bin.eval .sub (u.reg 109) (word b 1)).val = _
    rw [keep _ (by decide),Bin.eval,h.count,word_exact (by omega : 1 < 2^b),
      show k+1+2^b-1=k+2^b by omega,word_val,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem all (h : Input s a off dst k) (room : dst + (positions s a off k).length < 2^b) :
    let js := positions s a off k
    ∃ t, Exec walk s (clocks b k js.length) t ∧ (t.reg 2).val = dst + js.length ∧
      Written t dst js ∧
      ∀ p : Word b, p.val < dst ∨ dst + js.length ≤ p.val → t.mem p = s.mem p := by
  induction k generalizing s a off dst with
  | zero =>
    have stop : s.reg 109 = word b 0 := by rw [←h.count,word_round]
    simp only [positions,List.length_nil,clocks,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
    exact ⟨s,.stop stop,h.cursor,trivial,fun _ _ => rfl⟩
  | succ k ih =>
    have nz : s.reg 109 ≠ word b 0 := by
      intro he
      have hn := h.count
      rw [he,word_val,Nat.zero_mod] at hn
      omega
    let x := (Op.load 0 101).exec s
    let lanes := indices (s.mem (word b a))
    have h0 : x.reg 0 = s.mem (word b a) := by rw [←h.bitmap,word_round];rfl
    have fit : 2^((b-1).log2) < b := by
      have := h.big
      have := Nat.log2_self_le (n:=b-1) (by omega)
      omega
    have window : b ≤ 2^((b-1).log2)*2 := by
      have := Nat.lt_log2_self (n:=b-1)
      rw [Nat.pow_succ] at this
      omega
    have cursor : (x.reg 2).val = dst := h.cursor
    rw [positions,List.length_append,List.length_map] at room
    have hroom : (x.reg 2).val + lanes.length < 2^b := by unfold lanes;omega
    obtain ⟨u,e,st,adv,wr,fr⟩ := report x lanes _ h.big (by rw [h0];exact full _)
      h.stride fit window h.offset hroom
    rw [cursor] at adv wr fr hroom
    let y := execute inc u
    have hpre (p : Word b) (hp : p.val < dst) : y.mem p = s.mem p := fr p (.inl hp)
    have same : positions y (a+2) (off+b) k = positions s (a+2) (off+b) k :=
      positions_keep hpre (by have := h.gap;omega) (by omega)
    have hn : Input y (a+2) (off+b) (dst+lanes.length) k := h.step _ e st adv
    obtain ⟨t,et,out,wrote,stable⟩ := ih hn (by rw [same];unfold lanes;omega)
    dsimp only at et out wrote stable ⊢
    rw [same] at et out wrote stable
    rw [positions,List.length_append,List.length_map,←Nat.add_assoc]
    refine ⟨t,?_,out,?_,?_⟩
    · have ee : Exec visit s (1+(lanes.length*unit b+1+5)) y :=
        .seq .op (.seq e (block_exec _ _))
      change Exec walk s (clocks b (k+1) (lanes.length+_)) _
      rw [clocks,Nat.add_mul,show 9*(k+1)+(lanes.length*unit b+
        (positions s (a+2) (off+b) k).length*unit b)+1 =
        1+(1+(lanes.length*unit b+1+5))+1+
          clocks b k (positions s (a+2) (off+b) k).length by unfold clocks;omega]
      exact .more nz ee et
    · have hw : Written y dst (lanes.map (off+·)) := by
        have sameMem : y.mem = u.mem := rfl
        have eq {p} {js : List ℕ} (h : Written u p js) : Written y p js := by
          induction js generalizing p with
          | nil => trivial
          | cons j js rec => exact ⟨h.1,rec h.2⟩
        exact eq wr
      apply append_written hw
      · rwa [List.length_map]
      · rwa [List.length_map]
      · intro p hp
        rw [List.length_map] at hp
        exact stable _ (.inl hp)
    · intro p hp
      change p.val < dst ∨ dst+lanes.length+_ ≤ p.val at hp
      exact (stable _ (by omega)).trans (fr _ (by omega))

end WMI.GX.Bits.Front.Emit
