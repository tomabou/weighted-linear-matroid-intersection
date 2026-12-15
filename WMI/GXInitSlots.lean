import WMI.GXCoordinates

/-!
# Clearing a stale packed directory

One fixed loop visits the logical endpoint records. It obtains the
start bit and packed coordinates from the static index and computes
either zero or the sentinel. It needs no assumption on the previous
distances, including other lanes of the packet being initialized.
-/
namespace WMI.GX.Net.Physical.Book.Link.Init
open WMI.RAM WMI.GX.Bits WMI.GX.Dist Lane Lane.Stream

variable {E K : Type} {r b p n : ℕ} {g : Book E K r b} {s t : State b}

def setup : List Op := [.mov 63 227,.mov 64 231,.lit 66 1,.lit 67 2,.lit 69 4,
  .lit 68 5,.alu .mul 65 102 68,.alu .add 65 65 66]
def row : List Op := [.load 110 63,.alu .add 68 63 66,.load 111 68,.mov 113 135,
  .alu .add 68 63 67,.load 114 68,.alu .sub 114 66 114,.alu .mul 114 65 114,
  .alu .add 63 63 69,.alu .sub 64 64 66]
def loop := Cmd.loop 64 (.seq (block row) Index.scatter)
def code := Cmd.seq (block setup) loop

theorem setup_frame (s : State b) : Dispatch.Stable s (execute setup s) := by
  intro j hj
  have ne (i : Reg) (hi : ¬ Dispatch.Safe i) : j ≠ i := by rintro rfl;exact hi hj
  apply WMI.Packed.Rows.saved (block_exec _ _)
  simp [WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,block,setup,ne 63 (by unfold Dispatch.Safe;decide),
    ne 64 (by unfold Dispatch.Safe;decide),ne 65 (by unfold Dispatch.Safe;decide),
    ne 66 (by unfold Dispatch.Safe;decide),ne 67 (by unfold Dispatch.Safe;decide),
    ne 68 (by unfold Dispatch.Safe;decide),ne 69 (by unfold Dispatch.Safe;decide)]

theorem row_frame (s : State b) : Dispatch.Stable s (execute row s) := by
  intro j hj
  have ne (i : Reg) (hi : ¬ Dispatch.Safe i) : j ≠ i := by rintro rfl;exact hi hj
  apply WMI.Packed.Rows.saved (block_exec _ _)
  simp [WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,block,row,ne 63 (by unfold Dispatch.Safe;decide),
    ne 64 (by unfold Dispatch.Safe;decide),ne 68 (by unfold Dispatch.Safe;decide),
    ne 110 (by unfold Dispatch.Safe;decide),ne 111 (by unfold Dispatch.Safe;decide),
    ne 113 (by unfold Dispatch.Safe;decide),ne 114 (by unfold Dispatch.Safe;decide)]

structure Ready (s : State b) (p n r : ℕ) : Prop where
  ptr : (s.reg 63).val = p
  todo : (s.reg 64).val = n
  cap : (s.reg 65).val = 5*r+1
  one : (s.reg 66).val = 1
  two : (s.reg 67).val = 2
  four : (s.reg 69).val = 4
  width : (s.reg 135).val = planes r
  big : 1 < b
  fit : p+4*n < 2^b

theorem begin_loop (rank : s.reg 102 = word b r) (cap : 29*r+5 < 2^b) (big : 1 < b)
    (width : (s.reg 135).val = planes r) (a : s.reg 227 = word b p)
    (l : s.reg 231 = word b n) (fit : p+4*n < 2^b) :
    Ready (execute setup s) p n r := by
  refine ⟨?_,?_,?_,word_exact (by omega),word_exact (by omega),word_exact (by omega),width,big,fit⟩
  · change (s.reg 227).val = p
    rw [a,word_exact (by omega)]
  · change (s.reg 231).val = n
    rw [l,word_exact (by omega)]
  · change (Bin.eval .add (Bin.eval .mul (s.reg 102) (word b 5)) (word b 1)).val = _
    rw [Bin.eval,Bin.eval,rank,word_exact (by omega : r < 2^b),word_exact (by omega : 5 < 2^b),
      Nat.mul_comm r 5,word_exact (by omega : 5*r < 2^b),word_exact (by omega : 1 < 2^b),
      word_exact (by omega)]

theorem Ready.next (h : Ready s p (n+1) r) :
    Ready (execute row s) (p+4) n r := by
  have hs := h.fit
  refine ⟨?_,?_,h.cap,h.one,h.two,h.four,h.width,h.big,by omega⟩
  · change (Bin.eval .add (s.reg 63) (s.reg 69)).val = _
    rw [Bin.eval,h.ptr,h.four,word_exact (by omega)]
  · change (Bin.eval .sub (s.reg 64) (s.reg 66)).val = _
    rw [Bin.eval,h.todo,h.one,word_val,show n+1+2^b-1=n+2^b by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem Ready.keep (h : Ready s p n r) {a w : ℕ} (fr : Frame s t a w) :
    Ready t p n r := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,h.big,h.fit⟩ <;> rw [fr.reg _ (by decide)]
  · exact h.ptr
  · exact h.todo
  · exact h.cap
  · exact h.one
  · exact h.two
  · exact h.four
  · exact h.width

variable [Field K] [DecidableEq E] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {q : c.At} {v : V E r} {vs : List (V E r)}

theorem Ready.place (h : Ready s p (n+1) r) (l : Slot g q s p v) :
    Index.At (execute row s) (g.directory.addr v) (planes r) (g.directory.lane v) ∧
    ((execute row s).reg 114).val = Net.initial q v := by
  have hb : 5*r+1 < 2^b := h.cap ▸ (s.reg 65).isLt
  have one : 1 < 2^b := by omega
  refine ⟨⟨?_,?_,h.width,g.directory.fits _,h.big⟩,?_⟩
  · change (s.mem (s.reg 63)).val = _
    rw [show s.reg 63 = word b p by rw [←h.ptr,word_round]]
    exact l.address
  · change (s.mem (Bin.eval .add (s.reg 63) (s.reg 66))).val = _
    rw [Bin.eval,h.ptr,h.one,l.index]
  · change (Bin.eval .mul (s.reg 65) (Bin.eval .sub (s.reg 66)
      (s.mem (Bin.eval .add (s.reg 63) (s.reg 67))))).val = _
    simp only [Bin.eval,h.cap,h.one,h.ptr,h.two,l.beginBit,seed]
    split
    · rw [word_exact one,show 1+2^b-1=2^b by omega,word_val (n:=2^b),Nat.mod_self,Nat.mul_zero,word_val,Nat.zero_mod]
    · rw [word_val (n:=0),Nat.zero_mod,Nat.sub_zero,word_val (n:=1+2^b),
        Nat.add_mod_right,Nat.mod_eq_of_lt one,Nat.mul_one,word_exact hb]

def Correct (g : Book E K r b) (q : c.At) (s t : State b) (vs : List (V E r)) : Prop :=
  (∀ v ∈ vs, Bits.Lane t (g.directory.addr v) (planes r) (g.directory.lane v) (Net.initial q v)) ∧
  ∀ v ∉ vs, ∀ x, Bits.Lane s (g.directory.addr v) (planes r) (g.directory.lane v) x →
    Bits.Lane t (g.directory.addr v) (planes r) (g.directory.lane v) x

def ticks (n r : ℕ) := (14*planes r+13)*n+1

theorem sweep (h : Ready s p vs.length r) (l : Slots g q s p vs)
    (low : p+4*vs.length ≤ g.space.base) :
    ∃ t, Exec loop s (ticks vs.length r) t ∧ Dispatch.Stable s t ∧ g.Still s t ∧
      Correct g q s t vs := by
  induction vs generalizing s p with
  | nil =>
    have he : s.reg 64 = word b 0 := by
      have eq : (s.reg 64).val = 0 := h.todo
      rw [←eq,word_round]
    exact ⟨s,.stop he,fun _ _ => rfl,fun _ _ => rfl,by simp [Correct]⟩
  | cons v vs ih =>
    rw [List.length_cons] at h low
    have ne : s.reg 64 ≠ word b 0 := by
      intro he
      have hf := h.todo
      rw [he,word_val,Nat.zero_mod] at hf
      omega
    obtain ⟨loc,val⟩ := h.place l.head
    obtain ⟨u,e,fr,pts⟩ := Index.write loc val
    have mid : g.Still s u :=
      (Still.of_mem (s:=s) (t:=execute row s) rfl).trans (Still.mate (v:=v) fr)
    have st : Dispatch.Stable s u := (row_frame _).trans
      (fun j hj => fr.reg _ (by unfold Dispatch.Safe at hj;omega))
    have next := h.next.keep fr
    obtain ⟨t,et,ft,mt,out⟩ := ih next
      (l.tail.keep next.fit (fun x _ hx => mid _ (.inl (by omega)))) (by omega)
    refine ⟨t,?_,st.trans ft,mid.trans mt,?_,?_⟩
    · rw [List.length_cons,show ticks (vs.length+1) r =
        1 + (row.length + (14*planes r+1)) + 1 + ticks vs.length r by
          have he : row.length = 10 := rfl
          rw [ticks,ticks,Nat.mul_succ];omega]
      exact .more ne (.seq (block_exec _ _) e) et
    · intro x hx
      by_cases hm : x ∈ vs
      · exact out.1 _ hm
      have eq := (List.mem_cons.mp hx).resolve_right hm
      subst x
      apply out.2 _ hm
      apply pts.hit
      apply Place.time_fits
      rcases initial_cases q v with h|h <;> omega
    · intro x hx d hd
      rw [List.mem_cons,not_or] at hx
      exact out.2 x hx.2 d (protect (g:=g) pts fr hx.1 hd)

end WMI.GX.Net.Physical.Book.Link.Init
