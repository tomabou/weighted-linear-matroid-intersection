import WMI.GXFrontOrder

/-!
# Dispatch all active vertices in order, in one flat execution

r1 is the initial power-of-two extraction stride, r2 the output
address. Registers 100,101,102 point at distances, threshold and
open pairs respectively. Registers 103,106,109 are b, w and k.
The program is fixed: the word width does not occur in its text.
-/
namespace WMI.GX.Bits.Front.Emit
open WMI.RAM WMI.Search.Lanes WMI.Packed.Rows WMI.GX.Net.Lane WMI.GX.Dist

variable {b k p q a w dst : ℕ} {s t : State b}
variable {V : Type} [DecidableEq V] {vs : List V} {m : Wave.Mark V}

def preamble : List Op := [.mov 104 109,.mov 105 102]
def restore : List Op :=
  [.mov 106 103,.mov 109 104,.lit 100 0,.lit 101 1,.alu .add 101 101 105]
def listCode := Cmd.seq (block preamble) (.seq scan (.seq (block restore) walk))

structure Ports (s : State b) (p q a w k dst : ℕ) : Prop extends Args s p q a w k where
  big : 1 < b
  stride : (s.reg 1).val = 2^((b-1).log2)
  cursor : (s.reg 2).val = dst
  widthB : (s.reg 103).val = b
  gap : a+1+2*k ≤ dst
  valid : k*b < 2^b

theorem Ports.start (h : Ports s p q a w k dst) :
    Args (execute preamble s) p q a w k :=
  ⟨h.data,h.time,h.alive,h.width,h.count,h.space,h.dist,h.tensor⟩

theorem Ports.switch (h : Ports s p q a w k dst)
    (run : Exec scan (execute preamble s) (cost w k) t) :
    Input (execute restore t) (a+1) 0 dst k := by
  have h1 : t.reg 1 = s.reg 1 := saved run 1 (by decide)
  have h2 : t.reg 2 = s.reg 2 := saved run 2 (by decide)
  have h3 : t.reg 103 = s.reg 103 := saved run 103 (by decide)
  have h4 : t.reg 104 = s.reg 109 := saved run 104 (by decide)
  have h5 : t.reg 105 = s.reg 102 := saved run 105 (by decide)
  refine ⟨h.big,(congrArg Fin.val h1).trans h.stride,(congrArg Fin.val h2).trans h.cursor,
    ?_,?_,(congrArg Fin.val h3).trans h.widthB,(congrArg Fin.val h4).trans h.count,
    h.gap,by simpa using h.valid⟩
  · change (word b 0).val = 0
    simp
  · change (Bin.eval .add (word b 1) (t.reg 105)).val = _
    have := h.gap
    have hd : dst < 2^b := h.cursor ▸ (s.reg 2).isLt
    rw [Bin.eval,h5,h.alive,word_exact (by omega : 1 < 2^b),word_exact (by omega),Nat.add_comm]

theorem Output.keep (h : Output s vs m a k)
    (lo : a+2*k ≤ dst) (hi : dst < 2^b)
    (fr : ∀ x : Word b, x.val < dst → t.mem x = s.mem x) : Output t vs m a k := by
  constructor
  · intro j hj i
    rw [fr _ (by rw [word_exact (by omega)];omega)]
    exact h.front _ hj _
  · intro j hj i
    rw [fr _ (by rw [word_exact (by omega)];omega)]
    exact h.pending _ hj _

def ticks (b w k n : ℕ) := (11*w+26)*k + 10 + unit b*n

structure Image (s t : State b) (vs : List V) (m : Wave.Mark V) (a k dst : ℕ) : Prop where
  front : Output t vs m a k
  flag : t.reg 107 ≠ word b 0 ↔ Wave.front vs m ≠ []
  cursor : (t.reg 2).val = dst + (Wave.front vs m).length
  emitted : Written t dst (keys vs m)
  regs : ∀ j : Reg, 17 < j.val → j.val < 100 ∨ 121 < j.val → t.reg j = s.reg j
  frame : ∀ x : Word b, x.val < a ∨ a+2*k ≤ x.val →
    x.val < dst ∨ dst + (Wave.front vs m).length ≤ x.val → t.mem x = s.mem x

theorem list_exact (h : Ports s p q a w (packets vs.length b) dst)
    (input : Front.Input s vs m p q a w (packets vs.length b))
    (room : dst+(Wave.front vs m).length < 2^b) :
    ∃ t, Exec listCode s (ticks b w (packets vs.length b) (Wave.front vs m).length) t ∧
      Image s t vs m a (packets vs.length b) dst := by
  have hb : 0 < b := Nat.lt_trans (by decide) h.big
  have raw : Front.Input (execute preamble s) vs m p q a w (packets vs.length b) :=
    ⟨input.alive,input.data,input.time⟩
  obtain ⟨u,e,fr,output,flag⟩ := dispatch h.start hb raw
  let v := execute restore u
  have hx : Output v vs m a (packets vs.length b) := ⟨output.front,output.pending⟩
  have ho := exact_order hx hb
  have hm := h.switch e
  obtain ⟨t,run,adv,write,mem⟩ := all hm (by rw [ho,length_keys];exact room)
  rw [ho,length_keys] at run adv mem
  rw [ho] at write
  refine ⟨t,?_,⟨?_,?_,adv,write,?_,?_⟩⟩
  · rw [show ticks b w (packets vs.length b) (Wave.front vs m).length =
      preamble.length + (cost w (packets vs.length b) +
        (restore.length + clocks b (packets vs.length b) (Wave.front vs m).length)) by
      rw [show preamble.length = 2 from rfl,show restore.length = 5 from rfl]
      unfold ticks cost clocks
      ring]
    exact .seq (block_exec _ _) (.seq e (.seq (block_exec _ _) run))
  · exact Output.keep hx (by have := h.gap;omega) (by omega : dst < 2^b)
      (fun x hz => mem _ (.inl hz))
  · rw [saved run 107 (saved_walk _ (by decide) (by decide) (by decide) (by decide) (by decide))]
    exact flag
  · intro j hj hq
    have ne (r : Reg) (hr : 100 ≤ r.val ∧ r.val ≤ 121) : j ≠ r := by rintro rfl;omega
    rw [saved run j (saved_walk _ hj (ne _ (by decide)) (ne _ (by decide))
      (ne _ (by decide)) (ne _ (by decide)))]
    have erase {v : Word b} {r : Reg} {st : State b} (hr : 100 ≤ r.val ∧ r.val ≤ 121) :
        (st.put r v).reg j = st.reg j := State.put_ne _ _ (ne r hr)
    simp only [restore,execute_cons,execute_nil,Op.exec]
    rw [erase (by decide),erase (by decide),erase (by decide),erase (by decide),erase (by decide),
      fr.1 _ hq]
    simp only [preamble,execute_cons,execute_nil,Op.exec]
    rw [erase (by decide),erase (by decide)]
  · intro x ha hd
    exact (mem _ hd).trans (fr.2 _ ha)

end WMI.GX.Bits.Front.Emit
