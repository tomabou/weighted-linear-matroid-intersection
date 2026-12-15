import WMI.GXMasked

/-!
# One-call static rows from actual one-hot field encodings

The support word itself is no longer an input. Zero-symbol bits
come from the same field packet representation used by the encoded
matrix operations. Eligibility is a separate bit set by the matching.
-/

namespace WMI.GX.Net.Lane.Stream
open WMI.GX.Bits WMI.GX.Dist WMI.RAM

variable {E K : Type} [Field K] {r b base k a c da dc Δ : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {scale : Scale D₀ D₁}
variable {s : scale.At} {x y : Labels E r} {labels : List E}
variable [DecidableEq E] [DecidableEq K]

structure Packet (L : Plan b (planes r)) (st : State b) (hb : 0 < b)
    (a c da dc j : ℕ) (codec : WMI.Packed.Codec K)
    (value : K) (eligible : Prop) (z : Fin r → ℤ) (i : Fin r) (f : ℤ) (time old : ℕ) : Prop where
  basic : At L st hb j 100 (serial z (z i))
  source : At L st hb j 101 time
  free : At L st hb j 102 (serial z f)
  target : At L st hb j 103 old
  zero : ∃ block, WMI.Packed.slot codec block 0 = word b (a+j/b*da) ∧
    WMI.Packed.Enc codec st block (lane hb j) value
  active : bit (st.mem (word b (c+j/b*dc))) (lane hb j) ↔ eligible

variable {st u t : State b} {side : Bool} {hb : 0 < b} {codec : WMI.Packed.Codec K}

theorem Packet.answer {j : ℕ} {value : K} {eligible : Prop} [Decidable eligible]
    {z : Fin r → ℤ} {i : Fin r} {f : ℤ} {time old : ℕ}
    (fit : endAddr base k (planes r) < 2^b)
    (h : Packet (layout side fit) st hb a c da dc j codec value eligible z i f time old)
    (hj : j/b < k) (ht : time ≤ 5*r+1) (ho : old ≤ 5*r+1)
    (price : eligible → value ≠ 0 → f ≤ z i)
    (fr : ∀ addr : Word b, addr.val < (layout side fit).mask ∨ (layout side fit).mask+k ≤ addr.val →
      u.mem addr = st.mem addr)
    (out : ∀ m < k, u.mem (word b ((layout side fit).mask+m)) = Operands st a c da dc m)
    (done : ∀ m < k, Worked (layout side fit) m u t) :
    At (layout side fit) t hb j 103
      (if eligible ∧ value ≠ 0 then min (time+(z i-f).toNat) old else old) := by
  obtain ⟨block,he,hf⟩ := h.zero
  have hm : bit (u.mem (word b ((layout side fit).mask+j/b))) (lane hb j) ↔
      eligible ∧ value ≠ 0 := by
    rw [out _ hj,Operands,←he,Support.from_field _ _ _ _ hf,h.active]
  have ans := done _ hj (lane hb j) z i f time old
    (operand_preserved fit fr hb hj (by decide) h.basic)
    (operand_preserved fit fr hb hj (by decide) h.source)
    (operand_preserved fit fr hb hj (by decide) h.free)
    (operand_preserved fit fr hb hj (by decide) h.target)
    (fun hbit => price (hm.mp hbit).1 (hm.mp hbit).2) ht ho
  simpa only [At,hm] using ans

theorem mask_frame (fit : endAddr base k (planes r) < 2^b)
    (fr : ∀ addr : Word b, addr.val < (layout side fit).mask ∨ (layout side fit).mask+k ≤ addr.val →
      u.mem addr = st.mem addr)
    (swept : Swept (layout side fit) 0 u t) (addr : Word b)
    (hout : addr.val < base ∨ endAddr base k (planes r) ≤ addr.val) :
    t.mem addr = st.mem addr := by
  have h₁ : base ≤ (layout side fit).mask := Nat.le_add_right _ _
  have h₂ : (layout side fit).mask+k = endAddr base k (planes r) := rfl
  rw [swept _ ?_,fr _ (by omega)]
  intro j _ hj v hv hv'
  have hlo : base ≤ (layout side fit).atP j v :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hhi : (layout side fit).atP j v + planes r ≤ (layout side fit).mask :=
    offset hj.le _ _ _ hv'
  omega

variable {d : V E r → ℕ} {i : Fin r} {e : E}

theorem left_masked (hp : Prices scale s x y Δ) (hl : ∀ e, e ∈ labels) (cap : ∀ v, d v ≤ 5*r+1)
    (fit : endAddr base (packets labels.length b) (planes r) < 2^b)
    (h : Inputs st base (packets labels.length b) (planes r) a c da dc)
    (image : ∀ j, ∀ hj : j < labels.length,
      let e := labels[j]
      Packet (layout false fit) st hb a c da dc j codec (s.A₀ i (.inl e)) (¬matched s e)
        (x ∘ s.b₀) i (x (.inl e)) (d (false,s.b₀ i)) (d (false,.inl e))) :
    let d' := sweep (rows s x y labels (false,s.b₀ i)) d
    ∃ t, Exec (maskedCode false) st (total r (packets labels.length b)) t ∧
      Preserved st t ∧
      (∀ addr : Word b, addr.val < base ∨ endAddr base (packets labels.length b) (planes r) ≤ addr.val →
        t.mem addr = st.mem addr) ∧
      ∀ j, ∀ hj : j < labels.length,
        At (layout false fit) t hb j 103 (d' (false,.inl labels[j])) := by
  obtain ⟨u,t,run,_,_,reg,fr,out,sw,done⟩ := maskedRow false fit h
  refine ⟨t,run,reg,mask_frame fit fr sw,?_⟩
  intro j hj
  rw [row_left hl]
  exact (image j hj).answer fit (packet hb hj) (cap _) (cap _)
    (fun _ hn => hp.left i _ hn) fr out done

theorem right_masked (hp : Prices scale s x y Δ) (hl : ∀ e, e ∈ labels) (cap : ∀ v, d v ≤ 5*r+1)
    (fit : endAddr base (packets r b) (planes r) < 2^b)
    (h : Inputs st base (packets r b) (planes r) a c da dc)
    (image : ∀ i : Fin r,
      Packet (layout true fit) st hb a c da dc i.val codec (s.A₁ i (.inl e)) (¬matched s e)
        (y ∘ s.b₁) i (y (.inl e)) (d (true,.inl e)) (d (true,s.b₁ i))) :
    let d' := sweep (rows s x y labels (true,.inl e)) d
    ∃ t, Exec (maskedCode true) st (total r (packets r b)) t ∧
      Preserved st t ∧
      (∀ addr : Word b, addr.val < base ∨ endAddr base (packets r b) (planes r) ≤ addr.val →
        t.mem addr = st.mem addr) ∧
      ∀ i : Fin r, At (layout true fit) t hb i.val 103 (d' (true,s.b₁ i)) := by
  obtain ⟨u,t,run,_,_,reg,fr,out,sw,done⟩ := maskedRow true fit h
  refine ⟨t,run,reg,mask_frame fit fr sw,?_⟩
  intro i
  rw [row_right hl]
  exact (image i).answer fit (packet hb i.isLt) (cap _) (cap _)
    (fun _ hn => hp.right i _ hn) fr out done

end WMI.GX.Net.Lane.Stream
