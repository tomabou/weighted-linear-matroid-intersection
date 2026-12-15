import WMI.GXCompactData

/-! # A row loop charging each short packet once -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Compact
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {F : Type} {b q x d k L j a m n i H r w : ℕ}
  {s t v : State b} {e : F ≃ Fin q}

def line := Cmd.loop 16 step
def lineTicks (q m : ℕ) := 1+(17+14*q)*m

structure Room (b x d q L n : ℕ) : Prop where
  hb : 2*b ≤ 2^b
  pos : 0<L
  lanes : L≤b
  length : Rows.parts n L<2^b
  endSrc : x+Rows.stride n q L ≤ 2^b
  apart : d+Rows.stride n q b+q ≤ x

theorem Room.split (R : Room b x d q L n) (hi : i < Rows.parts n L) :
    x+i*q+q ≤ x+Rows.stride n q L ∧
    d+i*L/b*q+q+q ≤ d+Rows.stride n q b+q := by
  have hb := R.pos.trans_le R.lanes
  have hs : i*L < n := by
    have le := (Nat.le_div_iff_mul_le R.pos).mp (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at le
    have := R.pos;omega
  have ht : i*L/b < Rows.parts n b :=
    (Nat.div_lt_iff_lt_mul hb).mpr (hs.trans_le (Rect.cover n b hb))
  have ll := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hi)
  have uu := Nat.mul_le_mul_right q (Nat.succ_le_of_lt ht)
  rw [Nat.succ_mul] at ll uu
  unfold Rows.stride
  omega

def Scan (s t : State b) (x d q L i m : ℕ) :=
  Ready t (x+i*q) (d+i*L/b*q) q L (i*L%b) m ∧
  Emitted s t x d q L i

theorem run (R : Room b x d q L n)
    (sum : i+m=Rows.parts n L) (init : Scan s v x d q L i m)
    (outside : Gather.Outside s v d (Rows.stride n q b+q)) :
    ∃ t, Exec line v (lineTicks q m) t ∧ Gather.Outside s t d (Rows.stride n q b+q) ∧
      Emitted s t x d q L (Rows.parts n L) := by
  induction m generalizing v i with
  | zero =>
    rw [Nat.add_zero] at sum
    exact ⟨_,.stop init.1.left,outside,sum ▸ init.2⟩
  | succ m ih =>
    have hb := R.pos.trans_le R.lanes
    have hi : i < Rows.parts n L := by omega
    obtain ⟨h₁,h₂⟩ := R.split hi
    have hf := h₁.trans R.endSrc
    have hr := h₂.trans R.apart
    have len := R.length
    obtain ⟨w,go,ready,fr,data⟩ := step_exec init.1 hf (by omega) R.hb (Nat.mod_lt _ hb)
      R.lanes (by omega)
    have old (a) (ha : a<q) : v.mem (word b (x+i*q+a))=s.mem (word b (x+i*q+a)) :=
      outside _ (.inr (by rw [word_exact (by omega)];have := R.apart;omega))
    have new : Scan s w x d q L (i+1) m := by
      refine ⟨?_,init.2.next hb R.lanes data fr (by omega) old⟩
      rw [Nat.succ_mul,Nat.succ_mul, (offset hb (i*L) L).1,(offset hb (i*L) L).2,
        Nat.add_mul,←Nat.add_assoc,←Nat.add_assoc]
      exact ready
    have out : Gather.Outside s w d (Rows.stride n q b+q) := fun p hp =>
      (fr _ (by omega)).trans (outside p hp)
    obtain ⟨t,rest,final,emitted⟩ := ih (by omega) new out
    refine ⟨_,?_,final,emitted⟩
    rw [show lineTicks q (m+1)=1+(7+((1+14*q)+7))+1+lineTicks q m by
      unfold lineTicks;rw [Nat.mul_succ];omega]
    exact .more (init.1.left ▸ wNonzero (by omega) (by omega)) go rest

theorem line_exec (R : Room b x d q L n) (A : Ready s x d q L 0 (Rows.parts n L)) :
    ∃ t, Exec line s (lineTicks q (Rows.parts n L)) t ∧
      Gather.Outside s t d (Rows.stride n q b+q) ∧
      ∀ j<n, ∀ a<q, read t d q j a =
        (s.mem (word b (x+j/L*q+a))).val.testBit (j%L) := by
  have init : Scan s s x d q L 0 (Rows.parts n L) := by
    refine ⟨?_,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
    simpa using A
  obtain ⟨t,ex,fr,em⟩ := run R (Nat.zero_add _) init (fun _ _ => rfl)
  refine ⟨_,ex,fr,?_⟩
  intro j hj a ha
  have h : j/L < Rows.parts n L :=
    (Nat.div_lt_iff_lt_mul R.pos).mpr (hj.trans_le (Rect.cover n L R.pos))
  have hv := em _ h (j%L) (Nat.mod_lt j R.pos) _ ha
  rw [Nat.mul_comm (j/L) L,Nat.div_add_mod] at hv
  exact hv

end WMI.GX.Net.Physical.Book.Link.Build.Compact
