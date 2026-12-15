import WMI.GXCompactStep

/-! # Preservation of every previously emitted bit across a crossing -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Compact
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {F : Type} {b q x d k L j a m n i H r w : ℕ}
  {s t v : State b} {e : F ≃ Fin q}

theorem offset (hb : 0<b) (a k : ℕ) :
    (a+k)/b = a/b + (a%b+k)/b ∧ (a+k)%b = (a%b+k)%b := by
  have e : a+k = a%b+k+b*(a/b) := by have := Nat.mod_add_div a b;omega
  conv => lhs; lhs; lhs; rw [e]
  conv => rhs; lhs; lhs; rw [e]
  rw [Nat.add_mul_div_left _ _ hb,Nat.add_mul_mod_self_left]
  exact ⟨Nat.add_comm _ _,rfl⟩

def read (s : State b) (d q i j : ℕ) :=
  (s.mem (word b (d+i/b*q+j))).val.testBit (i%b)

def Emitted (s t : State b) (x d q L i : ℕ) :=
  ∀ j< i, ∀ k<L, ∀ a<q, read t d q (j*L+k) a = (s.mem (word b (x+j*q+a))).val.testBit k

theorem output_pair (hb : 0<b) (hL : L≤b) (hk : k<L) (ha : a<q)
    (h : Pair s t (x+i*q) (d+i*L/b*q) (d+i*L/b*q+q) q (i*L%b)) :
    read t d q (i*L+k) a = (s.mem (word b (x+i*q+a))).val.testBit k := by
  have low := Nat.mod_lt (i*L) hb
  obtain ⟨fst,snd⟩ := h a ha
  obtain ⟨px,bit⟩ := offset hb (i*L) k
  rw [read,px,bit,Nat.add_mul,←Nat.add_assoc]
  by_cases sm : i*L%b+k < b
  · rw [Nat.div_eq_of_lt sm,Nat.mod_eq_of_lt sm,Nat.zero_mul,Nat.add_zero,fst,
      read_join _ _ low sm,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  · have hi : i*L%b+k-b < b := by omega
    rw [Nat.div_eq_sub_div hb (by omega : b ≤ i*L%b+k),Nat.div_eq_of_lt hi,
      Nat.zero_add,Nat.one_mul,snd,Nat.mod_eq_sub_mod (by omega : b ≤ i*L%b+k),
      Nat.mod_eq_of_lt hi,read_spill _ (by omega) hi]
    rw [show b-i*L%b+(i*L%b+k-b)=k by omega]

theorem keep_prefix (hb : 0<b) (hk : k< i*L) (ha : a<q)
    (h : Pair s t (x+i*q) (d+i*L/b*q) (d+i*L/b*q+q) q (i*L%b))
    (fr : Gather.Outside s t (d+i*L/b*q) (q+q))
    (fit : d+i*L/b*q+(q+q) ≤ 2^b) :
    read t d q k a=read s d q k a := by
  unfold read
  have hh : k/b ≤ i*L/b := Nat.div_le_div_right hk.le
  rcases hh.eq_or_lt with eq|lt
  · have lm : k%b < i*L%b := by
      have h₁ := Nat.mod_add_div k b
      rw [eq] at h₁
      have h₂ := Nat.mod_add_div (i*L) b
      omega
    rw [eq,(h a ha).1,read_join _ _ (Nat.mod_lt _ hb) (Nat.mod_lt _ hb),ite_eq_left lm]
  · have less : d+k/b*q+a < d+i*L/b*q := by
      have hh := Nat.mul_le_mul_right q (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at hh;omega
    rw [fr _ (.inl (by rw [word_exact (by omega)];exact less))]

theorem Emitted.next (hb : 0<b) (hL : L≤b) (old : Emitted s v x d q L i)
    (h : Pair v t (x+i*q) (d+i*L/b*q) (d+i*L/b*q+q) q (i*L%b))
    (fr : Gather.Outside v t (d+i*L/b*q) (q+q))
    (fit : d+i*L/b*q+(q+q) ≤ 2^b)
    (mem : ∀ a<q, v.mem (word b (x+i*q+a)) = s.mem (word b (x+i*q+a))) :
    Emitted s t x d q L (i+1) := by
  intro j hj k hk a ha
  by_cases eq : j=i
  · subst j
    rw [output_pair hb hL hk ha h,mem a ha]
  · have lt : j< i := by omega
    have hl : j*L+k < i*L := by
      have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at this;omega
    rw [keep_prefix hb hl ha h fr fit]
    exact old _ lt k hk a ha

end WMI.GX.Net.Physical.Book.Link.Build.Compact
