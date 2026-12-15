import WMI.GXFormMacro

/-! # Identifying the generated addresses with both physical source banks -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Form
open WMI.RAM Lane Lane.Stream
open WMI.GX.Net.Physical.Book.Link.Build.Ink (target)
open WMI.GX.Net.Physical.Book.Link.Build.Plate (roles)

variable {E K : Type} {r n b q x a y z : ℕ} {s t : State b} {F : Bool → ℕ}
variable {T : Rack.Layout} {G : Book E K r b} {S : Space n r b}

theorem serial_eq (h : T = ⟨n,r,b,q,x⟩) (hn : r ≤ n) (hs : S.base=T.base)
    (u : Bank) (j : Reg) :
    (serial q u j).eval (env r n b x a y F) = (S.plan u).atP 0 j := by
  have loe : (lo q u).eval (env r n b x a y F) = S.lo u := by
    rw [Space.lo,hs,lo_eq T h hn]
  change (lo q u).eval (env r n b x a y F)+_ = ptr _ _ _ _ _ _
  rw [loe,ptr,Nat.zero_mul,Nat.add_zero]
  rcases u with ⟨i,l⟩;cases l <;> rfl

theorem source_ready (h : T = ⟨G.labels.length,r,b,q,x⟩)
    (hn : r ≤ G.labels.length) (hs : G.space.base=T.base) (i : Bool)
    (res : Written s t (source q z i) (env r G.labels.length b x a y F)) :
    Ink.Feed t T.dictionary r (F i) a (T.mask i) (Ink.priceBase G (target i)) G.labels.length ∧
      Plate.Extra F G i t (T.deck (roles i)) (T.mask i)
        (T.support i+z) (T.stride i) q := by
  let ρ := env r G.labels.length b x a y F
  have port (u : Reg) (hu : 100 ≤ u.val ∧ u.val ≤ 105) :
      (G.space.plan (target i)).atP 0 u < 2^b :=
    (Nat.le_add_right _ _).trans_lt ((G.space.plan _).space _ (Nat.zero_le _) _ hu)
  have loe : (lo q (target i)).eval ρ = G.space.lo (target i) := by
    unfold ρ
    rw [Space.lo,hs,lo_eq T h hn]
  have low : G.space.lo (target i) < 2^b := by
    have bound := G.space.fit (target i)
    unfold endAddr at bound
    omega
  have num : packets (extent G.labels.length r (target i)) b < 2^b := by
    have bound := G.space.fit (target i)
    unfold endAddr at bound
    omega
  have range : T.base < 2^b := by rw [←hs];exact (Nat.le_add_right _ _).trans_lt G.space.capacity
  have msk : T.mask i < 2^b := ((Nat.le_add_right _ _).trans_lt (T.mask_strict i)).trans range
  have small : q<2^b := by
    have bound := T.support_high i
    unfold Rack.Layout.supportEnd Rack.Layout.supportWords at bound
    rw [h] at bound range
    change _+(_+q+1)<_ at bound
    omega
  have depth : planes r < 2^b := by
    have cap := (G.space.plan (target i)).space 0 (Nat.zero_le _) 100 (by decide);omega
  have maskEq : (mask i).eval ρ = T.mask i := by subst T;cases i <;> rfl
  have countEq : (count (!i)).eval ρ = packets (extent G.labels.length r (target i)) b :=
    by cases i <;> rfl
  refine ⟨⟨⟨?_,?_,res.get 2 _ _ rfl,res.get 3 _ _ rfl⟩,?_,res.get 5 _ _ rfl,
    res.get 6 _ _ rfl,res.get 7 _ _ rfl,res.get 8 _ _ rfl,?_⟩,
    ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩⟩
  · subst T;exact res.get 0 _ _ rfl
  · cases i <;> exact res.get 1 _ _ rfl
  · rw [res.get 4 _ _ rfl,serial_eq h hn hs];rfl
  · rw [res.get 9 _ _ rfl];exact congrArg (word b) maskEq
  · rw [res.get 14 _ _ rfl,serial_eq h hn hs,word_exact (port _ (by unfold fixed;split <;> decide))]
  · rw [res.get 15 _ _ rfl,serial_eq h hn hs,word_exact (port _ (by decide))]
  · rw [res.get 16 _ _ rfl,loe,word_exact low]
  · rw [res.get 17 _ _ rfl,countEq,word_exact num]
  · rw [res.get 18 _ _ rfl,maskEq,word_exact msk]
  · rw [res.get 19 _ _ rfl];exact word_exact small
  · rw [res.get 6 _ _ rfl];exact word_exact depth
  · cases i <;> exact res.get 10 _ _ rfl
  · subst T;cases i <;> exact res.get 11 _ _ rfl
  · subst T;cases i <;> exact res.get 12 _ _ rfl
  · subst T;cases i <;> exact res.get 13 _ _ rfl

end WMI.GX.Net.Physical.Book.Link.Build.Form
