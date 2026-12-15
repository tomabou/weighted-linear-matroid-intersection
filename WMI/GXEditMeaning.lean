import WMI.GXEditCells

/-!
# Why a sparse decrement implements return-time retirement

At most one of the chronological events names the given ordinary
physical role. Its position is precisely the shifted virtual clock.
Encoding is modular even at negative values; only decoding requires
the usual bit-length bound.
-/
namespace WMI.GX.Net.Physical.Book.Link.Edit
open WMI.RAM WMI.Search WMI.GX.Net.Priority

variable {b n a j top : ℕ} {s : State b} {e : Event} {es : List Event}
variable {v : Node} {w : Key} {entry : Adjust.Entry}

def encoded (b : ℕ) (w : Key) : Cell b :=
  ⟨Signed.enc b w.p,word b w.t,word b w.edited.toNat⟩

theorem enc_dec (x : Word b) : Signed.enc b (Signed.dec x) = x := by
  unfold Signed.dec
  split
  · rw [Signed.enc_nat,word_round]
  · apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [Signed.enc_val,Int.sub_emod_right,Int.emod_eq_of_lt (by omega)
      (by have := x.isLt;omega)]

theorem encode_slot (h : Emit.KeyAt s (a+4*j) entry) : slot s a j = encoded b entry.key := by
  unfold slot encoded
  rw [←h.1,←h.2.1,←h.2.2,enc_dec,word_round,word_round]

theorem decode_slot (h : slot s a j = encoded b entry.key)
    (hp : Signed.Fits b entry.key.p) (ht : entry.key.t < 2^b) (hw : 1 < 2^b) :
    Emit.KeyAt s (a+4*j) entry := by
  have h₀ := congrArg Cell.price h
  have h₁ := congrArg Cell.priority h
  have h₂ := congrArg Cell.flag h
  simp only [slot,encoded] at h₀ h₁ h₂
  refine ⟨?_,?_,?_⟩
  · rw [h₀,Signed.exact_decode hp]
  · rw [h₁,word_exact ht]
  · rw [h₂,word_exact (by cases entry.key.edited <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega)]

theorem lowered (b top : ℕ) (w : Key) :
    lower top (encoded b w) = encoded b (w.retire top) := by
  simp only [lower,encoded,Key.retire,← Signed.enc_one,Signed.sub]
  rw [Signed.enc_one]
  rfl

theorem idle (n j top : ℕ) (x : Cell b) (clear : ∀ e ∈ es, dest n e ≠ some j) :
    applied n j top x es = x := by
  induction es generalizing top with
  | nil => rfl
  | cons e es ih =>
    rw [applied,applyOne,ite_eq_right (clear e (List.mem_cons_self ..))]
    exact ih (top+1) (fun u hu => clear u (List.mem_cons_of_mem _ hu))

theorem sparse (n j top b : ℕ) (w : Key)
    (once : es.count (.ret v) ≤ 1)
    (hit : ∀ e ∈ es, dest n e = some j ↔ e = .ret v) :
    applied n j top (encoded b w) es = encoded b (retKey top es v w) := by
  induction es generalizing top w with
  | nil => simp [applied,retKey]
  | cons e es ih =>
    have each := hit e (List.mem_cons_self ..)
    have tail := fun u hu => hit u (List.mem_cons_of_mem e hu)
    simp only [applied,applyOne,each]
    have count : es.count (.ret v) ≤ 1 := by
      rw [List.count_cons] at once
      omega
    split
    next eq =>
      subst e
      rw [lowered,ih _ _ count tail,retKey.head _ _ once]
    next ne =>
      rw [ih _ _ count tail,retKey.skip _ _ _ ne]

end WMI.GX.Net.Physical.Book.Link.Edit
