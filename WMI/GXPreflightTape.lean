import WMI.GXPreflightKey
import WMI.PackedWalk

/-! # Actual quotient and predecessor tapes from the permanent basis
Input records are read via live forward labels. The high-price
quotient keys are not assumed small in the local rank. -/
namespace WMI.PivotCache.Rebase.Register.Preflight.Pairs
open WMI.RAM WMI.Packed.Walk
open WMI.GX.Net.Physical.Book.Link.Rank (dec)
open WMI.GX.Net.Physical.Book.Link WMI.GX.Net.Physical.Book.Link.Build

variable {b r a i n p q d f j : ℕ} {s t : State b} {side : Bool}
  {x : ℤ} {ys : List ℤ}


theorem rest (h : Agenda s d r f a side (x::ys))
    (lo : d≤p) (hi : p≤q) (cap : q<2^b) (fr : Aside s t p q 2) :
    Agenda t d r (f+1) a side ys := by
  intro i v hv
  obtain ⟨hf,hc,j,ha,data,tag⟩ := h (i+1) v hv
  have hn : side.toNat ≤ 1 := by cases side <;> decide
  have keep (k : ℕ) (hk : k<d) : t.mem (word b k)=s.mem (word b k) :=
    fr _ (.inl (by rw [word_exact (by omega)];omega)) (.inl (by rw [word_exact (by omega)];omega))
  rw [show f+1+i=f+(i+1) by omega]
  refine ⟨hf,hc,j,ha,(keep _ hf).trans data,?_⟩
  unfold atPrice
  rw [keep _ (by omega)];exact tag

theorem prep (h : Point s r a f ys.length i p q side)
    (ag : Agenda s d r f a side ys)
    (lo : d≤p) (split : p+2*ys.length≤q) (cap : q+2*ys.length<2^b) :
    ∃ t k, Exec (loop side) s k t ∧ k≤23*ys.length+1 ∧
      Built t r i p q ys ∧ Aside s t p q (2*ys.length) := by
  induction ys generalizing s f i p q with
  | nil => exact ⟨s,1,.stop h.rest,by simp,by intro j z hz;simp at hz,fun _ _ _=>rfl⟩
  | cons x ys ih =>
    rw [List.length_cons] at split cap h ⊢
    obtain ⟨_,fit,j,_,s0,s1⟩ := ag 0 x rfl
    obtain ⟨J,eq,hi,low⟩ := load h s0 s1 fit
    obtain ⟨K,W,m⟩ := wrote J (by omega) (by omega) (by omega) hi low
    have keep : Aside s (execute write (execute (take side) s)) p q 2 := fun z z₁ z₂ => (m z z₁ z₂).trans (congrFun eq z)
    obtain ⟨t,k,e,cost,X,F⟩ := ih K (rest ag lo (by omega) (by omega) keep)
      (by omega) (by omega) (by omega)
    have l : (take side).length≤9 := by cases side <;> decide
    have w : write.length=12 := rfl
    have pos : s.reg 31≠word b 0 := by rw [h.rest];exact wNonzero (by omega) (by omega)
    refine ⟨t,_,.more pos (.seq (block_exec (take side) s) (block_exec write _)) e,by omega,?_,?_⟩
    · intro j z hz
      cases j with
      | zero =>
        rw [List.getElem?_cons_zero,Option.some.injEq] at hz
        subst z
        simp only [Nat.mul_zero,Nat.add_zero]
        refine ⟨?_,?_,?_,?_⟩
        · rw [F _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)]
          exact W.ix
        · rw [F _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)]
          exact W.val
        · rw [F _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)]
          exact W.ix'
        · rw [F _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)]
          exact W.val'
      | succ j =>
        rw [show i+2*j.succ=i+2+2*j by omega,show p+2*j.succ=p+2+2*j by omega,
          show q+2*j.succ=q+2+2*j by omega]
        exact X j z hz
    · intro z hp hq
      exact (F z (by omega) (by omega)).trans (keep z (by omega) (by omega))

end WMI.PivotCache.Rebase.Register.Preflight.Pairs
