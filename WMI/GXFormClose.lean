import WMI.GXFormFit

/-! # Concrete final header: all four buffers, streams, decks and distances -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Form
open WMI.RAM Lane Lane.Stream
variable {E K : Type} {r b q x a y z k : ℕ} {s t : State b} {F : Bool → ℕ}
variable {G : Book E K r b}

structure Armed (G : Book E K r b) (q x : ℕ) (t : State b) : Prop where
  header : Pending.Header G t
  decks : ∀ u, (t.reg (Dispatch.table u)).val = (rack G q x).deck u
  outputs : ∀ u, (t.reg (Dispatch.stream u)).val = G.output u
  size : t.reg 231 = word b (2*(G.labels.length+r))
  last : t.reg 242 = word b G.limit

theorem time_eq (h : Fits G q x z) :
    (time q).eval (env r G.labels.length b x a y F) = G.time := by
  rw [Book.time,h.arena,width_eq h.aspect];rfl

theorem work_eq (h : Fits G q x z) (u : Bank) :
    (work q u).eval (env r G.labels.length b x a y F) = G.work u := by
  change (time q).eval (env r G.labels.length b x a y F) + planes r + _ = _
  rw [time_eq h];rfl

theorem out_eq (h : Fits G q x z) (u : Bank) :
    (out q u).eval (env r G.labels.length b x a y F) = G.output u := by
  change (work q u).eval (env r G.labels.length b x a y F) + 1 + _ = _
  rw [work_eq h,Book.output,Book.count,group_size]
  rcases u with ⟨i,j⟩;cases j <;> rfl

theorem limit_eq (h : Fits G q x z) :
    (limit q).eval (env r G.labels.length b x a y F) = G.limit := by
  change (time q).eval (env r G.labels.length b x a y F) + planes r + _ = _
  rw [time_eq h];rfl

theorem close_ready (h : Fits G q x z) (base : Header t r G.labels.length x a y F k)
    (res : Written s t (close q) (env r G.labels.length b x a y F)) :
    Armed G q x t := by
  have hb : 1<b := by have := h.wide;unfold planes at this;omega
  have loaded (p : Param) := base.args p
  have bound : G.time < 2^b := by have := h.room;unfold Book.limit at this;omega
  have width : (t.reg 135).val = planes r :=
    (congrArg Fin.val (loaded .width)).trans (word_exact (h.wide.trans_lt Nat.lt_two_pow_self))
  have bits : (t.reg 136).val = b :=
    (congrArg Fin.val (loaded .bits)).trans (word_exact Nat.lt_two_pow_self)
  have table (u : Bank) : (rack G q x).deck u < 2^b := by
    have := h.deck u
    exact (Nat.le_add_right _ _).trans_lt (this.2.1.trans_lt (this.2.2.trans h.base_lt))
  refine ⟨⟨h.fit,⟨hb,base.lead,?_,?_,?_,width,bits,?_⟩,loaded .rank,loaded .labels⟩,
    ?_,?_,res.get 17 _ _ rfl,?_⟩
  · have slots (u : Bank) :
        t.reg (Select.ptr u) = word b (G.space.dist u) := by
      rw [←dist_eq (F:=F) (a:=a) (y:=y) (T:=rack G q x) rfl h.aspect h.arena]
      rcases u with ⟨i,j⟩;cases i <;> cases j
      · exact res.get 8 _ _ rfl
      · exact res.get 9 _ _ rfl
      · exact res.get 10 _ _ rfl
      · exact res.get 11 _ _ rfl
    intro u;rw [slots,word_exact (h.banks _).2.2]
  · have banks (u : Bank) : t.reg (Select.bitmap u) = word b (G.work u) := by
      rw [←work_eq (F:=F) (a:=a) (y:=y) h]
      rcases u with ⟨i,j⟩;cases i <;> cases j
      · exact res.get 12 _ _ rfl
      · exact res.get 13 _ _ rfl
      · exact res.get 14 _ _ rfl
      · exact res.get 15 _ _ rfl
    intro u;rw [banks,word_exact (h.banks _).1]
  · intro u
    have hv : t.reg (Select.packetsReg u) = word b (G.count u) := by
      rw [Book.count,group_size]
      rcases u with ⟨i,j⟩;cases j
      · exact loaded .rows
      · exact loaded .cols
    rw [hv,word_exact (h.count _)]
  · rw [res.get 16 _ _ rfl,time_eq h,word_exact bound]
  · have fields (u : Bank) : t.reg (Dispatch.table u) = word b ((rack G q x).deck u) := by
      rcases u with ⟨i,j⟩;cases i <;> cases j
      · exact res.get 0 _ _ rfl
      · exact res.get 1 _ _ rfl
      · exact res.get 2 _ _ rfl
      · exact res.get 3 _ _ rfl
    intro u;rw [fields,word_exact (table _)]
  · have fields (u : Bank) : t.reg (Dispatch.stream u) = word b (G.output u) := by
      rw [←out_eq (F:=F) (a:=a) (y:=y) h]
      rcases u with ⟨i,j⟩;cases i <;> cases j
      · exact res.get 4 _ _ rfl
      · exact res.get 5 _ _ rfl
      · exact res.get 6 _ _ rfl
      · exact res.get 7 _ _ rfl
    intro u;rw [fields,word_exact (h.banks _).2.1]
  · rw [res.get 18 _ _ rfl,limit_eq h]

end WMI.GX.Net.Physical.Book.Link.Build.Form
