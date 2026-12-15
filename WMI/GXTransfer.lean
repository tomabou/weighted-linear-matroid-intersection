import WMI.GXExtract

/-!
# Complete extraction of the threshold output

The price, priority and edited fields must already be present.
Distance cells can contain arbitrary old words.  Extraction computes
their new values, *and* the minimum over terminal singletons, during
one linear scan of the original logical endpoint order.
-/
namespace WMI.GX.Net.Physical.Book.Link.Emit
open WMI.RAM WMI.GX.Bits WMI.GX.Dist Lane Lane.Stream

variable {E K : Type} {r b p a n j : ℕ} {g : Book E K r b} {s t z : State b}
variable {v : V E r} {vs : List (V E r)} {e : Adjust.Entry} {es : List Adjust.Entry}

def KeyAt (s : State b) (a : ℕ) (e : Adjust.Entry) :=
  Signed.dec (s.mem (word b a)) = e.key.p ∧ (s.mem (word b (a+1))).val = e.key.t ∧
    (s.mem (word b (a+3))).val = e.key.edited.toNat

def Old (s : State b) (a : ℕ) (es : List Adjust.Entry) :=
  ∀ i e, es[i]? = some e → KeyAt s (a+4*i) e

theorem Old.head (h : Old s a (e::es)) : KeyAt s a e := by simpa using h 0 e rfl
theorem Old.tail (h : Old s a (e::es)) : Old s (a+4) es := by
  intro i u he
  rw [show a+4+4*i = a+4*(i+1) by omega]
  exact h (i+1) u he

theorem Old.keep (h : Old s a es) (fit : a+4*es.length < 2^b)
    (fr : ∀ x : Word b, a ≤ x.val → x.val < a+4*es.length → t.mem x = s.mem x) :
    Old t a es := by
  intro i e he
  have hi : i < es.length := by
    by_contra! hn
    rw [List.getElem?_eq_none hn] at he
    contradiction
  have use {p} (hl : a+4*i ≤ p) (hu : p < a+4*i+4) : t.mem (word b p) = s.mem (word b p) :=
    fr _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)
  unfold KeyAt
  rw [use (by omega) (by omega),use (by omega) (by omega),use (by omega) (by omega)]
  exact h i e he

theorem key_filled (h : KeyAt s a e) (fit : a+4 < 2^b) (lim : e.dist < 2^b)
    (he : t.mem = (s.write (word b (a+2)) (word b e.dist)).mem)
    (fr : ∀ x : Word b, x.val < a+4 → z.mem x = t.mem x) :
    Adjust.At z a e := by
  have use (p : ℕ) (hp : p < a+4) (hn : p ≠ a+2) :
      z.mem (word b p) = s.mem (word b p) := by
    rw [fr _ (by rw [word_exact (by omega)];omega),he,State.write_ne]
    rw [ne_eq,Fin.ext_iff,word_exact (by omega),word_exact (by omega)]
    exact hn
  refine ⟨?_,?_,?_,?_⟩
  · rw [use _ (by omega) (by omega)]
    exact h.1
  · rw [use _ (by omega) (by omega)]
    exact h.2.1
  · rw [fr _ (by rw [word_exact (by omega)];omega),he,State.write_eq,word_exact lim]
  · rw [use _ (by omega) (by omega)]
    exact h.2.2

variable [Field K] [DecidableEq E] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {q : c.At} {d : V E r → ℕ}

def visit (q : c.At) (d : V E r → ℕ) (vs : List (V E r)) (j : ℕ) :=
  vs.foldl (fun z v => update q v z (d v)) j

theorem one (h : Ready s r p a (n+1) j) (slot : Slot g q s p v)
    (img : Mate.Image g.directory s d) (fit : d v < 2^b) :
    ∃ t, Exec body s (11*planes r+19) t ∧
      Ready t r (p+4) (a+4) n (update q v j (d v)) ∧
      t.mem = (s.write (word b (a+2)) (word b (d v))).mem := by
  obtain ⟨u,e,mem,val,fr⟩ := Index.read (h.locate slot) (img v)
  have mid := h.gathered.keep fr
  have eq : u.mem = s.mem := mem
  have l : Slot g q u p v := by
    refine ⟨?_,?_,?_,?_⟩ <;> rw [eq]
    · exact slot.address
    · exact slot.index
    · exact slot.beginBit
    · exact slot.endBit
  refine ⟨execute send u,?_,mid.next l val fit,?_⟩
  · rw [show 11*planes r+19=gather.length+(11*planes r+3+send.length) by
      have h₁ : gather.length=4 := rfl
      have h₂ : send.length=12 := rfl
      omega]
    exact .seq (block_exec _ _) (.seq e (block_exec _ _))
  · rw [mid.store val]
    simp only [State.write,eq]

def ticks (r n : ℕ) := (11*planes r+21)*n+1

theorem loop_run (h : Ready s r p a vs.length j)
    (slots : Slots g q s p vs) (old : Old s a es)
    (img : Mate.Image g.directory s d) (fit : ∀ v, d v < 2^b)
    (gap : p+4*vs.length ≤ a ∨ (a+4*vs.length ≤ p ∧ p+4*vs.length < 2^b)) (hi : a+4*vs.length ≤ g.space.base)
    (agree : vs.map d = es.map Adjust.Entry.dist) :
    ∃ t, Exec loop s (ticks r vs.length) t ∧
      (t.reg 224).val = visit q d vs j ∧ Adjust.Tape t a es ∧ Adjust.Outside s t a (4*vs.length) := by
  induction vs generalizing s a p j es with
  | nil =>
    have eq : es = [] := by simpa using agree.symm
    subst es
    have he : s.reg 64 = word b 0 := by
      have ht : (s.reg 64).val = 0 := h.count
      rw [←ht,word_round]
    exact ⟨s,.stop he,h.best,trivial,fun _ _ => rfl⟩
  | cons v vs ih =>
    cases es with
    | nil => simp at agree
    | cons e es =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at agree
      rw [List.length_cons] at h gap hi ⊢
      have hl : vs.length = es.length := by simpa only [List.length_map] using congrArg List.length agree.2
      have ne : s.reg 64 ≠ word b 0 := by
        intro he
        have hf := h.count
        rw [he,word_val,Nat.zero_mod] at hf
        omega
      obtain ⟨u,eu,hu,mem⟩ := one h slots.head img (fit v)
      have hs := h.room
      have outside (x : Word b) (hx : x.val < a ∨ a+4 ≤ x.val) : u.mem x = s.mem x := by
        rw [mem,State.write_ne]
        intro he
        subst x
        rw [word_exact (by omega)] at hx
        omega
      have hi' : Mate.Image g.directory u d := pass img (fun x hx => outside x (by omega))
      obtain ⟨t,et,hbest,tape,fr⟩ := ih hu
        (slots.tail.keep hu.low (fun x hy hx => outside x (by omega)))
        (old.tail.keep (by omega) (fun x hx _ => outside x (by omega)))
        hi' (by omega) (by omega) agree.2
      refine ⟨t,?_,hbest,⟨?_,tape⟩,?_⟩
      · rw [show ticks r (vs.length+1) = 1+(11*planes r+19)+1+ticks r vs.length by
          rw [ticks,ticks,Nat.mul_succ];omega]
        exact .more ne eu et
      · rw [agree.1] at mem
        exact key_filled old.head (by omega) (agree.1 ▸ fit v) mem (fun x hx => fr x (.inl hx))
      · intro x hx
        rw [fr _ (by omega),outside _ (by omega)]

end WMI.GX.Net.Physical.Book.Link.Emit
