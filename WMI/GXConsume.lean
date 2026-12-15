import WMI.GXDeck

/-!
# Feeding the compact lists directly to the row program

The only input to the loop is the physical stream produced by the
selector together with the static descriptor deck. Each activation
reads the next word, calculates its descriptor address, and uses the
current threshold as its source distance. Zero-length relaxations
among these entries cannot alter that distance.
-/
namespace WMI.GX.Net.Physical.Book.Dispatch
open WMI.RAM WMI.GX.Bits WMI.GX.Dist WMI.Search.Lanes Desc Lane Lane.Stream

variable {E K : Type} [Field K] {r b n p Δ : ℕ} {g : Book E K r b} {s t z : State b}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {q : c.At}
variable {X Y : Labels E r} {v : V E r} {a : Bank}
variable [DecidableEq E] [DecidableEq K] {d : V E r → ℕ}
variable {vs us : List (V E r)} {js : List ℕ} {m : Wave.Mark (V E r)}

def budget (g : Book E K r b) (q : c.At) (vs : List (V E r)) :=
  (73+25*planes r) * vs.length + maskedCharge q vs g.labels.length b

omit [DecidableEq K] in
theorem append_cost (g : Book E K r b) (q : c.At) (vs us : List (V E r)) :
    budget g q (vs++us) = budget g q vs + budget g q us := by
  simp only [budget,maskedCharge,leftCalls,rightCalls,List.filter_append,List.length_append]
  ring

omit [DecidableEq K] in
theorem nil_cost (g : Book E K r b) (q : c.At) : budget g q [] = 0 := by
  simp [budget,maskedCharge,leftCalls,rightCalls]

omit [DecidableEq K] in
theorem cons_cost (g : Book E K r b) (q : c.At) (v : V E r) (vs : List (V E r)) :
    budget g q (v::vs) = 9 + price g q v + budget g q vs := by
  rw [←List.singleton_append,append_cost]
  unfold price budget
  rw [List.length_singleton,Nat.mul_one]
  omega

def push (g : Book E K r b) (q : c.At) (X Y : Labels E r)
    (vs : List (V E r)) (d : V E r → ℕ) := sweep (vs.flatMap (rows q X Y g.labels)) d

theorem push_append (g : Book E K r b) (q : c.At) (X Y : Labels E r) (vs us : List (V E r))
    (d : V E r → ℕ) :
    push g q X Y (vs++us) d = push g q X Y us (push g q X Y vs d) := by
  rw [push,push,push,sweep,sweep,sweep,List.flatMap_append,List.foldl_append]

theorem clocks (hl : ∀ v ∈ vs, d v = n) (h : d v = n) :
    push g q X Y vs d v = n := by
  have lo : ∀ e ∈ vs.flatMap (rows q X Y g.labels), n ≤ d e.src := by
    intro e he
    obtain ⟨u,hu,he⟩ := List.mem_flatMap.mp he
    rw [((rows_source g.cover _ _).mp he).2,hl _ hu]
  apply le_antisymm ((sweep_le _ _ _).trans h.le)
  simpa only [h,min_self] using Wave.floor lo v

theorem takeList (net : Network g q X Y Δ) (deck : Deck g q X Y s)
    (clock : Clock s r n) (cap : ∀ w, d w ≤ 5*r+1) (img : Mate.Image g.directory s d)
    (times : ∀ v ∈ vs, d v = n) (cur : Cursor s p js.length)
    (lo : g.time ≤ p) (streamed : Written s p js)
    (correct : js.map (fun j => (g.group a)[j]?) = vs.map some) :
    ∃ k t, Exec (consume a) s k t ∧ k ≤ budget g q vs + 1 ∧
      Stable s t ∧ g.Still s t ∧ Mate.Image g.directory t (push g q X Y vs d) := by
  induction js generalizing s d p vs with
  | nil =>
    have eq : vs = [] := by simpa using correct.symm
    subst vs
    have stop : s.reg 64 = word b 0 := by
      have he : (s.reg 64).val = 0 := cur.left
      rw [←he,word_round]
    exact ⟨1,s,.stop stop,Nat.le_add_left _ _,fun _ _ => rfl,fun _ _ => rfl,img⟩
  | cons j js ih =>
    cases vs with
    | nil => simp at correct
    | cons v vs =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at correct
      rw [List.length_cons] at cur
      rw [Written] at streamed
      have hj : j < (g.group a).length := by
        by_contra! hn
        rw [List.getElem?_eq_none hn] at correct
        cases correct.1
      have next : s.reg 64 ≠ word b 0 := by
        intro h
        have := cur.left
        rw [h,word_val,Nat.zero_mod] at this
        omega
      let u := execute (step a) s
      have sf : Stable s u := step_stable s a
      have su : g.Still s u := Still.of_mem rfl
      have atSlot := cur.points streamed.1 (deck.low a j hj)
      have now := times v (List.mem_cons_self ..)
      have card := (deck.cards a j v correct.1).keep su (deck.low a j hj)
      have tm : Clock u r (d v) := now.symm ▸ clock_kept clock sf
      have im : Mate.Image g.directory u d := img
      obtain ⟨k,t,et,cost,fr,st,mid⟩ := act net card atSlot tm cap im
      have sf' := sf.trans (.of_local fr)
      have su' := su.trans st
      have cur' := (cur.next a).keep fr
      have stream' : Written t (p+1) js :=
        Select.write_kept streamed.2 cur'.room (fun x hx _ => su' x (.inr (.inl (by omega))))
      have keep (w) (hw : w ∈ vs) :
          sweep (rows q X Y g.labels v) d w = n := by
        have hx : ∀ y ∈ [v], d y = n := by simp [now]
        simpa only [push,List.flatMap_singleton] using
          clocks (g:=g) (q:=q) (X:=X) (Y:=Y) hx (times w (List.mem_cons_of_mem _ hw))
      obtain ⟨l,z,ez,bnd,reg,stz,fin⟩ := ih (deck.keep sf' su') (clock_kept clock sf')
        (fun w => (sweep_le _ _ _).trans (cap w)) mid keep cur' (by omega) stream' correct.2
      refine ⟨_,z,.more next (.seq (block_exec _ _) et) ez,?_,sf'.trans reg,su'.trans stz,?_⟩
      · have len : (step a).length = 7 := rfl
        rw [cons_cost]
        omega
      · rw [push,List.flatMap_cons,sweep,List.foldl_append]
        exact fin

theorem takeBank (net : Network g q X Y Δ) (deck : Deck g q X Y s)
    (clock : Clock s r m.time) (cap : ∀ w, d w ≤ 5*r+1) (img : Mate.Image g.directory s d)
    (times : ∀ v ∈ g.listed a m, d v = m.time) (issued : Select.Issued g a s m) :
    ∃ k t, Exec (program a) s k t ∧ k ≤ budget g q (g.listed a m) + 3 ∧
      Stable s t ∧ g.Still s t ∧ Mate.Image g.directory t (push g q X Y (g.listed a m) d) := by
  let z := execute (initial a) s
  have st : g.Still s z := Still.of_mem rfl
  have fr := start_stable s a
  have hi : Mate.Image g.directory z d := img
  have lo : g.time ≤ g.output a := by
    have := g.work_lower a
    unfold output
    omega
  have last := issued.2
  change (s.reg _).val = g.output a + (Wave.front (g.group a) m).length at last
  rw [←Front.Emit.length_keys] at last
  have cur := Cursor.opened a (deck.output a) last
  obtain ⟨k,t,e,ht,ft,mt,out⟩ := takeList net (deck.keep fr st) (clock_kept clock fr)
    cap hi times cur lo (Select.write_kept issued.1.2 cur.room (fun _ _ _ => rfl)) (Front.Emit.lookup _ _)
  refine ⟨_,t,.seq (block_exec _ _) e,?_,fr.trans ft,st.trans mt,out⟩
  have : (initial a).length = 2 := rfl
  omega

end WMI.GX.Net.Physical.Book.Dispatch
