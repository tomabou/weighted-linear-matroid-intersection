import WMI.GXEditWrite

/-!
# Per-record semantics of the accepted-event loop

A sparse update touches only the three live key words. The distance
word is a scratch field and is not needed to prove these equations.
The bounds exclude wrap for both the source tape and the records.
-/
namespace WMI.GX.Net.Physical.Book.Link.Edit
open WMI.RAM WMI.Search WMI.Search.Parser

variable {b a p n k top i j count : ℕ} {s t : State b} {e : Event} {es : List Event}

structure Cell (b : ℕ) where
  price : Word b
  priority : Word b
  flag : Word b

def slot (s : State b) (a i : ℕ) : Cell b :=
  ⟨s.mem (word b (a+4*i)),s.mem (word b (a+4*i+1)),s.mem (word b (a+4*i+3))⟩

def lower (top : ℕ) (x : Cell b) : Cell b :=
  ⟨Bin.eval .sub x.price (word b 1),word b top,word b 1⟩

def applyOne (n j top : ℕ) (e : Event) (x : Cell b) :=
  if dest n e = some j then lower top x else x

def applied (n j top : ℕ) (x : Cell b) : List Event → Cell b
  | [] => x
  | e::es => applied n j (top+1) (applyOne n j top e x) es

theorem elsewhere (hm : t.mem = changeMem s a top (some i)) (hi : a+4*i+4 ≤ 2^b)
    (x : Word b) (hx : x.val < a+4*i ∨ a+4*i+4 ≤ x.val) : t.mem x = s.mem x := by
  have ne (v : ℕ) (hv : a+4*i ≤ v ∧ v < a+4*i+4) : x ≠ word b v := by
    intro eq
    rw [eq,word_exact (by omega)] at hx
    omega
  rw [hm,changeMem,State.write_ne _ _ (ne _ (by omega)),
    State.write_ne _ _ (ne _ (by omega)),State.write_ne _ _ (ne _ (by omega))]

theorem here (hm : t.mem = changeMem s a top (some i)) (hi : a+4*i+4 ≤ 2^b) :
    slot t a i = lower top (slot s a i) := by
  have ne (v w : ℕ) (hv : v < w) (hw : w < 2^b) : word b v ≠ word b w := by
    rw [ne_eq,Fin.ext_iff,word_exact hw,word_exact (by omega)];omega
  unfold slot lower
  rw [hm,changeMem,State.write_ne _ _ (ne _ _ (by omega) (by omega)),
    State.write_ne _ _ (ne _ _ (by omega) (by omega)),State.write_eq,
    State.write_ne _ _ (ne _ _ (by omega) (by omega)),State.write_eq,State.write_eq]

theorem changed (hm : t.mem = changeMem s a top (dest n e))
    (hn : 2*n ≤ count) (hi : a+4*count ≤ 2^b) :
    Parser.Frame s t a (8*n) ∧
      ∀ j < count, slot t a j = applyOne n j top e (slot s a j) := by
  unfold applyOne
  cases he : dest n e with
  | none =>
    rw [he,changeMem] at hm
    refine ⟨fun x _ => congrFun hm x,fun j hj => ?_⟩
    simp only [slot,hm,reduceCtorEq,ite_false]
  | some i =>
    have := (dest_ok he).2.1
    rw [he] at hm
    have hbound : a+4*i+4 ≤ 2^b := by omega
    refine ⟨fun x hx => elsewhere hm hbound x (by omega),?_⟩
    intro j hj
    by_cases h : i=j
    · subst j
      rw [ite_eq_left rfl]
      exact here hm hbound
    · rw [ite_eq_right (fun eq => h (Option.some.inj eq))]
      have fr (u : ℕ) (hu : a+4*j ≤ u ∧ u < a+4*j+4) :
          t.mem (word b u) = s.mem (word b u) :=
        elsewhere hm hbound _ (by rw [word_exact (by omega)];omega)
      unfold slot
      rw [fr _ (by omega),fr _ (by omega),fr _ (by omega)]

def Separate (p k a n : ℕ) := p+2*k ≤ a ∨ a+8*n ≤ p

theorem tape_frame (h : Parser.Tape s p es) (sep : Separate p es.length a n)
    (fit : p+2*es.length ≤ 2^b) (fr : Parser.Frame s t a (8*n)) : Parser.Tape t p es := by
  unfold Separate at sep
  induction es generalizing p with
  | nil => trivial
  | cons e es ih =>
    rw [List.length_cons] at sep fit
    refine ⟨?_,?_,ih h.2.2 (by omega) (by omega)⟩
    · rw [fr _ (by rw [word_exact (by omega)];omega)];exact h.1
    · rw [fr _ (by rw [word_exact (by omega)];omega)];exact h.2.1

theorem sweep (hr : Ready s a p n es.length top)
    (ht : Parser.Tape s p es) (hw : 11 < 2^b) (hs : ∀ e ∈ es, Size b e)
    (sep : Separate p es.length a n) (fit : p+2*es.length ≤ 2^b)
    (hn : 2*n ≤ count) (hi : a+4*count ≤ 2^b) :
    ∃ k t, Exec (.loop 47 body) s k t ∧ k ≤ 28*es.length+1 ∧
      t.reg 226 = word b (top+es.length) ∧ Parser.Frame s t a (8*n) ∧
      ∀ j < count, slot t a j = applied n j top (slot s a j) es := by
  induction es generalizing s p top with
  | nil => exact ⟨_,s,.stop hr.count,le_rfl,hr.clock,fun _ _ => rfl,fun _ _ => rfl⟩
  | cons e es ih =>
    rw [List.length_cons] at hr sep fit
    have len : es.length+1 < 2^b := by omega
    have ne : s.reg 47 ≠ word b 0 := by rw [hr.count];exact Rank.nonzero len (by omega)
    obtain ⟨u,y,ey,hu,hy,hm⟩ := one hr (e:=e) ⟨ht.1,ht.2.1⟩ hw (by omega)
      (hs e (List.mem_cons_self ..)) len
    obtain ⟨fr,st⟩ := changed hm hn hi
    have sep' : Separate (p+2) es.length a n := by unfold Separate at *;omega
    have fit' : p+2+2*es.length ≤ 2^b := by omega
    obtain ⟨k,t,et,hk,clock,fr',st'⟩ := ih hy (tape_frame ht.2.2 sep' fit' fr)
      (fun z hz => hs _ (List.mem_cons_of_mem _ hz)) sep' fit'
    refine ⟨_,_,.more ne ey et,by rw [List.length_cons];omega,?_,
      fun x hx => (fr' x hx).trans (fr x hx),?_⟩
    · rw [clock,List.length_cons,show top+1+es.length=top+(es.length+1) by omega]
    · intro j hj
      rw [st' j hj,st j hj,applied]

theorem run (ht : Parser.Tape s p es) (hw : 11 < 2^b) (hs : ∀ e ∈ es, Size b e)
    (sep : Separate p es.length a n) (fit : p+2*es.length ≤ 2^b)
    (hn : 2*n ≤ count) (hi : a+4*count ≤ 2^b)
    (src : s.reg 35 = word b p) (len : (s.reg 24).val = es.length)
    (tags : s.reg 140 = word b n) (clock : s.reg 226 = word b top)
    (base : s.reg 230 = word b a) :
    ∃ k t, Exec code s k t ∧ k ≤ 28*es.length+10 ∧
      t.reg 226 = word b (top+es.length) ∧ Parser.Frame s t a (8*n) ∧
      (∀ j < count, slot t a j = applied n j top (slot s a j) es) ∧
      ∀ i : Reg, (i.val < 46 ∨ 60 < i.val) → i ≠ 226 → t.reg i = s.reg i := by
  have init' : Ready (execute init s) a p n es.length top :=
    ⟨src,by change s.reg 24 = _;rw [←len,word_round],rfl,rfl,rfl,rfl,rfl,rfl,rfl,tags,clock,base⟩
  have old : Parser.Tape (execute init s) p es :=
    tape_frame ht sep fit (fun _ _ => rfl)
  obtain ⟨k,t,et,hk,hc,fr,out⟩ := sweep init' old hw hs sep fit hn hi
  have exec : Exec code s (9+k) t := .seq (block_exec _ _) et
  refine ⟨_,_,exec,by omega,hc,fun x hx => fr x hx,fun j hj => out j hj,?_⟩
  intro i hi ne
  exact Rank.frame exec (f:=fun j => decide (46 ≤ j.val ∧ j.val ≤ 60 ∨ j=226)) (by decide)
    i (by simp [ne];omega)

end WMI.GX.Net.Physical.Book.Link.Edit
