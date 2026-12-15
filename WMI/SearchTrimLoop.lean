import WMI.SearchTrim

/-! # Charged prefix execution and the physical abort bit -/
namespace WMI.Search.Trim
open WMI.RAM WMI.Search.Cross WMI.Search.Splice

variable {b p n c d k : ℕ} {s t u : State b} {x : Packet} {xs : List Packet} {caps : Budget}


theorem loop_exec (h : Ready s p c d caps xs) :
    let ys := clip Packet.cost caps xs
    ∃ t k, Exec loop s k t ∧ k ≤ 21*ys.length+1 ∧ t.mem=s.mem ∧
      Output t (c+ys.length) (d+(Mask.queries ys).length) (accepted caps xs) := by
  induction xs generalizing s p c d caps with
  | nil => exact ⟨s,1,.stop h.left,by simp,rfl,h.count,h.rows,h.ok⟩
  | cons x xs ih =>
    have more : s.reg 21 ≠ word b 0 := by
      have := h.room
      rw [List.length_cons] at this
      rw [h.left,List.length_cons];exact Emit.nz (by omega) (by omega)
    obtain ⟨next,fl⟩ := inspect h
    obtain ⟨u,j,go,cost,mem,post⟩ := decide_step next fl
    rw [Result] at post
    rw [clip_cons,accepted]
    have ex : Exec step s (13+j) u := .seq (block_exec _ _) go
    by_cases halt : stop caps x.cost=true
    · rw [ite_eq_left halt] at post
      rw [ite_eq_left halt,ite_eq_left halt]
      obtain ⟨zero,out⟩ := post
      refine ⟨u,_,.more more ex (.stop zero),?_,mem,?_⟩
      · simp only [List.length_singleton];omega
      · rw [rows_cons,show (Mask.queries []).length=0 from rfl,Nat.zero_add];exact out
    · rw [ite_eq_right halt] at post
      rw [ite_eq_right halt,ite_eq_right halt]
      obtain ⟨t,j',next,cc,mm,last⟩ := ih post
      refine ⟨t,_,.more more ex next,?_,mm.trans mem,?_⟩
      · rw [List.length_cons];omega
      · rw [List.length_cons,rows_cons,show ∀ n, c+(n+1)=c+1+n from fun n => by omega,
          show ∀ n, d+(n+delta x)=d+delta x+n from fun n => by omega]
        exact last

theorem tape (written : Lanes.Written s p (words request xs)) (caps : Budget) :
    Lanes.Written s p (words request (clip Packet.cost caps xs)) := by
  induction xs generalizing p caps with
  | nil => trivial
  | cons x xs ih =>
    rw [clip_cons]
    refine ⟨written.1,written.2.1,?_⟩
    split
    · trivial
    · exact ih written.2.2 _

theorem rows_bound (xs : List Packet) : (Mask.queries xs).length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [rows_cons,List.length_cons]
    cases x <;> simp only [delta] <;> omega

structure Args (s : State b) (p : ℕ) (caps : Budget) (xs : List Packet) : Prop where
  ptr : s.reg 20 = word b p
  left : s.reg 21 = word b xs.length
  cap₀ : s.reg 22 = word b (caps false)
  cap₁ : s.reg 23 = word b (caps true)
  width : 20 < 2^b
  bound : ∀ i, caps i < 2^b
  tape : Lanes.Written s p (words request xs)
  room : p+2*xs.length < 2^b

structure Done (s t : State b) (p : ℕ) (ys : List Packet) (ok : Bool) : Prop where
  count : (t.reg 24).val = ys.length
  callers : (t.reg 28).val = (Mask.queries ys).length
  accept : (t.reg 27).val = ok.toNat
  tape : Lanes.Written t p (words request ys)
  mem : t.mem=s.mem

theorem exec (a : Args s p caps xs) :
    let ys := clip Packet.cost caps xs
    ∃ t k, Exec code s k t ∧ k ≤ 21*ys.length+6 ∧ Done s t p ys (accepted caps xs) := by
  let u := execute init s
  have ready : Ready u p 0 0 caps xs :=
    ⟨⟨a.ptr,a.left,a.cap₀,a.cap₁,rfl,rfl,rfl,rfl,rfl,a.width,a.bound⟩,
      written_same (s:=s) rfl a.tape,a.room⟩
  obtain ⟨t,k,go,le,mem,cnt,row,ok⟩ := loop_exec ready
  have sz := (Recursive.clip_sublist Packet.cost caps xs).length_le
  have room := a.room
  have nr := rows_bound (clip Packet.cost caps xs)
  refine ⟨t,_,.seq (block_exec _ _) go,?_,?_,?_,?_,
    written_same (s:=s) mem (tape a.tape caps),mem⟩
  · change 5+k ≤ _
    omega
  · rw [cnt,Nat.zero_add,word_exact (by omega)]
  · rw [row,Nat.zero_add,word_exact (by omega)]
  · have := a.width
    have h : (accepted caps xs).toNat < 2^b := by
      cases accepted caps xs
      · change 0 < 2^b;omega
      · change 1 < 2^b;omega
    rw [ok,word_exact h]

theorem commit_packets (caps : Budget) (ts : List Tick) :
    commit caps ts =
      if accepted caps (ts.map (Packet.frame ∘ Tick.event)) then
        some ((clip total caps ts).map Tick.event)
      else none := by
  induction ts generalizing caps with
  | nil => rfl
  | cons x xs ih =>
    rw [commit,clip_cons,List.map_cons,accepted,
      show (Packet.frame ∘ Tick.event) x = Packet.frame x.event from rfl,
      show (Packet.frame x.event).cost=total x from rfl]
    cases hc : total x with
    | win => rfl
    | idle =>
      simp only [stop, Bool.false_eq_true,ite_false,debit,List.map_cons,ih]
      split <;> rfl
    | charge i =>
      by_cases h : caps i=0
      · simp [stop,h,paid]
      · simp [stop,h,ih]

end WMI.Search.Trim
