import WMI.SearchTrialSetup

/-! # Emitting a fixed register record to an append-only work tape -/
namespace WMI.Search.Trials
open WMI.RAM WMI.Search.Cut WMI.Search.Nested.Dispatch
variable {b r n h i f a d p q x y z j k l : ℕ} {s t u : State b}

variable {w unit : Reg} {reg : List Reg} {xs : List ℕ}

def store (w unit : Reg) : List Reg → List Op
 | [] => []
 | i::is => .store w i :: .alu .add w w unit :: store w unit is

def Values (s : State b) : List Reg → List ℕ → Prop
 | [], [] => True
 | i::is, x::xs => s.reg i=word b x ∧ Values s is xs
 | _,_ => False

theorem Values.shift (h : Values s reg xs) (fr : ∀ i ∈ reg, t.reg i=s.reg i) :
    Values t reg xs := by
  induction reg generalizing xs <;> cases xs <;> try contradiction
  · trivial
  · exact ⟨(fr _ (by simp)).trans h.1,by
      rename_i ih _ _
      exact ih h.2 (fun i hi => fr _ (List.mem_cons_of_mem _ hi))⟩

theorem store_exec (data : Values s reg xs) (ptr : s.reg w=word b p) (one : s.reg unit=word b 1)
    (nu : unit ≠ w) (avoid : w ∉ reg) (fit : p+xs.length < 2^b) :
    let t := execute (store w unit reg) s
    Lanes.Written t p xs ∧ Parser.Frame s t p xs.length ∧
      t.reg w=word b (p+xs.length) ∧ ∀ i : Reg, i ≠ w → t.reg i=s.reg i := by
  intro t
  induction reg generalizing xs p s with
  | nil =>
    cases xs
    · exact ⟨trivial,fun _ _ => rfl,ptr,fun _ _ => rfl⟩
    · contradiction
  | cons i is ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      let s' := s.write (s.reg w) (s.reg i)
      let u := s'.put w (Bin.eval .add (s.reg w) (s.reg unit))
      have mem : u.mem=(s.write (word b p) (word b x)).mem := by
        change (s.write (s.reg w) (s.reg i)).mem=_
        rw [ptr,data.1]
      have keep (j : Reg) (ne : j ≠ w) : u.reg j=s.reg j := State.put_ne _ _ ne
      rw [List.length_cons] at fit ⊢
      obtain ⟨tail,fr,last,safe⟩ := ih (s:=u) (p:=p+1) (xs:=xs)
        (Values.shift data.2 (fun j hj => keep j (by rintro rfl;exact avoid (List.mem_cons_of_mem _ hj))))
        (by unfold u;rw [State.put_eq,ptr,one,Parser.add])
        ((keep _ nu).trans one) (fun h => avoid (List.mem_cons_of_mem _ h)) (by omega)
      have small : (word b p).val=p := word_exact (by omega)
      refine ⟨⟨?_,tail⟩,?_,last.trans (by rw [show p+1+xs.length=p+(xs.length+1) by omega]),
        fun j ne => (safe j ne).trans (keep _ ne)⟩
      · exact (fr _ (.inl (by omega : (word b p).val < p+1))).trans
          ((congrFun mem _).trans (State.write_eq _ _ _))
      · intro z hz
        have ne : z ≠ word b p := by rintro rfl;omega
        exact (fr _ (by omega)).trans ((congrFun mem _).trans (State.write_ne _ _ ne))

theorem seed_low {ss : List Seed} (input : SeedRAM.Tape s p ss) (low : p+3*ss.length ≤ a)
    (fit : a < 2^b) (mem : ∀ z : Word b, z.val<a → t.mem z=s.mem z) :
    SeedRAM.Tape t p ss := by
  induction ss generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨⟨g,hg,fst,snd,third⟩,tail⟩ := input
    rw [List.length_cons] at low
    exact ⟨⟨g,hg,(congrArg Fin.val (mem (word b (p+0)) (by rw [word_exact (by omega)];omega))).trans fst,
        (congrArg Fin.val (mem (word b (p+1)) (by rw [word_exact (by omega)];omega))).trans snd,
        (congrArg Fin.val (mem (word b (p+2)) (by rw [word_exact (by omega)];omega))).trans third⟩,ih tail (by omega)⟩

end WMI.Search.Trials
