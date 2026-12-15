import WMI.GXSelectorCall

/-!
# Selection of all four banks

An arbitrary duplicate-free bank schedule runs correctly. The actual
schedule is the physical order, so concatenating the four vertex lists
requires no sort or secondary filtering.
-/
namespace WMI.GX.Net.Physical.Book.Select
open WMI.RAM WMI.GX.Bits WMI.GX.Dist WMI.Packed.Rows WMI.Search.Lanes Lane Lane.Stream

variable {E K : Type} {r b : ℕ} {g : Book E K r b} {s t z : State b} {a c : Bank}
variable [DecidableEq E] {m : Wave.Mark (V E r)} {xs : List Bank}

def code (xs : List Bank) := xs.foldr (fun a c => Cmd.seq (visit a) c) Cmd.skip
def price (g : Book E K r b) (xs : List Bank) (m : Wave.Mark (V E r)) :=
  (xs.map fun a => g.cost a m + 12).sum
def queue (g : Book E K r b) (xs : List Bank) (m : Wave.Mark (V E r)) :=
  xs.flatMap (fun a => g.listed a m)

structure Outcome (g : Book E K r b) (s t : State b) (xs : List Bank)
    (m : Wave.Mark (V E r)) : Prop where
  core : Core g t m
  stable : Stable s t
  posts : ∀ a ∈ xs, Issued g a t m
  hit : t.reg 138 ≠ word b 0 ↔ s.reg 138 ≠ word b 0 ∨ queue g xs m ≠ []
  keeps : ∀ c, c ∉ xs → Keeps g c s t
  frame : ∀ x, (∀ a ∈ xs, ¬g.memory a x) → t.mem x = s.mem x

theorem schedule (h : Core g s m) (nd : xs.Nodup) (live : ∀ a ∈ xs, g.Live a s m.closed) :
    ∃ t, Exec (code xs) s (price g xs m) t ∧ Outcome g s t xs m := by
  induction xs generalizing s with
  | nil =>
    exact ⟨s,.skip,⟨h,⟨rfl,fun _ _ _ => rfl⟩,by simp,by simp [queue],
      fun _ _ => ⟨fun _ _ => rfl,rfl⟩,fun _ _ => rfl⟩⟩
  | cons a xs ih =>
    obtain ⟨ha,hxs⟩ := List.nodup_cons.mp nd
    obtain ⟨u,e,hu,stable,done,flag,rest,mem⟩ := invoke h (live a (by simp))
    have he (c) (hc : c ∈ xs) : a ≠ c := by rintro rfl;contradiction
    obtain ⟨t,e',ht⟩ := ih hu hxs (fun c hc =>
      (rest c (he c hc)).1.live h.fits (live c (List.mem_cons_of_mem _ hc)))
    refine ⟨t,.seq e e',⟨ht.core,stable.trans ht.stable,?_,?_,?_,?_⟩⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|hy
      · exact done.keep h.fits (ht.keeps _ ha)
      · exact ht.posts c hy
    · rw [ht.hit,flag,queue,queue,List.flatMap_cons]
      simp only [ne_eq,List.append_eq_nil_iff]
      tauto
    · intro c hc
      rw [List.mem_cons,not_or] at hc
      exact (rest c (Ne.symm hc.1)).trans (ht.keeps c hc.2)
    · intro x hx
      exact (ht.frame _ (fun c hc => hx _ (List.mem_cons_of_mem a hc))).trans
        (mem _ (hx _ (List.mem_cons_self ..)))

def banks : List Bank := [(false,false),(false,true),(true,false),(true,true)]

theorem active (g : Book E K r b) (m : Wave.Mark (V E r)) :
    queue g banks m = Wave.front (order g.left g.right g.labels) m := by
  rw [g.grouped]
  simp [queue,banks,listed,Wave.front,List.filter_append,List.append_assoc]

omit [DecidableEq E] in
theorem packets_sum (g : Book E K r b) :
    (banks.map g.count).sum = 2*(packets r b + packets g.labels.length b) := by
  simp [banks,count,g.group_size,extent]
  omega

theorem by_size (g : Book E K r b) (m : Wave.Mark (V E r)) (xs : List Bank) :
    price g xs m = (11*planes r+26)*(xs.map g.count).sum +
      22*xs.length + Front.Emit.unit b*(queue g xs m).length := by
  induction xs with
  | nil => simp [price,queue]
  | cons a xs ih =>
    rw [price,List.map_cons,List.sum_cons,←price,ih,List.map_cons,List.sum_cons,
      List.length_cons,queue,queue,List.flatMap_cons,List.length_append,Book.cost,Front.Emit.ticks]
    ring

theorem all_banks (a : Bank) : a ∈ banks := by
  rcases a with ⟨i,j⟩;cases i <;> cases j <;> decide

end WMI.GX.Net.Physical.Book.Select
