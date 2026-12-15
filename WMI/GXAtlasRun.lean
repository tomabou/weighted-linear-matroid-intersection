import WMI.GXAtlasParams

/-!
# The four interleaved coordinate sweeps

Each permanent tag corresponds to exactly one orientation-specific
physical slot. The separation proof is dynamic: even after an arbitrary
sequence of exchanges, later segments preserve every earlier entry.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Atlas
open WMI.RAM Rank
variable {b n p w r : ℕ} {s t : State b} {a : Bank} {F : Bool → ℕ}
variable {M : Bank → ℕ} {T : Bank → List ℕ}

def order : List Bank := [(false,false),(false,true),(true,false),(true,true)]
def schedule : List Bank → Cmd
  | [] => .skip
  | a :: as => .seq (segment a) (schedule as)
def run := schedule order
def amount (n r : ℕ) := 2*(fee r+fee n)

structure Layout (T : Bank → List ℕ) (p n r : ℕ) (F : Bool → ℕ) : Prop where
  nodup : ∀ a, (T a).Nodup
  len : ∀ a, (T a).length = extent n r a
  bound : ∀ a j, j ∈ T a → j < n+r
  apart : ∀ a c, a ≠ c → a.1 = c.1 → ∀ j ∈ T a, j ∉ T c
  below : ∀ a, forward F r a + (T a).length ≤ p

def Present (s : State b) (T : Bank → List ℕ) (r : ℕ) (F : Bool → ℕ) :=
  ∀ a, Words s (forward F r a) (T a)
def Filled (s : State b) (T : Bank → List ℕ) (p n w : ℕ) (M : Bank → ℕ) :=
  ∀ a, Painted s p n (M a) w a 0 (T a)

theorem Present.keep (h : Present s T r F) (grid : Layout T p n r F)
    (fit : p+8*(n+r) < 2^b) (fr : Frame s t p (8*(n+r))) : Present t T r F := by
  intro a
  have := grid.below a
  exact (h a).keep (by omega) (fun x _ hx => fr x (.inl (by omega)))

theorem Painted.keep {c : Bank} (h : Painted s p n (M a) w a 0 (T a))
    (grid : Layout T p n r F) (fit : p+8*(n+r) < 2^b)
    (fr : Except s t p c.1 (T c)) (ne : a ≠ c) :
    Painted t p n (M a) w a 0 (T a) := by
  constructor
  intro k j hj
  have jm := List.mem_of_getElem? hj
  exact fr.mark (h.entry k j hj) ((enough a p j _ (grid.bound a j jm)).trans_lt fit)
    (or_iff_not_imp_left.mpr (fun eq => grid.apart _ _ ne (not_not.mp eq).symm _ jm))

theorem schedule_exec (args : Args s p n r w F M) (grid : Layout T p n r F)
    (labels : Present s T r F) (fit : p+8*(n+r) < 2^b) (as : List Bank) :
    ∃ t k, Exec (schedule as) s k t ∧ k ≤ (as.map (fun a => fee (extent n r a))).sum ∧
      Args t p n r w F M ∧ Frame s t p (8*(n+r)) ∧
      ∀ a, (a ∈ as ∨ Painted s p n (M a) w a 0 (T a)) →
        Painted t p n (M a) w a 0 (T a) := by
  induction as generalizing s with
  | nil =>
    exact ⟨s,0,.skip,le_refl _,args,fun _ _ => rfl,fun _ h => h.resolve_left (by simp)⟩
  | cons a as ih =>
    obtain ⟨u,k,e,hk,args',pt,fr,full⟩ :=
      sweep args (labels a) (grid.nodup a) (grid.len a) (grid.bound a) (grid.below a) fit
    obtain ⟨t,l,et,hl,ready,ft,all⟩ := ih args' (labels.keep grid fit full)
    refine ⟨_,_,.seq e et,Nat.add_le_add hk hl,ready,
      fun j hj => (ft j hj).trans (full j hj),?_⟩
    intro c hc
    apply all
    by_cases eq : c=a
    · subst c;exact .inr pt
    · simp only [List.mem_cons,eq,false_or] at hc
      exact hc.imp_right (fun prior => prior.keep grid fit fr eq)

theorem all (args : Args s p n r w F M) (grid : Layout T p n r F)
    (labels : Present s T r F) (fit : p+8*(n+r) < 2^b) :
    ∃ t k, Exec run s k t ∧ k ≤ amount n r ∧ Args t p n r w F M ∧
      Frame s t p (8*(n+r)) ∧ Filled t T p n w M := by
  obtain ⟨t,k,e,hk,ready,fr,h⟩ := schedule_exec args grid labels fit order
  refine ⟨_,_,e,?_,ready,fr,fun a => h a (.inl ?_)⟩
  · change k ≤ fee r + (fee n + (fee r + (fee n+0))) at hk
    unfold amount;omega
  · rcases a with ⟨x,y⟩;cases x <;> cases y <;> decide

theorem saved {k : ℕ} (e : Exec run s k t) (j : Reg) (hj : edits j = false) :
    t.reg j = s.reg j := by
  have valid : check edits run = true := by simp [run,order,schedule,check,edits_ok]
  exact frame e valid j hj

end WMI.GX.Net.Physical.Book.Link.Build.Atlas
