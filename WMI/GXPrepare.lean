import WMI.GXPending

/-!
# Constructing the runtime state for a packet restart

Both the initial distance image and the four open bitmaps are built
from scratch. Input memory may contain arbitrary values in these
regions. The only long-lived input tables are the static deck and
its index in logical key order.
-/
namespace WMI.GX.Net.Physical.Book.Link
open WMI.RAM WMI.GX.Bits WMI.GX.Dist Lane Lane.Stream

variable {E K : Type} {r b p : ℕ} {g : Book E K r b} {s t z : State b}
variable {a : Bank} {xs : List Bank}

def Registers (s t : State b) :=
  ∀ j : Reg, j.val < 63 ∨ 69 < j.val ∧ j.val < 110 ∨ 121 < j.val → t.reg j = s.reg j

theorem Registers.trans (h : Registers s t) (k : Registers t z) : Registers s z :=
  fun _ hj => (k _ hj).trans (h _ hj)

theorem Registers.stable (h : Registers s t) : Dispatch.Stable s t :=
  fun _ hj => h _ (by unfold Dispatch.Safe at hj;omega)

theorem Registers.kept (h : Registers s t) : Dispatch.Kept s t :=
  fun _ hj => h _ (by unfold Dispatch.Fixed at hj;omega)

theorem Registers.controls (h : Registers s t) : WMI.PivotCache.Bank.Controls s t := by
  intro j hj
  apply h
  simp only [WMI.PivotCache.Bank.Control,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Init.saved {n : ℕ} (e : Exec Init.code s n t) : Registers s t := by
  intro j hj
  have ne (u : Reg) (hu : 63 ≤ u.val ∧ u.val ≤ 69 ∨ 110 ≤ u.val ∧ u.val ≤ 121) :
      j ≠ u := by rintro rfl;omega
  apply WMI.Packed.Rows.saved e
  have h := Index.untouched j (by omega)
  simp [WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,block,Init.code,Init.setup,
    Init.loop,Init.row,h,ne 63 (by decide),ne 64 (by decide),ne 65 (by decide),
    ne 66 (by decide),ne 67 (by decide),ne 68 (by decide),ne 69 (by decide),
    ne 110 (by decide),ne 111 (by decide),ne 113 (by decide),ne 114 (by decide)]

theorem Pending.Header.keep (h : Pending.Header g s) (fr : Registers s t) : Pending.Header g t :=
  ⟨h.fits,Dispatch.header h.ports fr.stable,(fr 102 (by decide)).trans h.rank,
    (fr 140 (by decide)).trans h.size⟩

def pending (xs : List Bank) := xs.foldr (fun a c => Cmd.seq (Pending.one a) c) Cmd.skip

theorem activate (h : Pending.Header g s) (nd : xs.Nodup) :
    ∃ t, Exec (pending xs) s (10*(xs.map g.count).sum + 6*xs.length) t ∧
      Registers s t ∧ (∀ a ∈ xs, g.Live a t ∅) ∧
      ∀ x, (∀ a ∈ xs, ¬g.memory a x) → t.mem x = s.mem x := by
  induction xs generalizing s with
  | nil => exact ⟨s,.skip,fun _ _ => rfl,by simp,fun _ _ => rfl⟩
  | cons a xs ih =>
    obtain ⟨ha,hxs⟩ := List.nodup_cons.mp nd
    obtain ⟨u,e,live,rk,write⟩ := Pending.bank h a
    have fr : Registers s u := fun j hj => rk _ (by omega)
    obtain ⟨t,et,fr',live',write'⟩ := ih (h.keep fr) hxs
    refine ⟨t,?_,fr.trans fr',?_,?_⟩
    · rw [List.map_cons,List.sum_cons,List.length_cons,
        show 10*(g.count a+(xs.map g.count).sum)+6*(xs.length+1) =
          (10*g.count a+6)+(10*(xs.map g.count).sum+6*xs.length) by omega]
      exact .seq e et
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · apply Select.Same.live _ h.fits live
        intro x hx
        apply write'
        intro d hd
        have hn : c ≠ d := by rintro rfl;contradiction
        have := g.apart hn
        unfold memory at *
        omega
      · exact live' c hc
    · intro x hx
      exact (write' _ (fun c hc => hx c (List.mem_cons_of_mem _ hc))).trans
        (write _ (hx _ (List.mem_cons_self ..)))

def code := Cmd.seq Init.code (pending Select.banks)
def ticks (n r b k : ℕ) :=
  8+Init.ticks k r + (10*(2*(packets r b + packets n b))+24)

variable [Field K] [DecidableEq E] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {q : c.At} {X Y : Labels E r} {vs : List (V E r)}

structure Start (g : Book E K r b) (q : c.At) (X Y : Labels E r) (s : State b)
    (p : ℕ) (vs : List (V E r)) : Prop where
  header : Pending.Header g s
  deck : Dispatch.Deck g q X Y s
  bound : 29*r+5 < 2^b
  coords : s.reg 227 = word b p
  size : s.reg 231 = word b vs.length
  layout : p+4*vs.length ≤ g.space.base
  slots : Slots g q s p vs
  cover : ∀ v, v ∈ vs

theorem setup (h : Start g q X Y s p vs) :
    ∃ t, Exec code s (ticks g.labels.length r b vs.length) t ∧ Registers s t ∧
      Dispatch.Outer g s t ∧ Dispatch.Prepared g q X Y t := by
  have hs : g.space.base < 2^b := (Nat.le_add_right _ _).trans_lt g.space.capacity
  have fit := h.layout.trans_lt hs
  have start := Init.begin_loop h.header.rank h.bound h.header.ports.big h.header.ports.width
    h.coords h.size fit
  obtain ⟨u,e,_,st,rep⟩ := Init.sweep start (h.slots.agree (t:=execute Init.setup s) rfl) h.layout
  have ex : Exec Init.code s (8+Init.ticks vs.length r) u :=
    .seq (block_exec _ _) e
  have sf := Init.saved ex
  have same : g.Still s u := (Still.of_mem (s:=s) (t:=execute Init.setup s) rfl).trans st
  have img : Mate.Image g.directory u (Net.initial q) := fun v => rep.1 _ (h.cover v)
  have deck := h.deck.keep sf.stable same
  obtain ⟨t,et,fr,live,mem⟩ := activate (h.header.keep sf) (by decide : Select.banks.Nodup)
  have early : Dispatch.Before g u t := by
    intro x hx
    apply mem
    intro a _
    have := g.work_lower a
    unfold memory
    omega
  have regs := sf.trans fr
  have header := h.header.keep regs
  refine ⟨t,?_,regs,?_,⟨h.header.fits,header.ports,Dispatch.keepDeck deck early fr.kept,
    header.rank,h.bound,distance_frame img early,fun a => live a (Select.all_banks _)⟩⟩
  · rw [Select.packets_sum,show Select.banks.length=4 from rfl] at et
    exact .seq ex et
  · intro x hx
    have hi : g.time ≤ g.limit := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    have lo := Dispatch.base_low g
    rw [mem _ ?_,same _ (hx.imp id (fun h => .inl (hi.trans h)))]
    intro a _
    have := g.top a
    have := g.work_lower a
    unfold memory
    omega

end WMI.GX.Net.Physical.Book.Link
