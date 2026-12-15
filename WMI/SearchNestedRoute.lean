import WMI.SearchNestedPanel

/-! # Routing either child without passing a speculative result length -/
namespace WMI.Search.Nested.Dispatch
open WMI.RAM WMI.Search.Cut WMI.Search.Splice WMI.Search.Cross WMI.Search.RouteRAM
variable {f : Frozen} {top : ℕ} {xs : List Token} {ys zs : List Packet} {caps : Budget}
variable {b i j k l p q d a e c h n m pc : ℕ} {s t u : State b} {load : Cmd}

variable {shield : Reg → Prop} {x : Line} {ls rs : List Line} {P Q : State b → Prop}

variable {w y z : ℕ} {origin : State b}

variable {rows : Bool}

def Routed (p a d : ℕ) (f : Frozen) (ls : List Line)
    (q j : ℕ) (rows : Bool) :=
  [projectLine p a f.cut d] ++ (ls++[joinLine rows p q j])

def routeFee (xs : List Token) (ys : List Packet) (j : ℕ) :=
  29*xs.length+36+(j+(81*xs.length+36*ys.length+41))

structure RouteFit (f : Frozen) (origin : State b) (base rankTable : ℕ)
    (p d h j q e : ℕ) (xs : List Token) (caps : Budget) : Prop where
  ranks : ∀ x ∈ xs, Pull.Item origin rankTable base f.rank x
  small : f.cut < 2^b
  source : p+2*xs.length ≤ d
  front : d+2*(2*xs.length+1) ≤ h
  middle : h ≤ j
  rear : q+2*(result f (calls f xs) caps).length ≤ j
  merge : j+2*(2*xs.length+(result f (calls f xs) caps).length) ≤ e
  fit : e < 2^b

def Body (load : Cmd) (shield : Reg → Prop) (origin : State b) (base p d q e : ℕ)
    (xs : List Token) (caps : Budget) (ls : List Line) (j : ℕ) (ys : List Packet) :=
  ∀ s, Zone shield base d origin s → Tokens p xs s →
    Proc load shield caps d e ls j s (Packets q caps ys)

theorem routed (bounds : RouteFit f origin h a p d i j q e xs caps)
    (before : h ≤ d)
    (child : Body load shield origin h d i q j (calls f xs) caps
      ls k (result f (calls f xs) caps))
    (merge : ∃ out, Weave rows 0 xs (result f (calls f xs) caps) out ∧
      clip Packet.cost caps out = ys) :
    Body load shield origin h p d j e xs caps (Routed p a d f ls q j rows)
      (routeFee xs (result f (calls f xs) caps) k) ys := by
  intro s old ready
  obtain ⟨out,rel,eq⟩ := merge
  obtain ⟨keys,small,src,front,mid,rear,final,fit⟩ := bounds
  have rank : ∀ x ∈ xs, Pull.Item s a d f.rank x :=
    fun _ hx => (keys _ hx).frame (by omega) before (fun z hz => old.mem z (.inl hz))
  refine (project (load:=load) (shield:=shield) (caps:=caps) ready rank small src front
    (by omega)).seq (by omega) (by omega) (by omega) ?_
  intro t fr pr
  have now := old.seq fr before (by omega)
  refine (child t now pr).seq mid (by omega) (by omega) ?_
  intro u later run
  have original := (fr.seq later (by omega) mid).old ready.1
    (by rw [words_length];omega) (by omega)
  exact meld original run.1 (by omega) rear final fit rel eq

structure Bus (b : ℕ) (α : Type) where
  line : α → ℕ → ℕ → Line
  fee : α → List Packet → ℕ
  required : State b → ℕ → α → ℕ → ℕ → ℕ → ℕ → Frozen → List Packet → Prop

structure Sound {α : Type} (M : Bus b α) (load : Cmd) (shield : Reg → Prop) : Prop where
  fire : ∀ {origin t : State b} {base p u w v : ℕ} {caps : Budget} {B : α} {f : Frozen}
    {ys : List Packet}, M.required origin base B p u w v f ys →
    Zone shield base u origin t → Atom.Prepared t p ys →
    Proc load shield caps u v [M.line B p w] (M.fee B ys) t
      (Tokens w (firstRows f.dag.columns f.dag.support [] ys))

def single (b : ℕ) (load : Cmd) (shield : Reg → Prop) : Bus b (Panel b) where
  line := Panel.line
  fee := Panel.fee
  required := fun origin h B p a d e f ys =>
    B.slots.cols=f.dag.columns ∧ Splice.command.span < 2^b ∧
      a ≤ B.mask ∧ d+2*(ys.length+B.slots.k*b) ≤ e ∧
      Loader load shield origin h B p a d e ys f.dag.support

theorem single_sound (b : ℕ) (load : Cmd) (shield : Reg → Prop) :
    Sound (single b load shield) (.seq load Splice.command) shield := by
  refine ⟨?_⟩
  intro origin t base p u w v caps B f ys ok ready written
  exact panel ready written ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2

end WMI.Search.Nested.Dispatch
