import WMI.SearchNestedRoute

/-!
# Arbitrary-depth static cut schedules

Only the tree and workspace anchors affect the instruction image.
The resource expression follows the two actual child calls, including
their private caps. No recursion on a supplied trace occurs at runtime.
-/
namespace WMI.Search.Nested.Dispatch
open WMI.RAM WMI.Search.Cut WMI.Search.Splice WMI.Search.Cross WMI.Search.RouteRAM
variable {f : Frozen} {top : ℕ} {xs : List Token} {ys zs : List Packet} {caps : Budget}
variable {b i j k l p q d a e c h n m pc : ℕ} {s t u : State b} {load : Cmd}

variable {shield : Reg → Prop} {x : Line} {ls rs : List Line} {P Q : State b → Prop}

variable {w y z : ℕ} {origin : State b}

variable {α : Type} {M : Bus b α}

inductive Plan (α : Type) where
 | leaf (J : Atom.Job) (dst stop : ℕ)
 | node (k start : ℕ) (hi : Plan α) (u : ℕ) (panel : α) (w v : ℕ)
    (lo : Plan α) (stop : ℕ)

def Plan.start : Plan α → ℕ
 | .leaf J .. => J.z
 | .node _ a .. => a

def Plan.stop : Plan α → ℕ
 | .leaf _ _ e | .node _ _ _ _ _ _ _ _ e => e

def Plan.dst : Plan α → ℕ
 | .leaf _ d _ => d
 | .node _ _ _ _ _ _ _ lo _ => lo.stop

def Plan.shape : Plan α → Recursive.Splits
 | .leaf .. => .leaf
 | .node k _ hi _ _ _ _ lo _ => .node k hi.shape lo.shape

def script (M : Bus b α) (a : ℕ) : Plan α → Frozen → ℕ → List Line
 | .leaf J d _,_,p => [leafLine p d J]
 | .node k r hi _ B w v lo _,f,p =>
    let g := high f k
    Routed p a r g (script M a hi g r) hi.dst hi.stop false ++
      ([M.line B hi.stop w] ++
        Routed w a v f (script M a lo f v) lo.dst lo.stop true)

/-- Exact static item count: five internal operations plus one leaf
for each of the cuts+1 leaves of the binary tree. -/
theorem script_length (M : Bus b α) (a : ℕ) (T : Plan α) (f : Frozen) (p : ℕ) :
    (script M a T f p).length = 6*Geometry.cuts T.shape+1 := by
  induction T generalizing f p with
  | leaf => rfl
  | node k r hi u B w v lo e hu hl =>
    simp only [script,Routed,List.length_append,List.length_singleton,hu,hl,Plan.shape,Geometry.cuts]
    omega

def price (M : Bus b α) (caps : Budget) : Plan α → Frozen → List Token → ℕ
 | .leaf ..,_,xs => 234*xs.length+47
 | .node k _ hi _ B _ _ lo _,f,xs =>
    let g := high f k
    let ys := result g xs caps
    let zs := crossings f k ys
    routeFee xs (result g (calls g xs) caps) (price M caps hi g (calls g xs)) +
      (M.fee B ys +
       routeFee zs (result f (calls f zs) caps) (price M caps lo f (calls f zs)))

structure LeafFit (f : Frozen) (origin : State b) (base p : ℕ) (xs : List Token)
    (J : Atom.Job) (d e : ℕ) : Prop where
  atom : ∃ top, Atom.Silent f top ∧ ∀ x ∈ xs, Atom.Limited f top x
  headers : ∀ x ∈ xs, Atom.Entry J origin (Atom.highMode f) x
  labels : J.a+32*J.n ≤ base
  old : p+2*xs.length ≤ J.z
  gap : J.z+8*J.n ≤ d
  space : d+10*xs.length ≤ e
  fit : e < 2^b

def Valid (M : Bus b α) (origin : State b) (h a : ℕ) (caps : Budget) :
    Plan α → Frozen → ℕ → List Token → Prop
 | .leaf J d e,f,p,xs => LeafFit f origin h p xs J d e
 | .node k r hi u B w v lo e,f,p,xs =>
    let g := high f k
    let ys := result g xs caps
    let zs := crossings f k ys
    f.cut ≤ k ∧ u ≤ v ∧
    RouteFit g origin h a p r hi.start hi.stop hi.dst u xs caps ∧
    Valid M origin h a caps hi g r (calls g xs) ∧
    M.required origin h B hi.stop u w v g ys ∧
    RouteFit f origin h a w v lo.start lo.stop lo.dst e zs caps ∧
    Valid M origin h a caps lo f v (calls f zs)

theorem from_leaf {J : Atom.Job} (facts : LeafFit f origin h p xs J d e)
    (before : h ≤ J.z) :
    Body load shield origin h p J.z d e xs caps [leafLine p d J] (234*xs.length+47)
      (result f xs caps) := by
  intro s fr input
  obtain ⟨⟨top,quiet,safe⟩,entries,db,old,gap,space,fit⟩ := facts
  exact leaf input quiet safe (fun x hx => (entries x hx).low db (by omega)
    (fun z hz => fr.mem z (.inl hz))) (by omega) old gap space fit

theorem valid_body {T : Plan α} (sound : Sound M load shield)
    (valid : Valid M origin h a caps T f p xs) (ord : Ordered f)
    (fresh : ∀ x ∈ xs, Fresh x) (before : h ≤ T.start) :
    Body load shield origin h p T.start T.dst T.stop xs caps
      (script M a T f p) (price M caps T f xs) (result f xs caps) := by
  induction T generalizing f p xs with
  | leaf J d e => exact from_leaf valid before
  | node k r hi u B w v lo e hu hl =>
    obtain ⟨le,crossGap,upperFit,upper,needed,lowerFit,lower⟩ := valid
    change h ≤ r at before
    have highSize := upperFit.front
    have highEnd := upperFit.middle
    have highRoom := upperFit.merge
    have highFit := upperFit.fit
    have lowSize := lowerFit.front
    have lowEnd := lowerFit.middle
    have lowRoom := lowerFit.merge
    have lowFit := lowerFit.fit
    obtain ⟨one,two⟩ := two_children ord le fresh caps
    have first := routed upperFit before
      (hu upper (ord.high_order k) (fresh_pull _ _ _ _) (by omega)) one
    have last := routed lowerFit (by omega)
      (hl lower ord (fresh_pull _ _ _ _) (by omega)) two
    simp only [Plan.stop,Plan.dst,Plan.start,script,price]
    intro s fr initial
    refine (first s fr initial).seq (by omega) (by omega) (by omega) ?_
    intro t pre ready
    have all := fr.seq pre before (by omega)
    refine (sound.fire (caps:=caps) needed all ready.1).seq crossGap (by omega) highFit ?_
    intro y post written
    exact last y (all.seq post (by omega) crossGap) written

end WMI.Search.Nested.Dispatch

