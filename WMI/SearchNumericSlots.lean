import WMI.SearchNumericResources
import WMI.PivotTwinDualLayout
import WMI.PivotTwinDriver

/-!
# Decoding dynamic source IDs in the actual two-bank representation

For a left caller the first lookup is the inverse label map (basis
slot). For a right caller it is the permanent-to-physical Step
permutation. Both therefore use the single-lookup variant of the
same machine. The parser reloads its own slot maps after the probe.
-/
namespace WMI.Search.Gather.Numeric
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.Packed WMI.PivotCache WMI.PivotCache.CrossBlock WMI.PivotCache.Seed
variable {E K F₀ F₁ : Type} [Field K] {b h q a p k w d n r m L H valid addr amount off fee : ℕ}
variable {g g' : ℕ} {η : ℝ} {enc : K ≃ Fin q} {P : Twin.Engines enc η g g'}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁}
variable {A : WMI.GX.Net.Priority.Stage c F₀ F₁}
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)}
variable {book : Twin.Book K r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}
variable {s t origin : State b} {side : Bool} {pass : ℕ → ℕ} {ys : List Packet} {f : Frozen}
variable {B : Panel b} {M : Meta} {vs : Seen} {C : Slots b} {v x : Node}
variable {inner : Cmd} {T : Warp} {U : Site} {before lo inv : ℕ}

def leftRows (book : Twin.Book K r n) :=
  QueryIDs.physical (book.layout false).labels id

def rightRows (Z : TwinDual.Layout r n) (v : Node) :=
  if hv : Parser.label v < cols r n then ((Z.data true).perm.symm ⟨Parser.label v,hv⟩).val else 0

def rows (book : Twin.Book K r n) (Z : TwinDual.Layout r n) (side : Bool) :=
  if side then rightRows Z else leftRows book

def pointer (Z : TwinDual.Layout r n) (side : Bool) :=
  if side then (Z.data true).map else SlotsInit.inv false r n

theorem left_read (aligned : Twin.Aligned π σ τ book A) (j : Fin r)
    (tag : v=.source false (A.p.tag (A.state.b₀ j))) :
    Parser.label v = ((book.layout false).labels (.inl j)).val ∧ leftRows book v=j.val := by
  have eq : Parser.label v = ((book.layout false).labels (.inl j)).val := by
    subst v
    change A.p.tag _=((book.layout false).basic j).val
    rw [aligned.left.basic,A.q.grid.left,aligned.tags]
  exact ⟨eq,QueryIDs.at_source _ id eq⟩

theorem right_read (aligned : Twin.Aligned π σ τ book A) (e : E)
    (tag : v=.source true (A.p.tag (.inl e))) :
    Parser.label v=(π (.inl e)).val ∧
    rightRows Z v=((Z.data true).perm.symm (π (.inl e))).val := by
  have eq : Parser.label v=(π (.inl e)).val := by subst v;exact aligned.tags _
  have lt := eq.trans_lt (π (.inl e)).isLt
  rw [rightRows,dite_eq_left lt,show (⟨Parser.label v,lt⟩ : Fin (cols r n))=π (.inl e)
      from Fin.ext eq]
  exact ⟨eq,rfl⟩

theorem slots (physical : TwinDual.Present P Z book s H hb)
    (aligned : Twin.Aligned π σ τ book A) (call : Stripe.Caller A side v)
    (low : TwinDual.stop Z q H ≤ h) :
    QueryIDs.Slot false s (pointer Z side) M.remap h v (rows book Z side v) := by
  have room := physical.room
  have mid := (room.bankOrder false).trans ((room.bankStop false).trans low)
  cases side
  · obtain ⟨j,tag⟩ := call
    obtain ⟨eq,value⟩ := left_read aligned j tag
    have space := (room.old.range false false).trans mid
    exact QueryIDs.basis (physical.one false).labels space
      (map:=id) ⟨fun _ hi => hi,fun _ _ => rfl⟩ j eq
  · obtain ⟨e,tag,_⟩ := call
    obtain ⟨eq,value⟩ := right_read (Z:=Z) aligned e tag
    have space := (room.mapHi true).trans mid
    have := (π (.inl e)).isLt
    refine ⟨?_,_,?_,rfl⟩
    · change (Z.data true).map+Parser.label v<h;omega
    · change s.mem (word b ((Z.data true).map+Parser.label v))=word b (rightRows Z v)
      rw [eq,value]
      exact (physical.one true).pos.inverse _

def degree (r n : ℕ) (side : Bool) := if side then cols r n else r

theorem bound (Z : TwinDual.Layout r n) (aligned : Twin.Aligned π σ τ book A)
    (call : Stripe.Caller A side v) :
    rows book Z side v<degree r n side := by
  cases side
  · obtain ⟨j,tag⟩ := call
    exact (left_read aligned j tag).2.trans_lt j.isLt
  · obtain ⟨e,tag,_⟩ := call
    exact (right_read (Z:=Z) aligned e tag).2.trans_lt (Fin.isLt _)

def chosen (Z : TwinDual.Layout r n) (aligned : Twin.Aligned π σ τ book A)
    (calls : ∀ v ∈ vs, Stripe.Caller A side v) (i : Fin vs.length) : Fin (degree r n side) :=
  ⟨rows book Z side (vs.get i),bound Z aligned (calls _ (List.getElem_mem i.isLt))⟩

theorem chosen_eq (Z : TwinDual.Layout r n) (aligned : Twin.Aligned π σ τ book A)
    (calls : ∀ v ∈ vs, Stripe.Caller A side v) (i : Fin vs.length) :
    rowID (rows book Z side) vs i.val=(chosen Z aligned calls i).val := by
  rw [rowID,dite_eq_left i.isLt];rfl

end WMI.Search.Gather.Numeric
