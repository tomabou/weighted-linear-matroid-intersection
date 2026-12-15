import WMI.GXController

/-! A digit starts with a zero scan cutoff, and neither a successful path
nor a dual reprice changes that cutoff. It is consumed by the actual seed
register initializer, not silently assumed for arbitrary typed stages. -/
namespace WMI.GX.Net.Priority.Stage
open WMI.Search
variable {F E : Type} [Field F] [DecidableEq F] [DecidableEq E] [Fintype E]
  {r cap : ℕ} {A B : Matrix (Fin r) E F} {c : GX.Scale A B}
  {u z : Stage c E E} {es : List Event}

omit [Fintype E] in
theorem Commit.cut_eq (S : u.Commit z cap es) : z.q.cut=u.q.cut := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_⟩ := S
  exact hc

theorem Restart.cut_eq (S : u.Restart z cap es) : z.q.cut=u.q.cut := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_⟩ := S
  exact hc

end WMI.GX.Net.Priority.Stage

