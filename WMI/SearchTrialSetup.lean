import WMI.SearchTrialLoop

/-!
# From the two numerical backends to physical retries

The setup writes the geometry, frozen tables and dynamic control pins;
it does not receive events and is independent of successful termination.
The actual cap register selects the workspace.
-/
namespace WMI.Search.Trials
open WMI.RAM WMI.Search.Cut WMI.Search.Nested.Dispatch
variable {b r n h i f a d p q x y z j k l : ℕ} {s t u : State b}
variable {g : Frozen} {ss : List Seed} {run : Cmd} {origin : State b}
variable {J : Job} {ts : List Tick}
variable {setup left right : Cmd}

def machine (setup left right : Cmd) :=
  Cmd.seq setup (Nested.Dispatch.code (Dual.command left right))

def Setup (setup left right : Cmd) (J : Job) (origin : State b) (g : Frozen) (ss : List Seed) :=
  let M := Dual.bus b left right shield
  ∀ (h : ℕ), 0 < h → h ≤ J.r → ∀ s : State b, Live J origin s h →
    s.reg 90=word b (normal J.r J.n h false) →
    s.reg 91=word b (normal J.r J.n h true) →
    ∃ v k pc rankTable seeds d T, Exec setup s k v ∧
      k+charge M T g ss (normal J.r J.n h) ≤ J.clocks h ∧
      J.beginAt h ≤ d ∧ Zone shield (J.beginAt h) d s v ∧
      Start M T v pc rankTable seeds d (J.output h) g ss (normal J.r J.n h) ∧
      (h<J.r → J.output h+2*(Nested.result (Nested.full g)
        (Nested.roots ss) (normal J.r J.n h)).length ≤ boundary J h)

theorem trial (ord : Nested.Ordered g) (seeds : Nested.Correct g ss)
    (st : Setup setup left right J origin g ss) :
    Trial (machine setup left right) J origin g ss := by
  intro h pos le s live hl hr
  obtain ⟨v,k,pc,a,p,d,T,go,fee,low,fr,boot,last⟩ := st h pos le s live hl hr
  obtain ⟨t,i,path,cost,done,z⟩ := Nested.Dispatch.exec
    (Dual.sound b left right shield (by unfold shield;decide)) ord seeds boot
  have pass (j : Reg) (hi : 92 ≤ j.val) (ok : shield j) : t.reg j=s.reg j := by
    have ne : j ≠ 162 ∧ j ≠ 164 := by
      constructor <;> rintro rfl <;> revert ok <;> unfold shield <;> decide
    exact (z.keep j hi ⟨ok,ne⟩).trans (fr.keep j hi ok)
  refine ⟨t,_,.seq go path,by omega,done,pass _ (by decide) (by unfold shield;decide),
    pass _ (by decide) (by unfold shield;decide),pass _ (by decide) (by unfold shield;decide),
    fun z' hz => (z.mem _ (.inl (by omega))).trans (fr.mem _ (.inl hz)),?_⟩
  intro small
  have h₁ := last small
  have h₂ := boot.endAt
  have h₃ := boot.ordered
  have h₄ := boot.space
  exact ⟨fun z' hz => (z.mem _ (by omega)).trans (fr.mem _ (by omega)),
    fun j hj ok => pass _ hj ok.1⟩

end WMI.Search.Trials
