import WMI.SearchBuildGenerate
import WMI.SearchTrialSheet

/-!
# Installing generated geometry in the real capped dispatcher

Neither the line count nor the schedule image is an input to Place.
The requirements are split between an immutable low directory/label
tape, a seed record, and the numerical/space facts for the fresh
arena. Directory addresses are for the selected cap.
-/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {shield' : Reg → Prop}
variable {G : Grid b}
variable {ss : List Seed} {caps : Budget} {J : Trials.Job} {origin : State b} {place : Cmd}

def Grid.tree (G : Grid b) (p : ℕ) := plan G G.height 0 p
def Grid.out (G : Grid b) (p : ℕ) := atEnd G p G.height+G.step
def Grid.fee (G : Grid b) := 102*span G.height+33

structure Installed (G : Grid b) (left right : Cmd) (s : State b)
    (pc p d : ℕ) (g : Frozen) (ss : List Seed) (caps : Budget) : Prop where
  src : Source G s d pc
  zero : G.cut 0=0
  ptr : s.reg 142=word b p
  count : s.reg 152=word b ss.length
  seeds : SeedRAM.Tape s p ss
  low : p+3*ss.length ≤ pc
  space : d+4*ss.length ≤ (G.tree d).start
  cap₀ : s.reg 90=word b (caps false)
  cap₁ : s.reg 91=word b (caps true)
  capFit : ∀ i, caps i < 2^b
  dest : (G.tree d).dst+2*(Nested.result (full g) (roots ss) caps).length ≤ (G.tree d).stop
  ordered : (G.tree d).start ≤ (G.tree d).stop
  fit : G.out d+2*(Nested.result (full g) (roots ss) caps).length < 2^b
  width : 30 < 2^b
  backing : ∀ t, Zone Trials.shield pc d s t →
    Valid (Dual.bus b left right Trials.shield) t d G.ranks caps (G.tree d) (full g) d (roots ss)

theorem install (data : Installed G left right s pc p d g ss caps) :
    let M := Dual.bus b left right Trials.shield
    ∃ t k, Exec generate s k t ∧ k ≤ G.fee ∧ Zone Trials.shield pc d s t ∧
      Start M (G.tree d) t pc G.ranks p d (G.out d) g ss caps := by
  intro M
  obtain ⟨t,k,go,le,ready⟩ := generate_exec data.src
  have bound := data.src.space
  have limit := data.src.limit
  have pos : d ≤ atEnd G d G.height := Nat.le_add_right _ _
  have hi : pc < 2^b := by omega
  have scriptEq : script M G.ranks (G.tree d) (full g) d=calls G G.height 0 d :=
    matches_script _ _ _ _ _ data.zero.symm
  have length := congrArg List.length scriptEq
  rw [calls_length] at length
  have z : Zone Trials.shield pc d s t :=
    ⟨fun _ hz => ready.memory _ (by omega),fun i hi _ => ready.pins _ (by omega)⟩
  have ending : (G.tree d).stop=G.out d := stop _ _ _ _
  refine ⟨_,_,go,le,z,⟨(ready.pins _ (by decide)).trans data.ptr,
    (ready.pins _ (by decide)).trans data.count,ready.root,
    seed_low data.seeds data.low hi (fun _ hz => z.mem _ (.inl hz)),data.low.trans (by omega),
    data.space,ready.ptr,by rw [length,ready.count],(ready.pins _ (by decide)).trans data.cap₀,
    (ready.pins _ (by decide)).trans data.cap₁,data.capFit,by rw [scriptEq];exact ready.data,
    ?_,by rwa [length],data.dest,data.ordered,ending.le,data.fit,data.width,data.backing t z⟩⟩
  rw [length,Grid.tree,dst]
  exact ready.last

def prepare (place : Cmd) := Cmd.seq place generate

def Place (place left right : Cmd) (J : Trials.Job) (origin : State b)
    (g : Frozen) (ss : List Seed) :=
  let M := Dual.bus b left right Trials.shield
  ∀ (h : ℕ), 0 < h → h ≤ J.r → ∀ s : State b, Live J origin s h →
    s.reg 90=word b (normal J.r J.n h false) →
    s.reg 91=word b (normal J.r J.n h true) →
    ∃ v k pc seeds d, ∃ G : Grid b, Exec place s k v ∧
      k+G.fee+charge M (G.tree d) g ss (normal J.r J.n h) ≤ J.clocks h ∧
      J.beginAt h ≤ pc ∧ Zone Trials.shield (J.beginAt h) pc s v ∧
      Installed G left right v pc seeds d g ss (normal J.r J.n h) ∧
      J.output h=G.out d ∧
      (h<J.r → J.output h+2*(Nested.result (Nested.full g)
        (Nested.roots ss) (normal J.r J.n h)).length ≤ boundary J h)

theorem setup (input : Place place left right J origin g ss) :
    Setup (prepare place) left right J origin g ss := by
  intro h pos le s live hl hr
  obtain ⟨v,k,pc,seeds,d,G,load,fee,base,zone,data,out,limit⟩ := input h pos le s live hl hr
  obtain ⟨t,cpu,go,cost,next,st⟩ := install data
  have high := data.src.space
  refine ⟨t,_,pc,G.ranks,seeds,d,G.tree d,.seq load go,?_,by omega,
    zone.seq next base (by omega),out.symm ▸ st,limit⟩
  omega

end WMI.Search.Build
