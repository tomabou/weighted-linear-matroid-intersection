import WMI
import Lean

/-!
Inspect the compiled declarations, including the private view of project modules.
Do not infer that a development milestone is the advertised theorem: the release
statement check is a separate step.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames, md in env.header.moduleData do
    if (`WMI).isPrefixOf m || (`OAI).isPrefixOf m then
      let mut thms := 0
      for ci in md.constants do
        if let .thmInfo _ := ci then thms := thms + 1
        if let .axiomInfo _ := ci then
          throwError "project axiom: {ci.name} in {m}"
        for a in ← collectAxioms ci.name do
          unless allowed.contains a do
            throwError "forbidden dependency: {ci.name} in {m} uses {a}"
      IO.println s!"WMI-AUDIT {m} {md.constants.size} {thms}"
