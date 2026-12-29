import Knapsack
import Lean

#check UK.all_capacities
#print axioms UK.all_capacities
#print axioms UK.retention_test
#print axioms UK.compact
#print axioms UK.loop_exact
#print axioms UK.periodic

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  for (n, info) in env.constants do
    if n.getRoot == `UK && info.isTheorem then
      let deps ← collectAxioms n
      for dep in deps do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "Unexpected dependency {dep} in {n}"
      checked := checked + 1
  if checked == 0 then throwError "No UK theorems found"
  logInfo m!"Checked dependencies of {checked} UK declarations (including generated theorems)."
