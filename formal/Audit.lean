import Knapsack
import Lean

#check UK.all_capacities
#print axioms UK.all_capacities
#print axioms UK.retention_test
#print axioms UK.compact
#print axioms UK.loop_exact
#print axioms UK.periodic

#check UK.all_triples
#print axioms UK.all_triples
#check UK.one_convolution
#print axioms UK.one_convolution
#check UK.triple_retention
#print axioms UK.triple_retention
#check UK.triangle_work
#print axioms UK.triangle_work
#check UK.probe_work
#print axioms UK.probe_work
#check UK.triple_scans
#print axioms UK.triple_scans
#check UK.Cpp.loop_iff
#print axioms UK.Cpp.loop_iff
#check UK.Cpp.Past.block
#print axioms UK.Cpp.Past.block
#check UK.Cpp.candidate_range
#print axioms UK.Cpp.candidate_range
#check UK.Cpp.forward_correct
#print axioms UK.Cpp.forward_correct

#print axioms UK.max_witness
#check UK.convolution_work
#print axioms UK.convolution_work
#print axioms UK.online_work

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  -- Reuse the visited set across roots, inspecting each dependency once.
  let mut state : CollectAxioms.State := {}
  for (n, info) in env.constants do
    if n.getRoot == `UK && info.isTheorem then
      let (_, next) := ((CollectAxioms.collect n).run env).run state
      state := next
      for dep in state.axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "Unexpected dependency {dep} in {n}"
      checked := checked + 1
  if checked == 0 then throwError "No UK theorems found"
  logInfo m!"Checked dependencies of {checked} UK declarations (including generated theorems)."
