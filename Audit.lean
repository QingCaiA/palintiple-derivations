import Palintiples
import Lean

open Lean

-- All declarations owned by project modules are checked, including private
-- helpers, recursive definitions, compiler-generated auxiliaries and examples.
run_cmd do
  let env ← getEnv
  let mut names := #[]
  for (nm, _) in env.constants do
    if let some idx := env.getModuleIdxFor? nm then
      let mod := env.header.moduleNames[idx.toNat]!
      if (`Palintiples).isPrefixOf mod then names := names.push nm
  if names.isEmpty then throwError "No project declarations"
  let approved := #[`propext, `Classical.choice, `Quot.sound]
  let mut publicCount := 0
  for nm in names.qsort Name.lt do
    let deps ← collectAxioms nm
    for ax in deps do
      unless approved.contains ax do throwError "Unapproved dependency {ax} in {nm}"
    if let some (.thmInfo _) := env.find? nm then
      if (`Palintiples).isPrefixOf nm && !nm.isInternal then
        publicCount := publicCount + 1
        IO.println s!"{nm} : {deps}"
  if publicCount = 0 then throwError "No theorems"
  IO.println s!"PASS {names.size} project declarations checked. Listed {publicCount} visible theorem names."

#print axioms Palintiples.classification
#print axioms Palintiples.hoey
#print axioms Palintiples.rho_hoey
#print axioms Palintiples.first_residue
#print axioms Palintiples.unique_lift
#print axioms Palintiples.boundary
#print axioms Palintiples.padding_bound
#print axioms Palintiples.no_higher_derivation
#print axioms Palintiples.no_higher_reverse_derivation
#print axioms Palintiples.Cyclic.criterion
#print axioms Palintiples.Cyclic.bases
#print axioms Palintiples.Cyclic.allPositive
#print axioms Palintiples.Cyclic.unique
#print axioms Palintiples.Cyclic.leastBase
#print axioms Palintiples.Cyclic.indefinite
#print axioms Palintiples.holt_iff
#print axioms Palintiples.holt_one
#print axioms Palintiples.holt_three
#print axioms Palintiples.symmetric_exists
#print axioms Palintiples.corrected
#print axioms Palintiples.shifted_counterexamples
#print axioms Palintiples.binary_exists
#print axioms Palintiples.shifted_all_binary
#print axioms Palintiples.local_obstruction
#print axioms Palintiples.stronger_depth
#print axioms Palintiples.four_pairs_min
#print axioms Palintiples.involution_iff
#print axioms Palintiples.spectrum
#print axioms Palintiples.simultaneous
#print axioms Palintiples.universal_binary
