import QM
import Lean

/-!
Check every declaration owned by an imported QM module, including any whose
namespace differs from the name of its file. The transitive check also sees
axioms hidden behind opaque proofs in imported libraries. The tab-separated
output is consumed by scripts/verify.py.
-/

open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used := #[]
  let mut checked := 0
  let mut thms := 0
  for src in env.header.moduleNames, md in env.header.moduleData do
    unless (`QM).isPrefixOf src do continue
    for ci in md.constants do
      let n := ci.name
      if ci.isAxiom then
        throwError "Unexpected axiom defined by {src} at {n}"
      let axioms ← collectAxioms n
      for ax in axioms do
        unless allowed.contains ax do
          throwError "{src} declaration {n} depends on disallowed axiom {ax}"
        unless used.contains ax do used := used.push ax
      checked := checked + 1
      unless n.isInternal || isPrivateName n do
        let kind := if ci.isTheorem then "theorem" else "declaration"
        if ci.isTheorem then thms := thms + 1
        IO.println s!"QM-DECL\t{kind}\t{src}\t{n}"
  if thms == 0 then throwError "Audit found no public QM theorems"
  IO.println s!"QM-AUDIT\t{checked}\t{thms}\t{used.qsort Name.quickLt}"
