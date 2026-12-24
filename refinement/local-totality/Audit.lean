import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Omitted
import InitialSegment
import FiniteFragment
import CountLog
import Xtab
import Words
import Reversed
import Capped

-- Discover every sibling module, so a forgotten import or a build
-- omission makes the audit fail. Check auxiliary theorems as well
-- as the named statements, including indirect axiom dependencies.
open Lean
run_cmd do
  let env ← getEnv
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  let entries ← System.FilePath.readDir "."
  let targets := entries.filterMap fun e =>
    if e.fileName.endsWith ".lean" && e.fileName != "Audit.lean" then
      some (Name.mkSimple (e.fileName.dropRight 5))
    else none
  for m in targets.qsort Name.quickLt do
    let some i := env.header.moduleNames.findIdx? (· == m) | throwError "missing module {m}"
    let mut n := 0
    for info in env.header.moduleData[i]!.constants do
      if let .axiomInfo _ := info then throwError "local axiom {info.name}"
      if let .thmInfo _ := info then
        for a in (← collectAxioms info.name) do
          unless permitted.contains a do
            throwError "{info.name} depends on {a}"
        n := n+1
    if n = 0 then throwError "no theorems in {m}"
    logInfo m!"{m} passes ({n} theorem declarations including auxiliary lemmas)"

-- Keep the named conclusions present and report their dependencies.
#print axioms Thinning.supply
#print axioms Standard.standardInstance
#print axioms Quotients.cut_iff
#print axioms Quotients.successorOnly
#print axioms Standard.quotientInstance
#print axioms Thinning.arithmetic
#print axioms Standard.oldInstance
#print axioms Standard.oldArithmetic
#print axioms Standard.oldNumerals
#print axioms Conventions.omegaOne
#print axioms InitialSegment.small_arg
#print axioms InitialSegment.large_arg
#print axioms InitialSegment.outside
#print axioms InitialSegment.counterexample
#print axioms MissingValue.obstruction
#print axioms MissingValue.second_all
#print axioms Fragment.separate
#print axioms CountLog.bounded
#print axioms Xtab.combine
#print axioms Xtab.writeNumeral
#print axioms Xtab.accumulate
#print axioms ProofCodes.bound
#print axioms ProofCodes.internalMP
#print axioms ProofCodes.internalCheck
#print axioms ProofCodes.diagonal
#print axioms Guarded.substitution
#print axioms Guarded.intendedModel
#print axioms Guarded.exceptionModel
#print axioms Guarded.shortOnly
#print axioms Guarded.differs
#print axioms Guarded.second_all
#print axioms FixedBasis.fits
#print axioms FixedBasis.clear
#print axioms Reported.bit_iff
#print axioms Reported.top
#print axioms Reported.survives
#print axioms Reported.width
#print axioms Reported.noOutput
#print axioms Reported.second_all
#print axioms Words.explicitIndex
#print axioms Words.offset
#print axioms Words.sample
#print axioms Words.countMask
#print axioms Words.positive
#print axioms FixedBasis.descent
#print axioms FixedBasis.expose
#print axioms FixedBasis.uniform
#print axioms FixedBasis.eventual
#print axioms FixedBasis.alternative
#print axioms Capped.Data.localTotal
#print axioms Capped.trueSafe
#print axioms Capped.intended
#print axioms Reversed.exact
#print axioms Reversed.greatest
#print axioms Reversed.separate
#print axioms Capped.Data.extendedLocal
#print axioms Capped.Data.successor
#print axioms Capped.Data.strictLocal
#print axioms Capped.strictIntended
#print axioms Iterated.initialLevel
#print axioms Iterated.general
#print axioms Iterated.onQuotients
#print axioms Iterated.bothLevels
#print axioms Iterated.equation85
#print axioms Iterated.closedArithmetic
#print axioms Iterated.allNumerals
#print axioms Elementary.Data.Rules.elementary
#print axioms Elementary.Data.Rules.product
#print axioms Elementary.Quo.identify
#print axioms Elementary.Quo.localOn
#print axioms Elementary.Quo.unrestricted
#print axioms Elementary.Numbers.instanceCheck
#print axioms Elementary.Numbers.full
#print axioms Omitted.Columns.omitted
#print axioms Omitted.Columns.interval
#print axioms Omitted.Interpretation.separation
#print axioms Omitted.Interpretation.startEq
