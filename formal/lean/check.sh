#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean --version

for f in Machine Driver Cost Bound Operational Corollary EndToEnd Static Prices Protocol Bridge Billing Chronology Completion Simulation Transfer Instantiation WordStore Tables Handlers Control Eliminate Output Main Coverage Probability Reduction Joint Views Coupled ProductLaw Adaptive Slots Digest BindingLog ChallengeLog RosterLog AdaptiveLayout Provenance Selection BatchSync Transaction WeightCut LocalCuts PolicyPrefix ReplayCuts LastCharge FreshCharge FirstRead DigestLocal BindingLocal ChallengeLocal WeightLocal ChronologyProof ScanRows ScanRelation ScanGap ScanFirst RowResidual SharePorts ShareTrace ScanPivot FinalCheck PriorUnique SessionSum AffineFold ChallengeOrigin WinningRead EquationRows LedgerEquations DispatchRows OriginalRows RosterAffine RosterSlope RosterGuard Registration EarlyRecords RosterKeys RosterOwner PriorOwner ActiveColumn Delivery FreshKey PriorCut SlopeCut ListCut ReadTiming ReplayCoverage TraceReduction Admissible Instance Domain Session OneMore Plain Oracle Lazy Reader Encoding Proth Scalars Pocklington Order P521 Trace Regression; do
  echo "Checking $f"
  lean -DwarningAsError=true -o "$f.olean" "$PWD/$f.lean"
done
