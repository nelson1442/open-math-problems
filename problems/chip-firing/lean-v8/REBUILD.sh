set -eu
cd "$(dirname "$0")"
lean --version | grep -F "version 4.19.0"
export LEAN_PATH="$PWD"
shasum -a 256 -c SOURCES.sha256
for f in PaidGapLocal PaidGapTransfers PaidLineage PaidTerminal PaidBudget PaidProfile PaidScan PaidWave PaidUpper PaidPhysical PaidPass PaidHistory PaidMass PaidClock PaidSwitch PaidNormalize PaidSlice PaidMoves PaidShape PaidGeometry PaidDeck PaidReduction PaidChain PaidArm PaidSlots PaidRecords PaidArmReduction PaidEnvelope PaidTilt PaidCurve PaidCapacity PaidPlateau PaidFlux PaidBirth PaidRays PaidFront PaidIncoming PaidWall PaidRoof PaidShadow PaidDyad PaidConvex PaidFence PaidErase PaidSingle PaidCharge PaidFill PaidDry PaidEven PaidStrict PaidSpan PaidTransport PaidEdge PaidAbove PaidLower PaidMix PaidOrdered PaidCrown PaidSpark PaidBirthplace PaidOrigin PaidDoor PaidException PaidConflict PaidThreat PaidSide PaidRibbon PaidLevel PaidLatched PaidWings PaidCloak PaidBrace PaidDuet PaidOpening PaidField PaidGlide PaidInterior PaidTwins PaidPole PaidHub PaidDivider PaidShield PaidPriority PaidCross PaidTheorem PaidHalt PaidStack PaidPeak PaidSharp; do
  lean -j2 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
