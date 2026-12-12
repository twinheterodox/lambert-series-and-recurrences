#!/bin/sh
# Recreate both exports with the primitive declarations of Lean 4.36.0.
set -eu
lake build LambertAlgebraicSolution
lake build LambertAlgebraicChallenge
targets=$(python3 -c 'import json; print(*json.load(open("comparator.json"))["theorem_names"])')
export_module() {
    # The theorem names are space-separated Lean identifiers from comparator.json.
    lake env leanexport "$1" -- Quot Quot.mk Quot.lift Quot.ind $targets \
        propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow \
        Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor \
        Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce \
        Nat String String.mk Char optParam autoParam semiOutParam outParam
}
export_module LambertAlgebraicChallenge > .lake/challenge.ndjson
export_module LambertAlgebraicSolution > .lake/solution.ndjson
lake comparator --challenge-from-export .lake/challenge.ndjson \
    --solution-from-export .lake/solution.ndjson "$@"
