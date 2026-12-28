#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=".:$LEAN_PATH"
mkdir -p audits
lean --version
for module in Deletion IntegralPlane Reduction Rays Rows Charging Short Coprime Rectangle Survive Circles Balance Shell Trimming Estimates Mobius RadialSum Reciprocal Density Bridge PairsEstimate Disk Bracket Attain Slices RowDisk DiskProof BallProof BallDegree DegreeFour Checks; do
  lean -j3 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
m=Checks
t="Circle605.four_section Circle605.four_degree Circle605.four_even Circle605.four_unbounded GreatCircles.degree_four GreatCircles.erdos605 GreatCircles.simultaneous GreatCircles.vanishing GreatCircles.distance_iff GreatCircles.neighbour_count Circle605.ball_degree_n Circle605.cb_id Circle605.disk_discrepancy Circle605.ball_discrepancy Circle605.attain Circle605.rayinj"
leanexport "$m" -- $t Quot Quot.mk Quot.lift Quot.ind propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam > "audits/$m.ndjson"
leanchecker --silent --from-export "audits/$m.ndjson"
echo 'Lean kernel replay passed'
python3 -c 'import json,os,sys; print(json.dumps(dict(use_stdin=False,export_file_path=os.path.abspath(sys.argv[1]),permitted_axioms=["propext","Quot.sound","Classical.choice"],unpermitted_axiom_hard_error=True,num_threads=3,nat_extension=True,string_extension=True)))' "audits/$m.ndjson" > "audits/$m.json"
nanoda_bin "audits/$m.json"
echo 'Nanoda replay passed'
sha256sum "audits/$m.ndjson"
