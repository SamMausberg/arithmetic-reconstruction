#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
export OPENBLAS_NUM_THREADS=1 PYTHONHASHSEED=0 PYTHONUTF8=1
run() {
    local script="$1" reference="$2"
    python3 "$script" "${@:3}" > "$out/result"
    diff -u "$reference" "$out/result"
    echo "Passed $script"
}
run 01/audit.py 01/audit.txt
run 01/cover.py 01/cover.csv
run 01/exhaust.py 01/exhaust.csv
run 02/test_axioms.py 02/results.txt
{ python3 03/direct.py; python3 03/recover.py; } > "$out/result"
diff -u 03/results.txt "$out/result"
echo "Passed 03/direct.py and 03/recover.py"
"${CXX:-c++}" -std=c++17 -O3 04/rings.cpp -o "$out/rings"
"$out/rings" > "$out/depths"
diff -u 04/depths.txt "$out/depths"
run 04/decode.py 04/results.txt < "$out/depths"
run 05/planes.py 05/results.txt
run 08/octics.py 08/enumeration.txt "$out/witnesses.json"
diff -u 08/witnesses.json "$out/witnesses.json"
run 08/table.py 08/octic-table.txt
run 08/verify.py 08/verified.txt

run 10/cubics.py 10/cubics.txt
run 10/lattices.py 10/lattices.txt
run 10/prime.py 10/prime.txt
run 10/plane.py 10/plane.txt
run 12/incidence.py 12/results.txt
run 13/shear.py 13/results.txt
run 14/units.py 14/results.txt
run 15/conic.py 15/results.txt
run 15/interpolate.py 15/ring.txt
run 16/strata.py 16/results.txt
run 18/ranks.py 18/ranks.txt
bash 18/replay.sh
run revision.py revision.txt
run 16/intersections.py 16/intersections.txt
run 16/conics.py 16/conics.txt
run short_proofs.py short_proofs.txt
run 04/jumps.py 04/jumps.txt
run 15/socle.py 15/socle.txt
run 08/odd_index.py 08/odd_index.txt
run 18/socle_points.py 18/socle.txt
run 19/products.py 19/products.txt
run 19/graphs.py 19/graphs.txt

run 16/surface.py 16/surface.txt
run 19/all_pairs.py 19/all_pairs.txt
run 19/weights.py 19/weights.txt
run reconstruction_depth.py reconstruction_depth.txt
run dimension_bound.py dimension_bound.txt
run 19/paired_check.py 19/paired_check.txt
run 08/signed_lifts.py 08/signed_lifts.txt
run 19/paired_three.py 19/paired_three.txt
run precision.py precision.txt
run sign_codes.py sign_codes.txt
run layers.py layers.txt
run composition.py composition.txt
run cutoff.py cutoff.txt
run centres.py centres.txt
run horn.py horn.txt

run tree.py tree.txt
run incidences.py incidences.txt
run breuil.py breuil.txt
run fixed.py fixed.txt
run equality8.py equality8.txt
run incidence8.py incidence8.txt
run frobenius8.py frobenius8.txt
run central8.py central8.txt
run orbits8.py orbits8.txt
if command -v c++ >/dev/null 2>&1; then
    c++ -std=c++17 -O3 ranktwo8.cpp -o "$out/ranktwo8"
    "$out/ranktwo8" > "$out/result"
    diff -u ranktwo8.txt "$out/result"
    echo 'Passed ranktwo8.cpp'
else
    echo 'Skipped the optional ranktwo8.cpp check (C++17 compiler unavailable).'
fi
run obs9.py obs9.txt
run defect9.py defect9.txt
run circuits9.py circuits9.txt
run blocks9.py blocks9.txt
run profile9.py profile9.txt
run flat10chain.py flat10chain.txt
run diagrams10.py diagrams10.txt
run diagrams10-logic.py diagrams10-logic.txt
run appendices10cutoff.py appendices10cutoff.txt
run logic10.py logic10.txt
run polarization10.py polarization10.txt
run metric11.py metric11.txt
run octic_index.py octic_index.txt
run ten11.py ten11.txt
run octic_factors.py octic_factors.txt
run metric_delete.py metric_delete.txt
run marked_count.py marked_count.txt
run selector.py selector.txt
run pair12.py pair12.txt
run graphs12.py graphs12.txt
run loss12.py loss12.txt
run visibility12.py visibility12.txt
run axioms13.py axioms13.txt
run axioms13gap.py axioms13gap.txt
run joint13.py joint13.txt
run statistics13.py statistics13.txt
run random13.py random13.txt
run ranks13.py ranks13.txt
run paths13.py paths13.txt
run access14/verify.py access14/results.txt
run changes14/verify.py changes14/results.txt
run defects14/verify.py defects14/results.txt
run frontier14/verify.py frontier14/results.txt
run repetitions14/verify.py repetitions14/results.txt
run prices14/verify.py prices14/results.txt
run repetitions14/dense.py repetitions14/dense.txt
run repetitions14/padding.py repetitions14/padding.txt
run foundations15/quotients.py foundations15/quotients.txt
run foundations15/weighted.py foundations15/weighted.txt
run foundations15/merge.py foundations15/merge.txt
if command -v c++ >/dev/null 2>&1; then
    c++ -std=c++17 -O3 foundations15/flats.cpp -o "$out/flats"
    "$out/flats" > "$out/result"
    diff -u foundations15/flats.txt "$out/result"
    echo 'Passed foundations15/flats.cpp'
else
    echo 'Skipped the optional foundations15/flats.cpp check (C++17 compiler unavailable).'
fi
run identifications16/adaptive16.py identifications16/adaptive16.txt
run identifications16/count16.py identifications16/count16.txt
run identifications16/critical16.py identifications16/critical16.txt
run identifications16/criticalfull16.py identifications16/criticalfull16.txt
run identifications16/diagonal16.py identifications16/diagonal16.txt
run identifications16/dual_swaps.py identifications16/dual_swaps.txt
run identifications16/example16.py identifications16/example16.txt
run identifications16/factor-equality.py identifications16/factor-equality.txt
run identifications16/factor-jump.py identifications16/factor-jump.txt
run identifications16/factor16.py identifications16/factor16.txt
run identifications16/fields16.py identifications16/fields16.txt
run identifications16/flags.py identifications16/flags.txt
run identifications16/fpt16.py identifications16/fpt16.txt
run identifications16/full.py identifications16/full.txt
run identifications16/gaps16.py identifications16/gaps16.txt
run identifications16/gram16.py identifications16/gram16.txt
run identifications16/graph16.py identifications16/graph16.txt
run identifications16/intervals.py identifications16/intervals.txt
run identifications16/joint.py identifications16/joint.txt
run identifications16/lift16.py identifications16/lift16.txt
run identifications16/lists16.py identifications16/lists16.txt
run identifications16/maxcliques16.py identifications16/maxcliques16.txt
run identifications16/moments16.py identifications16/moments16.txt
run identifications16/orders16.py identifications16/orders16.txt
run identifications16/packing.py identifications16/packing.txt
run identifications16/pair16.py identifications16/pair16.txt
run identifications16/passes.py identifications16/passes.txt
run identifications16/phases.py identifications16/phases.txt
run identifications16/places16.py identifications16/places16.txt
run identifications16/planes16.py identifications16/planes16.txt
run identifications16/probes16.py identifications16/probes16.txt
run identifications16/quadratic16.py identifications16/quadratic16.txt
run identifications16/repair.py identifications16/repair.txt
run identifications16/rigidorders.py identifications16/rigidorders.txt
run identifications16/saturate.py identifications16/saturate.txt
run identifications16/selection16.py identifications16/selection16.txt
run identifications16/sharpselect16.py identifications16/sharpselect16.txt
run identifications16/sidon.py identifications16/sidon.txt
run identifications16/spacer16.py identifications16/spacer16.txt
run identifications16/spread16.py identifications16/spread16.txt
run identifications16/clique16.py identifications16/clique16.txt
for name in streams17 palettes17 envelope17 prices17 allorders columns17 recovery17 cups17 fixedcups17 caps17 staircase17
do
    run "17/$name.py" "17/$name.txt"
done
for name in geometry17 spacer
do
    "${CXX:-c++}" -std=c++17 -O3 "17/$name.cpp" -o "$out/$name"
    "$out/$name" > "$out/result"
    diff -u "17/$name.txt" "$out/result"
    echo "Passed 17/$name.cpp"
done
run 17/anchors.py 17/anchors.txt
run 17/faces.py 17/faces.txt
run 17/nested.py 17/nested.txt
run 17/fullcups17.py 17/fullcups17.txt
run 17/rate17.py 17/rate17.txt
for name in scripts18/hidden18 scripts18/scripts18 scripts18/complexity18 scripts18/completion18 scripts18/trees18 theory18/check_tensor18 theory18/state18 theory18/check_ideals theory18/cyclic theory18/cones theory18/products theory18/exterior
do
    run "$name.py" "$name.txt"
done
run theory18/check_charges.py theory18/check_charges.txt
run theory18/pencils.py theory18/pencils.txt

run 19/budgets.py 19/budgets.txt
run 19/arrangements.py 19/arrangements.txt
run 19/downsets.py 19/downsets.txt

bash 20/run.sh

bash 21/run.sh

run 22/strata.py 22/strata.txt
run 22/digits.py 22/digits.txt
run 22/matrices.py 22/matrices.txt
run 22/triangles.py 22/triangles.txt
run 22/minors.py 22/minors.txt

bash 23/run.sh
sh 24/rerun.sh
