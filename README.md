# erdos-605
Erdős Problem 605 • Superlinear repeated distances on the sphere by deleting great circles. Lean 4 proof by C. M. Hong.
# Erdős Problem 605: A Short, Lean-Verified Proof by Deleting Great Circles

C. M. Hong · Orchestration AI, Inc. · 27 December 2026

[Mathematical proof](Proof.md) · [Lean theorem](Checks.lean#L85-L99) · [Verification record](verification.txt) · [Prize question JSP-000492](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0401-0500.md#JSP-000492)

## Authorship and scope

P. Erdős, D. Hickerson and J. Pach solved the question in [Theorem 2(ii), p. 572 (1989)](https://users.renyi.hu/~p_erdos/1989-02.pdf#page=4). [C. M. Hong](https://github.com/cm-hong) developed the alternative proof by deleting great circles and its Lean formalization at Orchestration AI, Inc. The submitted theorem is `GreatCircles.erdos605`. The author directed and reviewed the work and takes full responsibility for it. Tools from Orchestration AI, Anthropic, OpenAI and Orly AI assisted with proofs, literature searches, computation and drafting.

Source ID `ee0b584eabc69b52` is the first 16 hex digits of the SHA-256 digest of SOURCE.sha256. The package contains 31 Lean source files, its own build configuration, the mathematical argument and the verification record. No other paper or project archive is required.

## What is proved

GreatCircles.erdos605 supplies a function tending to infinity and, for every sufficiently large n, a set of exactly n unit points with at least n times that function in unordered pairs at distance √2. The proof takes f(n) = γ n^(1/3) / 4. Finite initial values play no role.

GreatCircles.simultaneous proves both lower bounds on the same set. GreatCircles.neighbours filters by distinctness and Euclidean distance √2. GreatCircles.pairs sums these cardinalities and divides by two, counting each unordered pair once. GreatCircles.distance_iff and neighbour_count prove the equivalence to the perpendicularity formulation. GreatCircles.vanishing proves that the normalized error tends to zero.

Circle605.ball_degree_n proves the exact-size minimum-degree estimate with a fixed error constant. Circle605.cb_id converts the coefficient to the expression in the paper. Circle605.attain is instantiated by actualDisk, whose inputs include disk_discrepancy and ball_discrepancy. The top-level theorems do not assume lattice estimates, Busemann's inequality, or any result from the companion paper.

DegreeFour.lean proves the exact four-element perpendicular section for a primitive (a,b,0) with b positive at its own radius. Circle605.four_even specializes to (m²−1,2m,0) for every even integer m ≥ 2 at radius m²+1. Circle605.four_unbounded proves that such radii are unbounded. GreatCircles.degree_four states the result on the unit sphere using actual distance and the cardinality of the neighbour set. The proof uses no external theorem from the companion paper.

## Verification record

The 16 named targets in Checks.lean and their transitive proof dependencies were exported and replayed with the Lean kernel and Nanoda. Both passed. All project modules were compiled from source with warnings as errors against the pinned, prebuilt Mathlib dependencies. Every selected declaration reported only propext, Classical.choice and Quot.sound. No sorry, added axiom or native_decide occurs in the project. The exact expressions are formalized. Decimals, exposition and references are editorial.

verification.txt records the Lean version, statements, axiom reports, replay status and export digest. Regenerating the export may change its byte order. The log and the files it describes are covered by SHA256SUMS except for the manifest itself.

## Reproduce the checks

Use Lean 4.37.1, Mathlib v4.37.1 and the committed Lake manifest. With elan, Git, Lake, Python 3, Bash and sha256sum available, run

    sha256sum -c SHA256SUMS
    sha256sum -c SOURCE.sha256
    sha256sum SOURCE.sha256
    lake exe cache get
    lake build Checks

For a complete from-source project rebuild and both replays, put compatible leanexport, leanchecker and nanoda_bin binaries on PATH and run

    lake env bash verify.sh

This recompiles the 31 modules, prints the declarations and their axioms, exports all dependencies and runs the two checkers. This repository omits compiled objects, Mathlib, the large intermediate export and checker executables.
