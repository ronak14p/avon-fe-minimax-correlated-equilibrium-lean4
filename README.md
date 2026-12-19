# The welfare value of committing before advice

Read [the paper](main.pdf) or its [LaTeX source](main.tex). The package combines finite zero-sum duality, support tests, conditional and coarse incentive polytopes, and sharp welfare results for a symmetric family with a two-action Chicken core. All actions and payoff entries are specified in equation (1).

## Main result

Take crash loss `0 < t ≤ 3`, matched project payoff `H ≥ 1` and `n ≥ 2` actions per player. Put `g = 1` for two actions and `g = max(1, 2H − 3)` otherwise.

| Criterion | Greatest total welfare |
| --- | --- |
| Independent Nash | 3 |
| Correlated equilibrium | 3 + t/(t+2) |
| Coarse correlated equilibrium | 3 + gt/(t+2) |
| Coarse equilibrium with deviation tolerance ε in [0,1] | 3 + g(t+2ε)/(t+2) |

The project actions are strictly dominated. They create a positive additional commitment gain precisely when present and H exceeds two. The result concerns additive gains for this family with signed payoffs. The optimal-face description and comparative statics in the manuscript are mathematical deductions on paper. The universal welfare bounds, attainment, gain identities and tolerance results are checked in Lean.

## Formal map

All names belong to `Mediation` or `Mediation.Chicken`. The [assumption ledger](assumptions.tsv) groups all 72 named theorems by hypotheses. [Audit.lean](Audit.lean) lists each declaration by its fully qualified name.

| Module | Content |
| --- | --- |
| [Core](Games/Core.lean) | Finite probabilities, best responses, support equivalence, joint-law inclusions and dominance |
| [Polytope](Games/Polytope.lean) | Convexity of the linear incentive systems and binary equivalence |
| [Minimax](Games/Minimax.lean) | Compact saddle proof using Mathlib's Sion theorem, interchangeable optima, strong game LP duality and simplex Farkas alternative |
| [Frontier](Games/Frontier.lean) | Symmetric game, weighted incentive certificate and Nash upper bound |
| [Attainment](Games/Attainment.lean) | Three-outcome devices and greatest feasible values |
| [Tolerance](Games/Tolerance.lean) | Sharp sensitivity to relaxing each fixed-deviation test |
| [Consequences](Games/Consequences.lean) | Mixed dominance, real sup-inf equality and explicit gain differences |
| [Separation](Games/Separation.lean) | One three-action game witnessing both nonconvexities and all three strict inclusions |

Strict inclusions concern laws in one common simplex. They need not be strict in every game. The zero-sum alternative covers arbitrary column thresholds with a probability vector as the primal variable. The Nash proof characterizes supports and makes no general fixed-point existence claim.

## Reproduction

From this directory run

```sh
./build.sh
sha256sum --check SHA256SUMS.txt
```

Use Lean and Mathlib 4.33.1, the package revisions in [the manifest](lake-manifest.json), Python 3.10 or later, Bash, Git, GNU coreutils, Poppler tools and Tectonic 0.17.0 with the cached TeX resources used here. Tectonic must have TikZ, PGFPlots and the other packages listed in the preamble. A fresh Tectonic installation can populate its cache by running `tectonic -Z deterministic-mode main.tex` once with network access. The scripted build is offline with the pinned caches present.

The script links the adjacent pinned package cache when the link is absent. For a different location set `MATHLIB_PACKAGES` to the directory containing the prebuilt Mathlib and dependency checkouts before the first build. The script checks the Mathlib revision, resolves Lean's import path with Lake, and recompiles the local modules into a fresh local output directory. The shared packages are used only as dependencies.

The script runs [the audit](audit.py), compares the declared theorem inventory with [Lean's dependency report](axioms.txt), validates ledger coverage, checks the final typesetting log and regenerates [the checksums](SHA256SUMS.txt). The checksum file omits itself and local build caches. For an independent reproducibility test save the previous checksum file outside this directory, rebuild and compare it byte for byte.

[The independent verifier](verify.py) uses standard-library fractions, support enumeration on the reduced core and a rational simplex solver with primal and dual checks on the full outcome space. [The verification receipt](verification.txt) gives the grid and counts. The finite grid complements the real-parameter proofs. No external optimization library is required.
