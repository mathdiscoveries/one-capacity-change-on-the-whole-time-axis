# Polynomial-time minimum cuts over all time with one capacity change

One arc of a network changes its capacity once. This package proves that a minimum cut over all time can be computed in polynomial time when the surrounding network is retained. The input consists of rational capacities, transit times and a rational change time.

* `oneChange` gives the polynomial-time algorithm. Each vertex switches sides at most once. On every bounded interval the output agrees with an optimal cut of every sufficiently padded window.
* `surrounding` is stronger. All switches have the same direction, the cut is stable under bounded edits, and the algorithm also returns the rational intercept of the affine optimal cost.
* `freshImpossible` shows that a different reading fails. If the cut must also be constant before and after some bounded interval and optimal on that interval in isolation, a network of two paths has no solution.

## Fresh boundaries

Two paths suffice to show that existence can fail when a cut with the agreement property must also be constant before and after some bounded interval and optimal on that interval in isolation. On the very same network, retaining the surrounding arcs gives a stable solution.

Take paths s → u → v → t and s → w → t. Their delays are (1, 4, 1) and (1, 1). The rates are (1, 4, 2) and (1, 2), except that the first rate rises to 3 at time 0. The source is always in, the sink always out. Vertex u joins at 1, v at 5, and w stays out.

* `pathSurrounding` proves stability under bounded edits and agreement with an optimum on every sufficiently padded window. For A ≤ 0 and B ≥ 6, `pathAffine` gives the exact finite minimum −2A + 3B − 14.
* `freshImpossible` rules out every cut with fresh boundaries on this network. An optimum on [a, b) with b − a ≥ 2 has w inside at almost every time of the last unit [b − 1, b). An optimum on a window [A, B) with A ≤ a and B ≥ b + 5 has w outside at almost every time of the same unit, because both path groups with the corresponding source departures are then complete.

## The general theorem

`tieSides` finds a rate between the old and the new one at which the least old minimum cut L and the greatest new one H are both minimum. `balance` gives an explicit such rate and its static values. Both cover increases and decreases. `transitionCosts` gives the least costs of the four transitions ∅ → L, L → L ∩ H, L ∩ H → H and H → V as minima over admissible integer-grid transitions with the same ends, attained at bounded integer switch times. The opening stays inside L and the closing contains H. `middleOptimum` shows that the two inner costs add up to the exact cost of the change. If L is not contained in H, the rising transition can be placed beyond any prescribed interval, so only the falling one remains in the output. `generalSchedule` transfers these integer-time optima to measurable cuts in continuous time when every delay is a multiple of the grid step, and `generalOptimum` states the result for every network.

Lean computes the extreme static cuts by breaking ties with modified weights and using capacity-scaling residual augmentations. It finds transition times by integer descent. The companion proof solves the continuous transition problems by linear programming for nonnegative arc weights. The identities for Net.form and its integer minimum also allow a negative rate p on the changed arc under their stated hypotheses. All other arc weights are nonnegative. `surrounding` and `oneChange` bound its running time with Mathlib's `Turing.TM2ComputableInPolyTime`, a multi-stack Turing machine with an explicit polynomial in the length of the binary input. The finite checks described at the end of the written proof are diagnostics only. Their program and output are not included in this package, and no proof relies on them.

## Scope

Exactly one arc changes its rate, once, at a rational time z. Delays and rates are nonnegative rationals. Vertex memberships are Borel measurable. The results concern cuts. They do not assert a flow-cut duality theorem or construct a maximum flow.

`transitionSides` proves the static tie for an increase. `nestedSides` gives nested optimal choices for either sign. `extensionStable` counts departures before an edit as well as departures during it. `zeroDelaySolution` proves existence and simultaneous finite optimality for networks with all delays zero.

The time bound is a polynomial with no stated degree. No strongly polynomial or combinatorial algorithm is claimed, and there is no general result for short windows. Theorems `extensionPadded` and `paddedStable` derive agreement from the affine extension and stability from agreement alone. The 65 compared statements appear in [Challenge.lean](Challenge.lean).

## Checking the proofs

The package uses Lean 4.35.0 and Mathlib. `Solution.lean` imports the proofs through `DynamicFlows.lean`. The 65 intentional `sorry` placeholders in `Challenge.lean` are the independent statements for the comparator. The proved library uses no placeholders or native computation. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. `DynamicFlows/Verify.lean` queries the axioms of the 65 proved library counterparts and 625 supporting theorems. `DynamicFlows/Sanity.lean` tests the definitions and supplies hypothesis-satisfiability witnesses.

AI systems constructed the proofs and formalization under human direction. No human mathematician has yet refereed the proof.

## Prior Work

* Bläsius, Feilhauer and Westenfelder pose the one-change problem in [Dynamic Flows with Time-Dependent Capacities](https://arxiv.org/abs/2302.07657).
* Sheridan and Chawla withdrew [Faster feasibility for dynamic flows and transshipments on temporal networks](https://arxiv.org/abs/2411.04906). No proof here relies on it.
* Chawla and Sheridan study maximum flow with uniform edge lengths in [A Special Case of Maximum Flow over Time with Network Changes](https://doi.org/10.4230/LIPIcs.SAND.2026.23) ([preprint](https://arxiv.org/abs/2605.00277)).
* Kasslin and Berg consider discrete time and storage in [Even flow in dynamic networks for wastewater treatment](https://doi.org/10.1007/s10479-026-07461-x).
* Khachiyan (1980), [Polynomial algorithms in linear programming](https://doi.org/10.1016/0041-5553(80)90061-0), supplies the bit bound used in the written proof. The formal proof instead uses integer descent.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
