# Where the Lean proof departs from the written proof

The formal proof establishes the theorem of [target.md](target.md). It follows [proof.md](proof.md) for the overall plan: the tie between the two static problems, the four transition costs, the middle cost, the separation of the finite boundaries and the fresh-boundary counterexample. It takes another route at the points below. The conclusions are the same.

## Linear programming is replaced by integer descent

Section 2 of the written proof computes the four transition costs as rational linear programs and cites the polynomial-time theorem for linear programming. Lean uses neither the programs nor that theorem.

* **Integer times suffice.** `excessRise` and `excessFall` (`Energy.lean`) write the excess of a sorted transition as `Net.form`, an exact weighted piecewise-linear function of integer switch times. Suppose that neither end of the transition gets cheaper by moving vertices between the two ends that avoid an anchor vertex (`Tight`). Then `formMinimum` proves that this function, with the anchor's time fixed at zero, has a minimum over integer times and that it is attained in the box |t| ≤ n(M + 1), where n is the number of vertices and M bounds the integer delays. If a time lies outside the box, some band of width M + 1 contains no switch time. Moving every time beyond that band one step inward does not raise the objective.
* **One form for the solver.** `netArcs` (`Layer.lean`) turns the linear terms into positive parts by adding a large offset at an anchor vertex, and adds arcs that keep the times near the anchor. The result is a sum of terms c · max(0, t_j − t_i − d) with natural weights c. Let K be this offset and let M bound the absolute values of the signed arc delays. `solveSpec` proves that the solver returns optimal times for the original objective with the anchor's time at zero, whenever some such optimum has all entries at most K − M in absolute value.
* **Steepest descent.** `Descent.lean` minimizes such sums. For each scale 2^k one minimum cut finds the best set of vertices to raise by 2^k, and a step keeps the best scale. Let T bound the spread of all times that are no worse than the start, take K scales with 2T < 2^K, and give the minimum cuts enough bits. Then n·K steps halve the distance to the least value. If the starting value is below 2^R, n·K·R steps reach the minimum.

`transitionCosts` (`Costs.lean`) shows that the four minima are least among all admissible integer-time transitions with the same ends, not only among sorted ones. The opening stays inside L and the closing contains H.

## Static minimum cuts are computed inside the proof

The written proof uses polynomial-time minimum cuts as a known subroutine and finds the extreme cuts L and H by pinning vertices to the terminals.

* `Residual.lean` proves a capacity-scaling algorithm on a residual matrix. It pushes 2^k units along a path of entries at least 2^k. Each push lowers all cuts separating the terminals by the same amount, so the minimizers do not change.
* `extreme` (`Extremal.lean`) finds the least or the greatest minimum cut in one call. It multiplies the weights by n + 1 and adds one unit for each vertex counted against the side.

## Increases and decreases are treated together

The written proof reduces a decrease to an increase by reversing the network and reflecting time. Lean does not reverse anything. `balance` (`Balance.lean`) uses the rate min(l, h) + |m_h − m_l|, where l and h are the old and new rates and m_l and m_h the two static minima. For either sign it proves that every admissible side costs at least max(m_l, m_h) at this rate. `Balanced.atL` and `Balanced.atH` show that L and H attain this bound. `middleOptimum` and `sides` shift all times of one layer together, the rising layer if L ⊆ H and the falling layer otherwise. The shift gives the tail of the changed arc the time of the change, or its head that time plus the delay. The rising layer uses the head for an increase and the tail for a decrease, and the falling layer uses the tail for an increase and the head for a decrease. This end only fixes the shift and need not switch itself.

## Integer time first, then continuous time

Lean proves the transition costs, the middle cost and the window bound for paths indexed by the integers. `foldCost` (`General.lean`), which uses `Slices.lean`, writes the cost of a valid cut on a window [A, B) with A ≤ B as an integral, over the phase inside one grid cell, of integer-time costs. `generalSchedule` (`General.lean`) then transfers the optimum to measurable cuts for any rational grid length of which every delay is a multiple. The algorithm scales by common denominators and works with binary integers, so its running time stays polynomial in the bit length of the input.

## Polynomial time is proved for a concrete machine

The written proof counts polynomially many operations on numbers of polynomial size. Lean proves the bound for Mathlib's `Turing.TM2ComputableInPolyTime`. `Stack.lean` defines a small language on four stacks of bits whose step count equals that of the compiled machine up to its exit label. The machine then takes one more step to halt. `Tree.lean` defines `PolyTime` for functions on encoded data and proves its closure rules. `Solver.lean`, `Routine.lean` and `Algorithm.lean` apply them to the minimum cut, the descent and the whole algorithm, and `Codec.lean` handles the bit encodings of the input and the output.

## Not formalized

* The polynomial-time theorem for linear programming, which is not needed.
* The reading of the transition problems as linear programs.
* The finite checks described at the end of the written proof. They are diagnostics, and no proof relies on them.
