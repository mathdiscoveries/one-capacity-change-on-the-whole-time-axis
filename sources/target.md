# One capacity change on the whole time axis

Bläsius, Feilhauer and Westenfelder, [Dynamic Flows with Time-Dependent
Capacities, arXiv:2302.07657v1](https://arxiv.org/pdf/2302.07657v1),
§3, p. 8, final paragraph.

> Conjecture 1. The minimum cut problem in a dynamic flow network with only a single change in capacity and infinite considered time can be solved in polynomial time.

## Model and quantifiers

Take any finite directed multigraph with distinct vertices s and t. Each arc
e = (i,j) has a fixed nonnegative delay d_e and a nonnegative finite rate
c_e. Exactly one arc has two rates, one before a given real time z and the
other from z onward. Write c_e(r) for the rate at departure time r.
All numerical input data are binary rationals (ratios of binary integers).
Allow parallel arcs, loops, zero delays and zero capacities.

A cut is a measurable source side X(r) at every time, containing s and
excluding t. Write x_i(r) for membership. On a bounded window W = [A,B)
its **standalone** cost is

\[
 C_W(X)=\sum_{e=(i,j)}\int_{A\le r,\ r+d_e<B}
 c_e(r)x_i(r)(1-x_j(r+d_e))\,dr .
\]

A finite minimum minimizes this over all such assignments. Endpoints have
measure zero. Equivalent closed-window versions may set individual endpoint
values consistently. There are no restrictions relating consecutive vertex
assignments. In particular no waiting arcs are added.

The whole-line definition in §2, p. 5 is by analogy with flows. Distinguish
two readings of optimality on its bounded interval I.

* **With the surrounding network retained**, X is constant separately on
  the two tails outside some bounded I. For every bounded interval J
  containing I, there is a bounded K strictly containing J with a finite
  minimum agreeing with X throughout J. Also, changing X inside I with
  the exterior fixed cannot lower cost, counting every affected departure
  including those entering I from earlier times. Formally, the integral
  over the real line of the new minus the old cost density is nonnegative.
* **With fresh finite boundaries**, require the same tail and extension
  conditions and require that the restriction to I minimize the standalone
  cost C_I. These two readings are distinguished here because the paper
  gives no separate formula for the cost on I in the infinite-time definition.

## Theorem

For the surrounding-network reading, Conjecture 1 holds. In polynomial
bit time one can output a whole-line minimum by giving each vertex either
a constant side or one rational switching time. All switches have one
direction. Every bounded modification has nonnegative cost difference.
For each fixed bounded J the output agrees on J with some finite minimum
on **every** sufficiently padded window [A,B), meaning that -A and B
are both sufficiently large, independently.

Moreover, write m_- and m_+ for the static minimum cut rates before and
after z, where the static cost sums the rates of arcs leaving a source
side. One can compute a rational constant b in polynomial bit time such
that for all sufficiently padded windows the exact finite optimum is

\[
 (z-A)m_-+(B-z)m_+ + b .
\]

For the fresh-boundary reading the asserted existence for every input
fails. Specifically, take two internally disjoint paths from s to t,
with no other arcs. Give the arcs in path order as (delay, rate):

* s to u to v to t has (1, 1 before zero and 3 thereafter), (4, 4), (1, 2).
* s to w to t has (1, 1), (1, 2).

There is no whole-line cut for this instance satisfying the tail,
extension and standalone requirements together, for any bounded I.
This last assertion concerns existence, with no claim about the complexity
of a modified search problem allowing a report of nonexistence.
