# A static tie and four transition costs

We prove the theorem of target.md. The distinction about I matters even
for internally vertex-disjoint paths. We first solve the whole-line optimization with its
finite extension requirement, then address the alternative literal reading.

Translate the change to time zero. Assume an increase on arc (a,b) of
delay d from l to h, with l < h. For a decrease reverse every arc, exchange
s and t, and use the complemented cut at reflected time. An old departure
at r becomes a reversed departure at -r-d_e with the same crossing
indicator. Thus the reversed rate is evaluated at -r'-d_e for new departure
r', and the single change becomes an increase at the reflected old arrival
time. Windows reflect as well, up to irrelevant endpoint conventions.
Translate again to put the new change at zero. This correspondence preserves
costs, tail constancy and extension, with point values on null sets freely
adjustable. It exchanges the lengths of the two epochs up to a fixed shift:
for original change at zero, reversed translated time is d minus old time,
so the new left and right lengths are B-d and d-A. Thus in the decreasing
case add d times (original earlier rate minimum minus original later rate
minimum) to the reversed affine constant.

Write F_q(P) for the static cost at changed capacity q, and m_q for its
minimum over source sides. Use F also on arbitrary vertex subsets. Write
g_q(X,r) for the sum of delayed crossing costs at departure r under
constant capacities with parameter q. Write g(X,r) for the actual density.

## 1. Choosing the static cuts

Let L be the inclusion-smallest static minimum at l and H the
inclusion-largest at h. All set operations on cuts act on source sides.
For two assignments the sum of the costs of their intersection and union
is at most their original sum. Indeed the two tail bits and the two
arrival bits are each sorted into increasing order by these operations.
Pairing the sorted bits maximizes the sum of their products, and the sum
of tail bits is unchanged. This works separately for each arc and
departure, hence for static costs too. It gives closure under intersection
and union for static minimizers and proves existence of L and H.

There is a q in [l,h] at which **both** are optimal. To see it, group
static cuts by whether they cross (a,b). The minimum is the lower envelope
of U+q and V, where U and V are minima with this arc removed in the crossing
and noncrossing groups, respectively. An empty group has value infinity.
Take V-U clipped to [l,h], taking l if crossing is impossible and h if
noncrossing is impossible. The envelope gives the assertion, including
ties at endpoints. Put
\[
 P=L\cap H,\qquad Q=L\cup H,\qquad m=m_q .
\]
Both P and Q minimize at q. Also
\[
 m_l=m-(q-l),\qquad m_h=m.
\]
Indeed if q>l every low minimum crosses, and if q<h every high minimum
avoids crossing. For all assignments and times we therefore have
\[
 g(X,r)-m_{c(r)}\ \ge\ g_q(X,r)-m,                 \tag{1}
\]
where c(r) is the changing rate. Equality requires a crossing for r<0
when q>l and no crossing for r>=0 when q<h. There is no other requirement.

If L is not contained in H, then l<q<h. Otherwise at q=l minimality
of L gives inclusion, or at q=h maximality of H gives it. Hence L
contains a and omits b. Q contains a and cannot contain b, since in that
case Q would be a noncrossing high minimum strictly containing H. Thus H
omits both a and b. In particular P omits a. This observation will let
us realize (1) with equality even for incomparable cuts.

All the choices use polynomially many ordinary static min-cut operations.
One can pin endpoints for each of the bit patterns by contracting them to
terminals, discarding conflicting pins. Membership in L means that
excluding the vertex raises the low optimum, and membership in H means
that including it permits the high optimum. This also handles coincident
or terminal endpoints.

## 2. Homogeneous transitions

An assignment going from R to S is R sufficiently far left and S
sufficiently far right. In a homogeneous network at rate parameter p
measure its excess by
\[
 E_p(X;R,S)=\int_{\mathbb R}
 [g_p(X,r)-{\bf1}_{r<0}F_p(R)-{\bf1}_{r\ge0}F_p(S)]\,dr.
\]
Only a bounded set contributes. If the two static costs agree, translating
the transition does not change its excess.

Use the following four infima, in fact attained minima.

1. B_l is the least excess at l from the empty set to L, empty before
   zero and a valid source side from zero on, always contained in L.
2. D is the least excess at q from L to P, between P and L under inclusion.
3. U' is the least excess at q from P to H, between P and H.
4. B_h is the least excess at h from H to the full vertex set, a valid
   source side before zero and full thereafter, always containing H.

The two middle problems require valid source sides throughout. For a
constant middle layer use zero. Terminal conditions for the outer layers
are the finite-window convention extended to **all** vertices: empty
before the start, full after the end. This extension counts exactly those
departures with both ends inside the window.

Here are details that justify computing these minima over continuous
time by small linear programs. For an interval [u,v) of length T on which
all assignments are valid source sides, let z_i be the measure of times
vertex i belongs to the cut there. Then
\[
 \int_u^v g_p(X,r)\,dr
 \ge \sum_{e=(i,j)} c_e(p)(z_i-z_j)_+ - \sum_e c_e(p)d_e
 = \int_0^T F_p(\{i:z_i>y\})\,dy - \sum_e c_e(p)d_e . \tag{2}
\]
Here c_e(p) is the homogeneous rate and positive part means max with
zero. The shifted head has measure at most z_j+d_e. The equality counts
the levels separating each ordered pair. All level sets for 0<=y<T are
valid. Thus the right side is at least T m_p minus the delay sum.
Taking a long enough interval containing a middle transition and its
delayed interactions bounds its excess below. For B_l use [0,T), as
negative departures cost zero. For B_h use [-T,0), as nonnegative
departures cost zero. These bounds are uniform over transition lengths.

For any of the four problems all moving bits have the same initial and
final values. Sort each such bit in time to a single step in the required
direction, preserving its integral on a common sufficiently large interval
outside which it already equals its two tails. The step position is
independent of further enlargement. Fixed bits stay fixed. Outer-layer
bounds are preserved, including the source step at zero on the left and
the target step at zero on the right. For each arc take an interval
large enough to contain the original and sorted changes of both its
tail and its shifted head. The two individual integrals there are
preserved. After sorting the one-sets are nested since they are both
initial or both final intervals, allowing empty and full intervals.
Their intersection is now as large as possible, so the crossing cost
cannot increase. This argument allows arbitrary measurable competitors.

Use one variable t_i per moving vertex. The contribution divided by the
arc rate (or simply the coefficient to multiply by that rate) is as follows.

* Two rising endpoints give (t_j-d_e-t_i)_+, and two falling endpoints
  give (t_i-t_j+d_e)_+.
* With exactly one moving endpoint the coefficient is the initial
  crossing bit minus the final crossing bit, multiplied by t_i for a
  moving tail or t_j-d_e for a moving head.
* Two fixed endpoints give zero excess.

These follow by integrating the bits against the reference step at zero.
The formulas include loops. Impose t_i>=0 for B_l with t_s=0 and t_i<=0
for B_h with t_t=0. For each nonconstant middle layer pin any one moving
time to zero by translation. Use an epigraph variable bounded below by
zero and the indicated affine form for each positive part. These feasible
rational linear programs have bounded objective below by (2). By the
standard polynomial-time theorem for rational linear programming they
attain their optima with polynomial-bit solutions computable in polynomial
bit time. Each uses O(|V|+|E|) variables and constraints.

## 3. The exact middle cost

Consider any valid whole-line transition X from L to H. Its integral of
g minus the actual epoch minimum is at least D+U'. First use (1).
In the homogeneous q network one may replace X by
\((X\cup P)\cap Q\) without increasing excess. For the union step apply
the intersection-union inequality with constant P. The discarded
intersection goes from P to P and has nonnegative excess. Indeed, for a
bounded perturbation of any static minimum R, integrate on an interval
containing the perturbation and all shifted perturbations. Each shifted
head integral then equals its unshifted one, because the two tails
coincide. Thus (2) holds there without the delay penalty, giving the
assertion. The intersection step uses constant Q and discards a Q to Q
transition by the same argument.

Now P is contained in X and X is contained in Q. Apply the inequality
with constant L. The intersection goes from L to P and costs at least D
in excess. The union goes from L to Q. Its excess equals that of
X intersected with H, going from P to H. To verify this, there are no
positive-rate arcs at q in either direction between L minus H and H
minus L: the sum of their rates is exactly
\(F_q(L)+F_q(H)-F_q(P)-F_q(Q)=0\).
The two assignments agree except on L minus H, whose bits are constant
in each, and only H minus L can move. Thus every arc with varying cost
has identical contribution in both, and any constant difference sums
to zero by the initial static costs. This proves the lower bound.

It is attained by successive optimal transitions L to P and P to H,
separated by more than the largest delay, with the following timing.
Separated transitions with matching constant tails have additive excess
whenever all intervening static rates equal the reference rate: split
the departure integral in a constant gap leaving at least the largest
delay before the next transition. Write M for the largest delay.

* If L is contained in H, only the rising layer is needed. If b rises,
  let it rise at time d, so the head seen by departures changes at zero.
  When q>l, a is always in and b starts out, giving all required early
  crossings. When q<h, either b finishes in or a is always out, giving
  no late crossings. If b is constant these same facts apply without
  a timing constraint.
* Otherwise the falling layer removes a. Put its fall at zero.
  Vertex b is always out and a never returns, by Section 1. The rising
  layer can be placed arbitrarily far to the right. During it the changed
  arc costs zero.

Hence equality holds in (1) almost everywhere for these placements.
Choose right-continuous steps throughout. Define the output X* to be
the rising layer alone in the inclusion case and the falling layer
alone otherwise. In the latter case its final side P is a high minimum
since it avoids the changed arc and minimizes at q. We will place the
extra rising layer beyond any requested observation window.

## 4. Separating finite boundaries from the middle

Take A<0<B. Write
\[
 b_0=B_l+D+U'+B_h .
\]
For all sufficiently large -A and B, the finite minimum is at most
\((-A)m_l+B m_h+b_0\). Place the left layer at A and the right layer at
B, using the relative times from Section 2, with the middle construction
between them. Put any extra rising layer well after the central change
and well before the right layer. All layers can be separated by gaps
longer than 2M with boundary effects confined to the appropriate
homogeneous epoch. The costs add by splitting in these gaps. Given any
bounded J, take the padding large enough to keep the outer layers and
any extra rising layer outside J on their respective sides. This realizes
X* throughout J. The cost calculation includes the departures just
before B whose heads see the full set.

We next prove the matching lower bound. First scale the time unit so
that all delays are integers and take integer A and B. All time
integrals and excess constants scale by the same factor, while rates
as numerical weights are kept unchanged. There exists an optimal cut
constant on each unit cell: at fixed fractional part every arc joins
times of the same fractional part, so each slice costs at least the
minimum of the finite discrete problem. Integrating over fractional
parts gives the bound and repeating one minimizing sequence attains it.
This grid is only a proof device.

For such an optimum W, extended by empty and full sets, there is a
long block in the left epoch on which W contains L, and a long block
in the right epoch on which W is contained in H. Here are quantitative
details. Set
\[
 C=|b_0|+\sum_e(c_e(l)+c_e(h))d_e .
\]
Apply (2) to [A,0) and [0,B) and use the upper bound. The sum of the
two integrated static level-set gaps above their respective minima is
at most C. For a vertex i in L, every low static cut omitting i has
strictly positive gap, bounded below by the least such gap delta_i
if such cuts exist. Hence the number of left cells missing i is at most
C/delta_i, since precisely that missing duration is measured by levels
omitting i. If no such cut exists there are no missing cells. Similarly
each vertex outside H is present on only a bounded number of right cells,
using the gap for forcing it in. Thus the union of bad cells in each
epoch is bounded independently of the lengths. Removing them leaves
arbitrarily long consecutive good blocks as both lengths increase.
Choose integer seams u<0<v with [u-M,u+M] and [v-M,v+M] in the respective
good blocks, more than 2M+1 away from all epoch endpoints. Half-open
cells or larger blocks remove any endpoint issue.

We give the splitting argument explicitly since a favorable static
partition need not appear exactly on either block. On the left define

* Y equal to W intersected with L before u, and L thereafter,
* Z equal to W union L before u, and W thereafter.

For departures before u, the intersection-union inequality with constant
L applies even if the head lies across u, since on that part of the block
W contains L. For departures from u on, Y is L and Z is W. Consequently
\[
 g_l(Y,r)+g(Z,r)\le g(W,r)+m_l
\]
for every departure, with equality from u on. Y is a feasible left
layer relative to A. Subtract its reference density
\(m_l{\bf1}_{r\ge A}\) and the two-epoch reference for Z. Integrating
gives
\[
 C_{[A,B)}(W)-(-A)m_l-Bm_h
 \ge B_l + \int_{\mathbb R}
 [g(Z,r)-m_l{\bf1}_{r<0}-m_h{\bf1}_{0\le r<B}]\,dr .
\]
In this display Z ends full and begins at L. The integral subtracts
zero after B.

On the right form R equal to H before v and Z union H thereafter, and
T equal to Z before v and Z intersected with H thereafter. Then
\[
 g_h(R,r)+g(T,r)\le g(Z,r)+m_h .
\]
For departures before v this is equality because any head across the
seam sees Z contained in H. Later departures use the inequality with
constant H. R is a feasible right layer relative to B, and T is a valid
transition from L to H. Subtracting the reference for R, namely
\(m_h{\bf1}_{r<B}\), leaves the full two-epoch reference for T in the
preceding bound. The remaining integral is therefore at least
\(B_h+D+U'\) by Section 3. This proves the claimed exact finite optimum
for sufficiently padded integer endpoints.

For arbitrary real endpoints in the scaled units, slice again at
fractional part f in [0,1). The integer indices run from ceil(A-f)
through ceil(B-f)-1, with the epoch split at index zero. Both lengths
are uniformly sufficiently large once the real paddings are large
enough. The integer lower bound on each slice has the same constant
b_0. The mean lengths are -A and B by integration of the cell counts.
The continuous upper construction already applies, proving equality.
Undo the scaling and translation. In particular no time expansion is
needed to compute the affine constant or the output.

For every bounded J the constructed finite optimizer thus agrees with
X* there on every sufficiently padded window. Any bounded modification
of X* affects only departures in a bounded interval, with both endpoints
of every affected arc within an enlargement by M on each side of the
modification interval. Choose J containing that enlargement. Transplanting
a strictly cheaper modification to an agreeing finite optimum would
contradict its minimality. This proves optimality with the surrounding
network retained, including on any bounded I enclosing all switches.
Only the static cuts, rational linear programs and translations described
above enter the algorithm. None of the padding lengths or grid sizes
enters its running time.

## 5. Why fresh boundaries on I change the answer

Consider the two paths in target.md. On a finite window [A,B), group
the first path by departure time r at s. Whenever the full path fits,
the bits at u at r+1 and v at r+5 occur only in that group. For bits
i and j the cost is
\[
 c(r)(1-i)+4i(1-j)+2j.
\]
For (i,j) in order 00, 01, 10, 11 the four costs are c(r), c(r)+2,
4, 2. The unique minimizer is 00 for negative r and 11 for nonnegative
r. On the second path a complete group at r costs 1-k+2k for the bit
k at w at r+1, uniquely minimized by zero. The paths share only fixed
terminal bits. These groupwise constraints hold almost everywhere for
any finite minimum, since changing the bits of suboptimal complete
groups on a positive-measure set strictly improves the integral and
affects no other group.

The extension condition forces these same assignments almost everywhere
on the real line. Indeed for each positive integer N choose J containing
I and [-N-7,N+7]. In any extending window every relevant group for
internal vertex times in [-N,N] is complete. Take a countable union
of null exceptional sets. Thus u rises at 1, v rises at 5 and w stays
out, up to null sets. Constancy on each tail requires I to start no
later than 1 and end no earlier than 5. Its length is at least 4.

Now give I fresh finite boundaries. On its last unit of time, change w
to one. The incoming arc then saves exactly one unit of cost, while
the outgoing arc arrives outside I and contributes nothing. No other
arc is affected. This contradicts standalone minimality. Thus this
reading cannot define an always-solvable minimum-cut search task, even
though the surrounding-network optimum exists and is computable as above.

## Scope of the finite checks

The standalone verifier enumerates switch vectors in small integer boxes
for the four costs, constructs the resulting padded cuts, and compares
their costs and the affine formula against a separate dynamic program
over unrestricted finite cut sequences. The latter retains the last
maximum-delay number of partitions and charges arcs at arrival. It also
checks the path cost tables and short standalone windows. These are
diagnostics only. The universal claims use the inequalities, continuous
sorting and extension argument above.
