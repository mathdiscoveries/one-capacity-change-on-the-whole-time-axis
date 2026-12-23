# Scope of the Lean proof

No mathematical obligation of the surrounding-network theorem remains open. `DynamicFlows.oneChange` proves `oneChangeMinCut` and `DynamicFlows.surrounding` proves `surroundingClaim`, both for arbitrary nonnegative rational delays and either sign of the change. No compared theorem assumes an algorithm, an optimization oracle or an external result.

The following lie outside the claims.

1. The time bound is a polynomial in the length of the binary input with no stated degree. No strongly polynomial or combinatorial algorithm is claimed.
2. The results concern minimum cuts. No flow-cut duality theorem is asserted and no maximum flow is constructed.
3. The affine cost and the agreement hold on sufficiently padded windows. There is no general result for short windows.
