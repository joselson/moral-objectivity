# When do numbers decide how to compare harms?

## 34–35. Risk and aggregation

[Risk.lean](../MoralObjectivity/Aggregation/Risk.lean) evaluates a fair lottery over two pairs of burdens by adding the social costs of its two outcomes. This represents twice the expected cost. Each burden is a natural number, higher is worse, and the cost of zero burdens is zero.

Consider two lotteries. The first gives either (0, 0) or (2, 2). The second gives either (0, 2) or (2, 0). Each individual faces the same personal lottery. Only the correlation changes.

| Requirement for all such comparisons | Consequence for social cost |
| --- | --- |
| Ignore how individual outcomes are paired | Exactly the separable functions `g(a) + h(b)` |
| Identify all lotteries with the same individual means | Exactly the weighted sums `p × a + q × b` |
| Also give either person's first unit the same positive cost | The ranking agrees with the unweighted total |

The first result follows by pairing each person's burden with zero. The second additionally allows a burden to be divided across the two states without changing the mean, forcing additivity on each axis. `nonlinear_separation` distinguishes the requirements.

There is an equity cost. Both (1, 1) for certain and a fair draw between (2, 0) and (0, 2) have the same individual means. Strictly preferring (1, 1) to each unequal outcome conflicts with the equal-means requirement under expected social cost.

## 36. Can individual units be compared?

[Calibration.lean](../MoralObjectivity/Aggregation/Calibration.lean) asks which comparisons of sums survive every independent positive integer rescaling. By `robust_iff`, exactly the componentwise comparisons survive. If one person fares worse, giving that dimension enough weight exposes the reversal. Known conversion factors can restore the original ordering. The model supplies no empirical calibration.

## 37–38. One serious harm or many mild harms?

[Numbers.lean](../MoralObjectivity/Aggregation/Numbers.lean) compares groups of the same size. With additive natural-number costs and zero cost for no harm, any positive charge for the mild harm eventually outweighs one fixed severe harm. A priority rule can instead compare severe harms first and still count mild harms within a tier.

[Severity.lean](../MoralObjectivity/Aggregation/Severity.lean) shows why abandoning sums alone may be insufficient. Suppose three cases of A outweigh one B, and four cases of B outweigh one C. Replicating the first comparison four times gives twelve A over four B. Transitivity then gives twelve A over one C.

`ladder` extends this argument along any finite chain. To protect a severe endpoint absolutely while keeping transitivity and replication, there must be a step where no number of lower-level cases can outweigh the next level. Where should such a boundary lie?
