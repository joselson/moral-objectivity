# What changes when the people themselves can change?

## 39–41. From one excellent life to many modest lives

[MereAddition.lean](../MoralObjectivity/Population/MereAddition.lean) represents a population by a list of welfare levels on a common integer scale. A positive entry is stipulated to be worthwhile. The relation is reflexive and transitive and may leave some pairs incomparable.

The theorem `example_100` gives a finite argument.

1. Begin with one person at 100. Add 99 people at 1. Each addition of a positive life leaves the population at least as good.
2. Transfer one unit from the best-off person to a person at 1, repeating 98 times. Each transfer weakly improves the outcome under `Fixed.transfer`. Now 99 people are at 2 and one is at 1.
3. Raise the last person to 2. This is a strict improvement, so transitivity gives a strict preference for the final population over the original.

No premise ranks populations by aggregate welfare. The bound is sharp in this model. A rule scoring total welfare minus population size gives the original population 99 points and each life at level 2 one point. Fewer than 100 such lives cannot give a strict win under that rule.

Two qualifications matter. First, ruling out a strict loss allows incomparability. The proof uses a weak gain. Second, introduce half-units while preserving old comparisons and imposing the same conditions on the finer grid. Now `refinement_example` forces 200 lives at the old level 1 above one at 100. The first positive grid point matters.

## 42. Who gains from existing?

[Existence.lean](../MoralObjectivity/Population/Existence.lean) uses `none` for absence and `some 0` for a present person at zero. Compare an unchanged resident alone, the resident with a child at 1, and both with the child at 2. A weak gain on addition followed by a strict gain for the child forces a strict improvement overall. Yet nobody present in both endpoint worlds gains. This conflicts with requiring a same-person gain for every strict improvement.

## 43–47. Value, permission and identity

[Procreation.lean](../MoralObjectivity/Population/Procreation.lean) compares possible futures before a creation decision. Suppose happier lives strictly outrank less happy lives, and no positive life makes the world strictly better than absence. If absence were weakly below any happy life, a still happier life would strictly beat absence by transitivity. Therefore any happy life comparable with absence must rank **below** absence. Incomparability permits another response.

The theorem `identical_permissions` compares two ways to permit declining creation.

* Choose any undominated option under an incomplete ranking.
* Use a complete ranking while granting discretion to decline creation.

The two rules allow exactly the same choices for every feasible menu in this model, despite their different rankings. With an unbounded menu there need not be a best positive life.

[IdentityTest.lean](../MoralObjectivity/Population/IdentityTest.lean) varies which child would exist. Exchanging names throughout a comparison differs from replacing a person in only one alternative. In `decisive_case`, a rule that compares lives favours the higher level while a rule requiring personal continuity leaves the alternatives incomparable.
