# Which welfare rankings survive a change of scale?

## 26–27. Start with two people

[Welfare.lean](../MoralObjectivity/SocialChoice/Welfare.lean) represents two nonnegative integer welfare levels by their minimum and total. Names drop out. A complete, transitive ranking must reward more total welfare at a fixed minimum and a higher minimum at a fixed total.

| Outcome | Individual levels | Minimum | Total |
| --- | --- | ---: | ---: |
| A | 2, 6 | 2 | 8 |
| B | 3, 3 | 3 | 6 |
| C | 3, 5 | 3 | 8 |

Every admissible ranking prefers C to both A and B. Between A and B, a ranking that prioritizes the minimum chooses B. A ranking that prioritizes the sum chooses A. Both respect the constraints on **every** feasible pair.

`unanimous_iff` generalizes the example. All rankings weakly prefer the new outcome exactly when neither its minimum nor its total falls. To see necessity, test the two priority rankings. To see sufficiency, increase the total first and then the minimum. The intermediate pair stays feasible.

Even a finite score can produce the disagreement. For the score `total + k × minimum` with positive integer weight, A scores `8 + 2k` and B scores `6 + 3k`. The ranking switches at `k = 2`, where they tie.

## 28–31. Change the measurement assumptions

[Symmetry.lean](../MoralObjectivity/SocialChoice/Symmetry.lean) keeps the constraints above. [Baselines.lean](../MoralObjectivity/SocialChoice/Baselines.lean) starts afresh with labelled pairs, completeness, transitivity, anonymity and strict Pareto improvement. Each transformation applies consistently across the alternatives.

| Starting model | Transformations that must preserve rank | Result |
| --- | --- | --- |
| Welfare | Same strictly increasing map for both people | Leximin is unique. Compare the lower level first, then the higher. |
| Welfare | Same positive integer multiplier and common offset | Minimum-first and sum-first can still disagree. |
| Baselines | Independent additive offsets | Total welfare alone determines rank. A and C tie, conflicting with strict equity. |
| Baselines | Independent positive integer multipliers | Impossible. Even doubling the first person's scale suffices for a contradiction. |

Independent offsets preserve differences within a person's scale while changing who appears worse off. Requiring invariance under those changes constrains what the ranking can use.

## 32–33. What if only preferences are available?

[TwoVoters.lean](../MoralObjectivity/SocialChoice/TwoVoters.lean) asks a different question. Two voters submit strict rankings of three alternatives. The domain realizes all pairs of those rankings. Social rankings may tie, must be complete and transitive, must respect unanimity and must preserve a split pair's comparison when the voters' positions on that pair stay fixed.

`dictatorship` proves that one voter's strict preference always prevails. `impossibility` adds the demand that neither voter dictate. The explicit `witness` shows that the other premises are jointly satisfiable. The proof covers this finite domain only.
