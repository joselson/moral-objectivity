# Does disagreement settle the question?

Consider two people who have the same information about a case. After ideal reflection, one judges the act permissible and the other rejects it. Could both be reasoning about a single truth?

## 1. Hold the judgements fixed

[Morality.lean](../MoralObjectivity/Foundations/Morality.lean) separates a judgement `J p c` from the truth of permissibility `T p c` at perspective `p` for case `c`. Changing the evaluator leaves the agent, the act and all circumstances fixed.

| Assumption | Meaning |
| --- | --- |
| `Disagree J` | Two ideal judgements conflict on at least one case. |
| `Objective T` | Every evaluator gets the same truth value for each fixed case. |
| `Exact J T` | Each ideal judgement is correct in both directions. |

The three assumptions are jointly inconsistent. By exactness, the affirmative judgement makes the act permissible at the first perspective. Invariance carries that truth to the second perspective. Exactness then forces the second judgement to be affirmative too.

Two readings of the same proof matter. With disagreement and exactness, `not_objective` rejects invariance. With disagreement and invariance, `not_exact` rejects exactness.

| One case | First evaluator | Second evaluator |
| --- | --- | --- |
| Judgement in both models | Yes | No |
| Truth in `relative_model` | Yes | No |
| Truth in `fixed_objective` | Yes | Yes |

The second row of truth values allows error. The theorem `counterexample` uses that possibility to refute the inference from disagreement alone.

## 2–4. What grounds a comparison?

[Value.lean](../MoralObjectivity/Foundations/Value.lean) distinguishes dependence on consciousness, dependence on actual concern and agreement across evaluators. A rule could consult everyone's attitudes and return the same answer to every evaluator. Invariance alone leaves the source of the answer open.

The next argument concerns strict comparisons such as “A is morally better than B”. Here is the premise numbering used in the code.

| Premise | Role |
| --- | --- |
| P1 | Every true comparison has support from an authoritative standard. |
| P2 | A standard ranks options irreflexively and transitively. It may leave pairs incomparable. |
| P3 | The bare description leaves different verdicts open. |
| P4 | Every authoritative standard has independent or dependent authority. |
| P5 | No authoritative standard has independent authority. |

P1, P4 and P5 give dependent support. P3 cannot establish P5 by itself. In `p3_allows_independent_authority`, the description leaves room for alternative interpretations while an independent standard settles the comparison.

To exclude objective comparisons, `no_objective_comparison` adds a grounding premise. Every true objective comparison must have an independently authoritative standard behind it. Someone who accepts primitive moral truths can challenge this step.

## 5–6. Can we derive P5?

[PracticalReasons.lean](../MoralObjectivity/Foundations/PracticalReasons.lean) tests one route. Suppose a reason can motivate the agent (P6), and possible motivation requires advancing an existing end (P7). Give each profile at least one end and let any goal be someone's sole end (P8). Suppose each ranked pair fails to advance some goal (P9).

Now add the crucial demand (P10). Each independently authoritative standard must supply **one fixed comparison** that gives **every profile** a reason. Take that comparison and the goal it fails to advance. Someone pursuing only that goal lacks the required support. This contradicts P10 and yields P5.

`conditional_conclusion` combines this derivation with the grounding premise. The order of the quantifiers matters. A single universally valid conditional rule could recommend different actions to different agents. See `fixed_rule_variable_advice` and `common_means` for two ways of testing the assumptions.

**Open question.** Why should independence of a standard require a fixed recommendation across every profile of ends?
