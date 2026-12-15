# Whose reason is it to relieve suffering?

## 15–16. What does a choice reveal?

[Suffering.lean](../MoralObjectivity/Experience/Suffering.lean) separates sensation, unpleasantness and a desire for relief. The record type permits a field combination where an unpleasant sensation occurs without that desire. Whether the combination describes a possible experience is encoded separately in `possible`. The theorem `admissibility_test` isolates exactly which case a theory must admit.

Consider two people who continue a valued project. Each values the project at 2. One assigns the discomfort a cost of 1, the other a cost of 0. Both continue. If relief is costless and leaves the project unchanged, only the first strictly prefers it in this model. Compare `same_choice_different_aversion` and `matched_choice`.

When unpleasantness and desire coincide in every admissible observation, rules based on either can agree throughout the observed domain. An intervention that separates them tests the difference only if that intervention is possible.

## 17–18. Who has a reason to help?

[Relief.lean](../MoralObjectivity/Experience/Relief.lean) fixes two people, a helper and a patient, and varies the evaluator. Suppose the verdict is evaluator-invariant, everyone has a reason to relieve their own suffering, and exchanging names preserves the verdict.

| Helper and patient | Personal rule | Impartial rule |
| --- | --- | --- |
| Same person | Yes | Yes |
| Different people | No | Yes |

Both rules satisfy the assumptions. `classify` reduces every case to identity or the answer to one cross-person question. If that answer is decidable, `exactly_two_patterns` shows the table exhausts the possibilities. This is a result for the specified binary model. Degrees of urgency, costs and competing duties would enlarge the problem.

Could uncertainty about one's identity supply the missing reason? Before learning one's role, either patient might be oneself. After learning that someone else is the patient, a strict preference based on personal benefit can disappear. The calculation in `before_and_after` shows where the argument needs an additional premise about reasons after the information arrives.
