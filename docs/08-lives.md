# Can one person's joy compensate for another person's pain?

## 48. A ledger for relief

[ReliefHistory.lean](../MoralObjectivity/Lives/ReliefHistory.lean) starts with a question prompted by Schopenhauer. Even if pleasure always requires a prior lack, does it follow that satisfaction can only bring us back to zero?

The qualitative condition leaves the size of pleasure open. A single unit of lack can precede arbitrarily large pleasure in `qualitative_unbounded`. A stricter history records each new need and each act of relief. Induction over these events gives `balance`.

> Initial shortfall + new shortfall = relief + remaining shortfall.

Starting and ending with no shortfall therefore makes new shortfall equal relief. Turning that equality into a conclusion about value requires two assumptions in `no_surplus`. Benefits must be bounded above by relief, and costs must be bounded below by the new shortfall. Relief of a pre-existing need is a different comparison.

## 49–52. Keep the totals fixed

[ValueModels.lean](../MoralObjectivity/Lives/ValueModels.lean) compares possible histories from the outset. Joy and pain are stipulated common units. The empty list represents a world without people. The comparison supplies no policy for changing an existing world.

| Rule | What determines rank? |
| --- | --- |
| `negative` | Minimize total pain. A joy-only world ties with the empty world. |
| `painFirst` | Minimize pain, then maximize joy at equal pain. |
| `finite k` | Allow joy to offset pain at a finite price of k per unit. |
| `deficitOnly` | Minimize pain plus shortfalls from a chosen aspiration for each existing person. |
| `personal` | Allow compensation within each life. Minimize the sum of residual deficits, then maximize the sum of residual surpluses. |

For the personal rule, each life contributes either a deficit, a surplus, or zero. The example below is `split_verdict` at `n = 0`. Entries are pairs of (joy, pain).

| World | First life | Second life | Total joy | Total pain | Deficit | Surplus |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Together | (2, 1) | (0, 0) | 2 | 1 | 0 | 1 |
| Empty | — | — | 0 | 0 | 0 | 0 |
| Apart | (2, 0) | (0, 1) | 2 | 1 | 1 | 2 |

The personal rule ranks Together above Empty above Apart. Both populated worlds contain two lives and have identical aggregate totals. The proof still works if any number of extra joy units go to the first person in both worlds. A rule using only the two totals must tie Together and Apart.

## 53. How much work does a life boundary do?

[LifeBoundaries.lean](../MoralObjectivity/Lives/LifeBoundaries.lean) considers a hypothetical regrouping that replaces the first two entries in a list with their componentwise sum. Assume a reflexive and transitive ranking.

**Theorem** `grouping_iff_pooling` shows that every such merge preserves rank exactly when any two nonempty worlds with equal total joy and equal total pain tie.

Repeatedly merging the first pair reduces each nonempty world to one life carrying its totals. Equal totals then produce the same single life, so transitivity gives a tie. Conversely, every merge preserves totals and leaves a nonempty world. This proves the equivalence without assuming anonymity or completeness. The nonempty restriction matters because merging can never remove the last life.

**Open question.** If psychological continuity comes in degrees, how much compensation should be permitted between successive stages of a life? The [earlier account of continuity](02-agency.md) supplies a way to ask this question. The current model uses discrete life boundaries.
