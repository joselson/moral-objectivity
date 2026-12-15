# Moral objectivity in Lean 4

**Can ideal disagreement establish that morality is subjective?** Only with a further premise in the opening model. If every ideal judgement tracks truth exactly, two conflicting judgements rule out a truth value shared by all evaluators. Allow even one ideal evaluator to be mistaken and the same disagreement is compatible with a fixed truth.

This repository investigates the assumptions behind that argument and its alternatives. It contains **333 named theorems in 29 modules**, organized around 53 questions and arguments. The proofs establish consequences of explicit assumptions. The philosophical question of which assumptions to accept remains open.

## Start with one proof

Read [Morality.lean](MoralObjectivity/Foundations/Morality.lean) alongside [the first chapter](docs/01-foundations.md). The opening argument has three moving parts.

| Lean expression | Interpretation |
| --- | --- |
| `Disagree J` | Ideal evaluators disagree on a fixed case. |
| `Exact J T` | Each ideal judgement agrees with truth at that perspective. |
| `Objective T` | The truth about a fixed case is invariant across evaluators. |

The following example uses the same disagreement twice. In the first result, accepting exactness rules out invariance. In the second, accepting invariance rules out exactness.

```lean
import MoralObjectivity.Foundations.Morality

open Morality

example {J T : Bool → Unit → Prop} (d : Disagree J) :
    (Exact J T → ¬ Objective T) ∧ (Objective T → ¬ Exact J T) :=
  ⟨not_objective d, not_exact d⟩

#print axioms Morality.counterexample
```

The counterexample keeps the judgements fixed while varying what makes them true. Later chapters distinguish evaluator invariance, independence from attitudes and reasons that apply to every agent. Each has a different logical form.

## Reading guide

Each chapter links directly to the relevant definitions, proofs and countermodels. The section numbers also appear in the Lean source. Chapters explore related models, so a premise introduced in one chapter applies elsewhere only where the code uses it.

| Sections | Chapter | Central question |
| --- | --- | --- |
| 1–6 | [Disagreement and value](docs/01-foundations.md) | What connects a judgement, a standard and a reason for action? |
| 7–14 | [Agency and identity](docs/02-agency.md) | When does concern for a future self extend to a stranger? |
| 15–18 | [Suffering and relief](docs/03-experience.md) | Who has a reason to relieve someone else's suffering? |
| 19–25 | [Normative authority](docs/04-normativity.md) | Does giving reasons commit us to moral reasons? |
| 26–33 | [Social choice](docs/05-social-choice.md) | Which rankings survive changes in welfare measurement? |
| 34–38 | [Aggregation](docs/06-aggregation.md) | Can enough small harms outweigh one severe harm? |
| 39–47 | [Population ethics](docs/07-population.md) | How does creating a life differ from improving one? |
| 48–53 | [Relief and life boundaries](docs/08-lives.md) | When can joy compensate for pain across lives? |

For a numerical example, start with the [three welfare distributions](docs/05-social-choice.md). For the latest result, see [the grouping theorem](MoralObjectivity/Lives/LifeBoundaries.lean). It characterizes exactly when merging experiences into a single life preserves rank for nonempty worlds.

## Build and verify

With Lean and Lake available through [elan](https://github.com/leanprover/elan), run the following commands. The [toolchain file](lean-toolchain) selects Lean 4.8.0. There are no external Lean dependencies.

```sh
git clone https://github.com/joselson/moral-objectivity.git
cd moral-objectivity
lake build
lake env lean scripts/Audit.lean
```

The expected audit message is `Checked 333 theorems without axiom dependencies.`

[The audit](scripts/Audit.lean) walks the modules imported by [MoralObjectivity.lean](MoralObjectivity.lean). It rejects project axiom declarations and checks transitive dependencies of source theorems using Lean's own axiom collector. It skips structure projections and generated helpers without source ranges. A theorem can pass this check while still requiring substantial hypotheses. Read its parameters and the fields of any supplied structures to see those commitments.

Use `import MoralObjectivity` to access the full library, or import a single module as above. To extend the investigation, add a focused module under [MoralObjectivity](MoralObjectivity), import it in the root file, document its assumptions and include a counterexample or a consistency witness where possible.
