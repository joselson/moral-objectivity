# How far does concern for agency extend?

## 7–8. Does acting now commit me to acting forever?

[Plans.lean](../MoralObjectivity/Agency/Plans.lean) models a history in discrete time. Capacity at a later time requires capacity at every earlier time. In this model, a schedule is executable without agency at time `n` exactly when every required personal action occurs before `n` (`Agency.cutoff_iff`).

A last action supplies a boundary. If the task ends at time 5, agency through time 5 suffices. A successful handover can even require giving up control afterwards. Conversely, work requiring personal action arbitrarily late forces uninterrupted capacity.

This gives an identification problem. Pursuing an endless personal task and valuing continued agency can rank every history alike under the original constraints. Allowing delegation creates a test where the two goals diverge.

## 9–10. What if everyone values agency?

[SharedEnds.lean](../MoralObjectivity/Agency/SharedEnds.lean) weakens the free-ends premise from [the first argument](01-foundations.md). For each relevant pair of actions it suffices to find one profile for which no desired end favours the proposed move. The profile may vary with the pair.

Imagine two lighting settings. Both preserve control equally well. Two agents can care about retaining control yet prefer different lighting for their projects. The common end gives neither setting an advantage. The local test still needs a defence for every ranked pair.

[OtherAgents.lean](../MoralObjectivity/Agency/OtherAgents.lean) asks whether equal treatment under relabelling extends that reason to others. “Each agent protects their own control” survives swapping names. A principle connecting one person's reasons to another's agency is still needed.

## 11–14. Is a stranger like my distant future self?

[PersonalIdentity.lean](../MoralObjectivity/Agency/PersonalIdentity.lean) makes the relevant similarity explicit. A prudent rule cares about all specified future selves. A feature-respecting rule treats matching cases alike. Under these constraints, `forced_iff_match` shows that concern for a recipient is forced exactly when the recipient matches some future self on the chosen feature.

* With direct psychological links as the sole feature, a distant successor and a stranger can both lack a direct link. Prudence then extends concern to the stranger.
* Include a chain of continuity and the two can come apart. The chain reaches the successor while excluding the stranger.
* Branching into two successors can force concern for both while leaving outsiders unprotected.

[ConcernWeights.lean](../MoralObjectivity/Agency/ConcernWeights.lean) replaces yes-or-no concern with natural-number weights. With monotonicity in the number of links, a future self with zero links can force a positive minimum for everyone. `positive_but_partial` still permits unequal weights.

**Open question.** Which features may legitimately distinguish a stranger from a future self, and what would justify equal weight once both count?
