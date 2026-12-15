# Does arguing for a view commit us to moral reasons?

## 19–21. Inference and self-defeat

[Reasoning.lean](../MoralObjectivity/Normativity/Reasoning.lean) starts with modus ponens. If I accept a premise and an implication but reject the conclusion, I can restore closure either by accepting the conclusion or by withdrawing the premise. Requiring me to keep both premises removes the second option.

What if someone says, “There are no objective reasons”? In this model, objective evidence for a claim is itself an epistemic reason. A denial of all such reasons therefore cannot be both true and objectively supported. The theorem `true_without_support` explains why this leaves its truth alone open.

Now narrow the claim to moral reasons. A model with epistemic support and no moral reasons satisfies the narrower denial. The theorem `classification` identifies exactly which denials undermine themselves among the theses represented here.

The stronger argument uses `Parity`. If moral reasons are absent, epistemic reasons must also be absent. Grant epistemic reasons and parity, and a denial of moral reasons becomes untenable. With decidability, `parity_realism` derives a moral reason. The further claim that there is a binding duty needs separate support.

## 22–24. Whom does the practice bind?

[Reciprocity.lean](../MoralObjectivity/Normativity/Reciprocity.lean) distinguishes demanding an answer from being entitled to one. Rules that place participants on equal terms can secure reciprocity within a discussion. To extend this result, specify who is represented and how recognition in a forum carries over to standing outside it.

In `standing_iff_voice`, every rule satisfying those two requirements grants someone standing precisely when that person is represented somewhere. A proxy can represent a person who never speaks. Participation alone leaves others outside the argument.

[Inquiry.lean](../MoralObjectivity/Normativity/Inquiry.lean) applies the same test to occasions. If a norm binds whenever someone inquires, its universal scope follows from that premise alone exactly when inquiry is unavoidable across the specified occasions. Whether the norm has authority independent of goals is a separate question.

## 25. When do descriptions constrain verdicts?

[Determination.lean](../MoralObjectivity/Normativity/Determination.lean) lets `facts d` select descriptions and `A d n` say which normative interpretations fit a description. The theorem `no_new_consequences_iff` gives a precise test.

> Every purely normative consequence already holds for all interpretations if and only if every interpretation still fits at least one description satisfying the facts.

Take the claim “this interpretation fits some admissible description”. It follows by construction. If it holds universally, every interpretation survives. In the other direction, a surviving witness for each interpretation lets us apply any consequence to it.

If two interpretations disagree at the very same description, `surviving_disagreement` shows why adding more facts true of that description cannot settle the dispute. A substantive rule linking facts to verdicts could exclude one interpretation.
