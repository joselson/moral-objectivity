import MoralObjectivity.Foundations.Morality
import MoralObjectivity.Foundations.Value

/-! # Instrumental reasons and categorical authority -/

namespace PracticalReasons

/- 5. Does reasoning from an agent's ends imply P5?

Fix a choice between a and b. Vary only the agent's starting ends.
"advances g a b" says that choosing a over b promotes g, allowing
indirect means. "reason p a b" is a reason in favour, possibly outweighed.
A reason to act and a motivation to act are distinct throughout.

The model is deliberately limited to instrumental deliberation. A richer
theory might derive new ends from rational agency itself. -/

variable {Profile Goal Act K : Type}

def HasSupport (wants : Profile → Goal → Prop)
    (advances : Goal → Act → Act → Prop) (p : Profile) (a b : Act) : Prop :=
  ∃ g, wants p g ∧ advances g a b

def Universal (r : Profile → Act → Act → Prop) (a b : Act) : Prop :=
  ∀ p, r p a b

-- Every admissible agent cares about something. Every goal can be the
-- sole end of some admissible agent. The second clause is controversial.
structure FreeEnds (wants : Profile → Goal → Prop) : Prop where
  engaged : ∀ p, ∃ g, wants p g
  single : ∀ g, ∃ p, ∀ h, wants p h ↔ h = g

-- Characterization of support, without any normative assumption.
theorem universal_support_iff
    {wants : Profile → Goal → Prop} (free : FreeEnds wants)
    (advances : Goal → Act → Act → Prop) (a b : Act) :
    Universal (HasSupport wants advances) a b ↔ ∀ g, advances g a b := by
  constructor
  · intro allProfiles g
    obtain ⟨p, only⟩ := free.single g
    obtain ⟨h, desired, promotes⟩ := allProfiles p
    have eq := (only h).mp desired
    exact eq ▸ promotes
  · intro allGoals p
    obtain ⟨g, desired⟩ := free.engaged p
    exact ⟨g, desired, allGoals g⟩

-- Two separate hypotheses. A reason must be able to motivate after
-- sound deliberation. Such motivation must serve an existing end.
-- Neither hypothesis is a theorem of logic.
theorem instrumental_constraint
    {reason canMotivate : Profile → Act → Act → Prop}
    {wants : Profile → Goal → Prop} {advances : Goal → Act → Act → Prop}
    (internalism : ∀ p a b, reason p a b → canMotivate p a b)
    (means : ∀ p a b, canMotivate p a b → HasSupport wants advances p a b) :
    ∀ p a b, reason p a b → HasSupport wants advances p a b :=
  fun p a b hr => means p a b (internalism p a b hr)

-- Local test. A single possible profile with no supporting end suffices.
-- No assumption about indifference, other comparisons or other goals.
theorem test_one_pair
    {reason : Profile → Act → Act → Prop}
    {wants : Profile → Goal → Prop} {advances : Goal → Act → Act → Prop}
    (necessary : ∀ p a b, reason p a b → HasSupport wants advances p a b)
    {a b : Act} (gap : ∃ p, ∀ g, wants p g → ¬ advances g a b) :
    ¬ Universal reason a b := by
  obtain ⟨p, blocked⟩ := gap
  intro allProfiles
  obtain ⟨g, desired, promotes⟩ := necessary p a b (allProfiles p)
  exact blocked g desired promotes

-- An independent standard might be conditional on people's ends.
-- "categorical" explicitly excludes that response. Each authoritative
-- independent standard must yield at least one fixed strict comparison
-- giving every profile a reason. This does not follow from independence.
def Categorical (auth independent : K → Prop)
    (criteria : K → Value.Standard Act)
    (reason : Profile → Act → Act → Prop) : Prop :=
  ∀ k, auth k → independent k →
    ∃ a b, (criteria k).ranks a b ∧ Universal reason a b

-- Target exactly the P5 used in Value.no_objective_comparison.
-- Only a goal that fails to benefit is needed, not a reversed preference.
theorem derive_p5
    {auth independent : K → Prop} {criteria : K → Value.Standard Act}
    {reason : Profile → Act → Act → Prop}
    {wants : Profile → Goal → Prop} {advances : Goal → Act → Act → Prop}
    (categorical : Categorical auth independent criteria reason)
    (necessary : ∀ p a b, reason p a b → HasSupport wants advances p a b)
    (free : FreeEnds wants)
    (limits : ∀ k a b, (criteria k).ranks a b → ∃ g, ¬ advances g a b) :
    ∀ k, auth k → ¬ independent k := by
  intro k hk hi
  obtain ⟨a, b, ranks, universal⟩ := categorical k hk hi
  obtain ⟨g, blocked⟩ := limits k a b ranks
  have supported : Universal (HasSupport wants advances) a b :=
    fun p => necessary p a b (universal p)
  exact blocked ((universal_support_iff free advances a b).mp supported g)

-- The full chain from reasons to the earlier conclusion. Value is
-- represented here only through strict comparisons between actions.
theorem conditional_conclusion
    {auth independent : K → Prop} {criteria : K → Value.Standard Act}
    {reason canMotivate : Profile → Act → Act → Prop}
    {wants : Profile → Goal → Prop} {advances : Goal → Act → Act → Prop}
    {better objective : Act → Act → Prop}
    (ground : ∀ a b, better a b → objective a b →
      ∃ k, auth k ∧ independent k ∧ (criteria k).ranks a b)
    (categorical : Categorical auth independent criteria reason)
    (internalism : ∀ p a b, reason p a b → canMotivate p a b)
    (means : ∀ p a b, canMotivate p a b → HasSupport wants advances p a b)
    (free : FreeEnds wants)
    (limits : ∀ k a b, (criteria k).ranks a b → ∃ g, ¬ advances g a b) :
    ¬ ∃ a b, better a b ∧ objective a b :=
  Value.no_objective_comparison ground
    (derive_p5 categorical (instrumental_constraint internalism means) free limits)

section Examples
-- Two profiles pursue different ends. True and false are also used as
-- names for the two actions. A profile is never empty.
def aims (p g : Bool) : Prop := g = p

theorem free_aims : FreeEnds aims :=
  ⟨fun p => ⟨p, rfl⟩, fun g => ⟨g, fun _ => Iff.rfl⟩⟩

-- Both agents need a working generator for entirely different projects.
-- True = repair it. False = leave it broken. No other effects are modeled.
def power (_ : Bool) (a b : Bool) : Prop := Value.oneRanking.ranks a b

theorem common_means :
    (¬ ∃ g, ∀ p, aims p g) ∧
    Universal (HasSupport aims power) true false := by
  constructor
  · rintro ⟨g, allWant⟩
    have impossible : true = false := (allWant true).symm.trans (allWant false)
    cases impossible
  · exact (universal_support_iff free_aims power true false).mpr
      (fun _ => ⟨rfl, rfl⟩)

-- The same profiles now compete for a room. One needs light, the other
-- darkness. Each switch position advances exactly one end over the other.
def light (g a b : Bool) : Prop := a = g ∧ b ≠ g

theorem no_common_choice (a b : Bool) :
    ¬ Universal (HasSupport aims light) a b := by
  intro h
  have both := (universal_support_iff free_aims light a b).mp h
  have impossible := (both true).1.symm.trans (both false).1
  cases impossible

-- A fixed rule can give different advice when its inputs change.
-- The rule "choose the setting that serves your end" does not change.
-- Whether such a rule has independent moral authority is left open.
theorem conditional_rule :
    (∀ p, ∃ a b, HasSupport aims light p a b) ∧
    ¬ ∃ a b, Universal (HasSupport aims light) a b := by
  constructor
  · intro p
    exact ⟨p, !p, p, rfl, rfl, by cases p <;> decide⟩
  · rintro ⟨a, b, h⟩
    exact no_common_choice a b h

-- A profile-dependent example of authority and the limits premise.
-- Here we stipulate that support confers local authority.
def localAuth (p : Bool) (_ : Unit) : Prop := HasSupport aims light p true false

theorem local_example :
    localAuth true () ∧ ¬ localAuth false () ∧
    (∀ a b, Value.oneRanking.ranks a b → ∃ g, ¬ light g a b) := by
  refine ⟨⟨true, rfl, rfl, by decide⟩, ?_, ?_⟩
  · rintro ⟨g, eq, h, _⟩
    have impossible : true = false := h.trans eq
    cases impossible
  · intro a b ranks
    refine ⟨false, fun h => ?_⟩
    have impossible := ranks.1.symm.trans h.1
    cases impossible
end Examples

/- 6. Keep the evaluator separate from the agent whose ends are at issue.
   The case records the agent's goal and both alternatives. An evaluator
   can change their own preference without changing the agent's goal.
   This tests invariance only. It cannot decide metaphysical grounding. -/
structure Choice where
  agentGoal : Bool
  first : Bool
  second : Bool

def verdict (_evaluator : Bool) (c : Choice) : Prop :=
  HasSupport aims light c.agentGoal c.first c.second

theorem fixed_rule_variable_advice :
    Morality.Objective verdict ∧
    (∀ e, verdict e ⟨true, true, false⟩ ∧ verdict e ⟨false, false, true⟩) ∧
    (¬ ∃ a b, ∀ e p, verdict e ⟨p, a, b⟩) := by
  refine ⟨fun _ _ _ => Iff.rfl, fun _ => ?_, ?_⟩
  · exact ⟨⟨true, rfl, rfl, by decide⟩, ⟨false, rfl, rfl, by decide⟩⟩
  · rintro ⟨a, b, all⟩
    exact no_common_choice a b (all true)

-- An alternative route to the "limits" premise. If each action could
-- itself be someone's sole end, any strict ranking faces an opposing
-- end. This is a substantive freedom of ends assumption.
theorem limits_from_opposing_ends
    (criteria : K → Value.Standard Act)
    (benefit : Goal → Value.Standard Act)
    (rich : ∀ a b : Act, a ≠ b → ∃ g, (benefit g).ranks b a) :
    ∀ k a b, (criteria k).ranks a b → ∃ g, ¬ (benefit g).ranks a b := by
  intro k a b hab
  have distinct : a ≠ b := by
    intro eq
    subst b
    exact (criteria k).irrefl a hab
  obtain ⟨g, hba⟩ := rich a b distinct
  exact ⟨g, fun h => (benefit g).irrefl a
    ((benefit g).transitive a b a h hba)⟩

-- A test of the freedom assumption. Suppose maintaining one's agency is
-- an end shared by all agents. With any distinct goal available, the
-- sole-end assumption for that goal becomes inconsistent.
theorem shared_end_blocks_free_ends
    {wants : Profile → Goal → Prop} {shared other : Goal}
    (common : ∀ p, wants p shared) (distinct : shared ≠ other) :
    ¬ FreeEnds wants := by
  intro free
  obtain ⟨p, only⟩ := free.single other
  exact distinct ((only shared).mp (common p))

end PracticalReasons
