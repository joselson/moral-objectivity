/-! # The authority of norms of inquiry -/

namespace Inquiry

/- 24. Inescapability, success and authority.
   The domain consists of occasions on which an agent might inquire.
   "asks" includes asking whether to inquire. "success" means meeting
   the standards for a successful inquiry; "follows" describes actual
   conformity. "bound" means the standard normatively applies, even
   if the agent violates it. Binding force is not a synonym for success.
   Background: https://plato.stanford.edu/entries/constructivism-metaethics/ -/

variable {Occasion : Type}

def AppliesWithin (asks bound : Occasion → Prop) : Prop :=
  ∀ s, asks s → bound s

def Unavoidable (asks : Occasion → Prop) : Prop := ∀ s, asks s

-- Even questioning the authority of inquiry can be a case of inquiry.
-- This grants application during the challenge, if local authority holds.
theorem challenge_is_local {asks challenge bound : Occasion → Prop}
    (inside : ∀ s, challenge s → asks s)
    (localForce : AppliesWithin asks bound) :
    ∀ s, challenge s → bound s :=
  fun s q => localForce s (inside s q)

-- Exact scope of the inference. The minimal interpretation bound = asks
-- shows why one cannot reach an occasion outside the practice this way.
theorem scope_iff (asks : Occasion → Prop) (s : Occasion) :
    (∀ bound, AppliesWithin asks bound → bound s) ↔ asks s :=
  ⟨fun force => force asks (fun _ x => x), fun hs _ localForce => localForce s hs⟩

theorem universal_scope_iff (asks : Occasion → Prop) :
    (∀ bound, AppliesWithin asks bound → ∀ s, bound s) ↔ Unavoidable asks := by
  constructor
  · intro force s
    exact (scope_iff asks s).mp (fun b h => force b h s)
  · intro all _ h s
    exact h s (all s)

-- A constitutive requirement does not by itself provide local authority.
-- The agent actually succeeds; the necessity premise is nonvacuous.
theorem success_without_authority :
    ∃ asks success follows bound : Unit → Prop,
      Unavoidable asks ∧ success () ∧
      (∀ s, success s → follows s) ∧ ¬ AppliesWithin asks bound :=
  ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => False,
    fun _ => trivial, trivial, fun _ _ => trivial, fun h => h () trivial⟩

-- Fix who is inquiring. Vary only the agent's optional goals.
-- This limited invariance test does not decide metaphysical grounding.
-- A categorical norm can be conditional on circumstances, e.g.
-- binding anyone who is making a claim, whatever their private aims.
variable {Goal : Type}

def GoalIndependent (bound : Occasion → Goal → Prop) : Prop :=
  ∀ s g h, bound s g ↔ bound s h

theorem scoped_but_goal_independent (asks : Occasion → Prop) :
    GoalIndependent (fun s (_ : Goal) => asks s) :=
  fun _ _ _ => Iff.rfl

-- Conversely, if only goal g = true occurs, identical actual verdicts
-- are compatible with different counterfactual dependence on that goal.
def conditionalRule (_ : Unit) (g : Bool) : Prop := g = true
def constantRule (_ : Unit) (_ : Bool) : Prop := True

theorem actual_scope_does_not_decide :
    (∀ s, conditionalRule s true ↔ constantRule s true) ∧
    GoalIndependent constantRule ∧ ¬ GoalIndependent conditionalRule := by
  refine ⟨fun _ => ⟨fun _ => trivial, fun _ => rfl⟩, fun _ _ _ => Iff.rfl, ?_⟩
  intro inv
  have contra : false = true := (inv () true false).mp rfl
  cases contra

-- If g = false is genuinely impossible, this comparison cannot be
-- observed. On a domain with just one goal profile the test is vacuous.
theorem singleton_goal_test (bound : Occasion → Unit → Prop) :
    GoalIndependent bound := by
  intro s g h
  cases g
  cases h
  exact Iff.rfl

end Inquiry
