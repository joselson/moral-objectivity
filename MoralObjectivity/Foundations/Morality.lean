/-! # Ideal disagreement and evaluator invariance -/

namespace Morality

/- 1. Can ideal disagreement settle the question of objectivity? -/

-- A case includes all relevant circumstances of the action.
-- Changing the evaluator leaves those circumstances fixed.
variable {Case Perspective : Type}

-- T p c means that the verdict "permissible" is true at p for c.
-- J p c means that p judges c permissible after ideal reflection.
def Objective (T : Perspective → Case → Prop) : Prop :=
  ∀ p q c, T p c ↔ T q c

def Disagree (J : Perspective → Case → Prop) : Prop :=
  ∃ p q c, J p c ∧ ¬ J q c

-- The controversial bridge between ideal judgment and moral truth.
def Exact (J T : Perspective → Case → Prop) : Prop :=
  ∀ p c, J p c ↔ T p c

theorem not_objective {J T : Perspective → Case → Prop}
    (disagreement : Disagree J) (bridge : Exact J T) :
    ¬ Objective T := by
  obtain ⟨p, q, c, yes, no⟩ := disagreement
  intro obj
  have tp : T p c := (bridge p c).mp yes
  have tq : T q c := (obj p q c).mp tp
  exact no ((bridge q c).mpr tq)

-- The same argument can be read as a challenge to the bridge.
theorem not_exact {J T : Perspective → Case → Prop}
    (disagreement : Disagree J) (obj : Objective T) :
    ¬ Exact J T :=
  fun bridge => not_objective disagreement bridge obj

-- One case, two perspectives, identical judgments in both models.
def judgment (p : Bool) (_ : Unit) : Prop := p = true

theorem opposed : Disagree judgment :=
  ⟨true, false, (), rfl, by unfold judgment; decide⟩

-- Model 1. The truth tracks the evaluator's judgment.
theorem relative_model : ¬ Objective judgment :=
  not_objective opposed (fun _ _ => Iff.rfl)

-- Model 2. The case is permissible for both. One evaluator is mistaken.
def fixedTruth (_ : Bool) (_ : Unit) : Prop := True

theorem fixed_objective : Objective fixedTruth :=
  fun _ _ _ => Iff.rfl

-- Even ideal disagreement alone does not entail non-objectivity.
theorem counterexample :
    ¬ (∀ J T : Bool → Unit → Prop, Disagree J → ¬ Objective T) :=
  fun h => h judgment fixedTruth opposed fixed_objective

end Morality
