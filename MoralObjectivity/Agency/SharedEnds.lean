import MoralObjectivity.Foundations.Value
import MoralObjectivity.Foundations.PracticalReasons
import MoralObjectivity.Agency.Plans

/-! # Shared ends and local counterexamples to universal support -/

namespace SharedEnds

open PracticalReasons

/- 9. Return to P5. Grant, for argument's sake, a shared terminal end
   of preserving agency. A shared end can favour one alternative only
   if they differ in how well they serve that end.

   Earlier P8 assumed every goal could be someone's sole end. We can
   replace P8 and P9 together with a test for each relevant comparison.
   This local test still needs a defence for each comparison. -/
variable {Profile Goal Act K : Type}

def UnsupportedSomewhere (wants : Profile → Goal → Prop)
    (advances : Goal → Act → Act → Prop) (a b : Act) : Prop :=
  ∃ p, ∀ g, wants p g → ¬ advances g a b

theorem old_assumptions_suffice
    {wants : Profile → Goal → Prop} {advances : Goal → Act → Act → Prop}
    {a b : Act} (free : FreeEnds wants) (limit : ∃ g, ¬ advances g a b) :
    UnsupportedSomewhere wants advances a b := by
  obtain ⟨g, fails⟩ := limit
  obtain ⟨p, only⟩ := free.single g
  refine ⟨p, ?_⟩
  intro h wh
  have eq := (only h).mp wh
  subst h
  exact fails

-- One profile need only block each specific comparison. It need not
-- block every comparison, and agents need not be indifferent to agency.
theorem p5_without_free_ends
    {auth independent : K → Prop} {criteria : K → Value.Standard Act}
    {reason : Profile → Act → Act → Prop}
    {wants : Profile → Goal → Prop} {advances : Goal → Act → Act → Prop}
    (categorical : Categorical auth independent criteria reason)
    (necessary : ∀ p a b, reason p a b → HasSupport wants advances p a b)
    (gap : ∀ k a b, (criteria k).ranks a b →
      UnsupportedSomewhere wants advances a b) :
    ∀ k, auth k → ¬ independent k := by
  intro k hk hi
  obtain ⟨a, b, ranks, all⟩ := categorical k hk hi
  exact test_one_pair necessary (gap k a b ranks) all

-- A common end, plus one distinct project for each agent.
-- Both light settings permit ongoing control. Only the project differs.
inductive End where
  | agency
  | project (setting : Bool)

def wantsBoth (p : Bool) : End → Prop
  | .agency => True
  | .project g => aims p g

def outcome (_setting : Bool) : Agency.History := Agency.ongoing

def advancesBoth : End → Bool → Bool → Prop
  | .agency, a, b => Agency.Always (outcome a) ∧ ¬ Agency.Always (outcome b)
  | .project g, a, b => light g a b

-- Every agent values agency intrinsically by stipulation. Each has
-- a supported choice. Neither setting has universal support.
theorem counterexample_to_needing_free_ends :
    (∀ p, wantsBoth p .agency) ∧
    ¬ FreeEnds wantsBoth ∧
    (∀ p, ∃ a b, HasSupport wantsBoth advancesBoth p a b) ∧
    (∀ a b, UnsupportedSomewhere wantsBoth advancesBoth a b) := by
  refine ⟨fun _ => trivial, ?_, ?_, ?_⟩
  · exact shared_end_blocks_free_ends (shared := End.agency)
      (other := .project true) (fun _ => trivial) (by intro eq; cases eq)
  · intro p
    exact ⟨p, !p, .project p, rfl, rfl, by cases p <;> decide⟩
  · intro a b
    refine ⟨b, ?_⟩
    intro g desired promotes
    cases g with
    | agency => exact promotes.2 (fun _ => trivial)
    | project g =>
      have eq : g = b := desired
      exact promotes.2 eq.symm

-- Conversely, if one option uniquely preserves agency, that shared end
-- gives universal support. It need not settle the overall choice.
theorem shared_advantage
    {wants : Profile → Goal → Prop} {advances : Goal → Act → Act → Prop}
    {g : Goal} {a b : Act} (shared : ∀ p, wants p g)
    (strict : advances g a b) :
    Universal (HasSupport wants advances) a b :=
  fun p => ⟨g, shared p, strict⟩

end SharedEnds
