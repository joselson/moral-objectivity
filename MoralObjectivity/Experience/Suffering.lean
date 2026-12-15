/-! # Sensation, aversion and choice -/

namespace Suffering

/- 15. Aversion, experience, choice and reasons.

   Scope: one kind of suffering, an unpleasant conscious episode.
   We do not assume all bodily sensations or all suffering fit this model.
   "averse" means some first-order desire for relief, however weak.
   "stop" is a choice having other consequences too. A normative reason
   in favour of relief need not be decisive or psychologically motivating.

   Background: M. Brady, Painfulness, desire, and the Euthyphro dilemma
   https://eprints.gla.ac.uk/135993/
   P. Rainville et al., on intensity and unpleasantness, and desire for relief
   https://pubmed.ncbi.nlm.nih.gov/9252330/
   https://pubmed.ncbi.nlm.nih.gov/16289802/
   The definitions below are alternative hypotheses, not clinical findings. -/

structure Episode where
  sensation : Bool
  unpleasant : Bool
  averse : Bool

-- Two competing analyses in a domain of conscious episodes.
def Felt (e : Episode) : Prop := e.sensation = true ∧ e.unpleasant = true
def WantsRelief (e : Episode) : Prop := e.averse = true
def Relational (e : Episode) : Prop := e.sensation = true ∧ WantsRelief e

-- This is true by construction. It cannot settle which analysis fits.
theorem relational_requires_aversion (e : Episode) :
    Relational e → WantsRelief e := fun h => h.2

-- No hypothesis about possible experience is implicit in a record.
-- This is a logically well-formed assignment, not a human case report.
def disputed : Episode := ⟨true, true, false⟩

theorem formal_separation : Felt disputed ∧ ¬ WantsRelief disputed :=
  ⟨⟨rfl, rfl⟩, by intro h; cases h⟩

-- The exact question is whether such an assignment is admissible.
-- All three fields of this simplified record are fixed by the witness.
theorem admissibility_test (possible : Episode → Prop) :
    (∃ e, possible e ∧ Felt e ∧ ¬ WantsRelief e) ↔ possible disputed := by
  constructor
  · rintro ⟨⟨s,u,a⟩, ok, ⟨hs,hu⟩, ha⟩
    change s = true at hs
    change u = true at hu
    subst s
    subst u
    cases a with
    | false => exact ok
    | true => exact False.elim (ha rfl)
  · intro ok
    exact ⟨disputed, ok, formal_separation⟩

-- A choice between two packages. Stopping brings relief. Continuing
-- brings a project benefit instead. The units are toy preference scores.
structure Tradeoff where
  relief : Nat
  project : Nat

def Averse (t : Tradeoff) : Prop := 0 < t.relief
def Continue (t : Tradeoff) : Prop := t.relief < t.project
def PreferCostlessRelief (t : Tradeoff) : Prop := t.project < t.project + t.relief

-- If all other consequences remain identical and the scoring model
-- is additive, a strict preference for the relieved option detects aversion.
theorem matched_choice (t : Tradeoff) : PreferCostlessRelief t ↔ Averse t := by
  unfold PreferCostlessRelief Averse
  exact Nat.lt_add_right_iff_pos

theorem same_choice_different_aversion :
    ∃ a b, a.project = b.project ∧ Continue a ∧ Continue b ∧ Averse a ∧ ¬ Averse b :=
  ⟨⟨1,2⟩, ⟨0,2⟩, rfl, Nat.lt_succ_self 1, Nat.zero_lt_succ 1,
   Nat.zero_lt_succ 0, Nat.lt_irrefl 0⟩

/- 16. If unpleasantness and aversion always coincide for the relevant
   sensations, the two candidate rules give identical verdicts. This
   establishes equivalence on a domain, not explanatory priority. -/

def SameVerdicts (possible : Episode → Prop) : Prop :=
  ∀ e, possible e → (Felt e ↔ Relational e)

theorem exact_agreement (possible : Episode → Prop) :
    SameVerdicts possible ↔
      ∀ e, possible e → e.sensation = true →
        (e.unpleasant = true ↔ WantsRelief e) := by
  constructor
  · intro same e ok s
    exact ⟨fun u => ((same e ok).mp ⟨s,u⟩).2,
           fun a => ((same e ok).mpr ⟨s,a⟩).2⟩
  · intro track e ok
    exact ⟨fun h => ⟨h.1, (track e ok h.1).mp h.2⟩,
           fun h => ⟨h.1, (track e ok h.1).mpr h.2⟩⟩

-- The reverse dissociation also matters. Wanting a neutral sensation
-- to cease for unrelated reasons is not the first-order aversion modeled
-- here. The interpretation of the desire has to be fixed in advance.
theorem cannot_distinguish {possible : Episode → Prop}
    (same : SameVerdicts possible) (reason : Episode → Prop) :
    (∀ e, possible e → (reason e ↔ Felt e)) ↔
    (∀ e, possible e → (reason e ↔ Relational e)) :=
  ⟨fun h e ok => (h e ok).trans (same e ok),
   fun h e ok => (h e ok).trans (same e ok).symm⟩

-- If the disputed case is possible, these two strong normative theses
-- conflict. Neither follows from the case by itself.
theorem conflicting_bridges {possible : Episode → Prop}
    (ok : possible disputed) (reason : Episode → Prop)
    (valence : ∀ e, possible e → Felt e → reason e)
    (desire : ∀ e, possible e → reason e → WantsRelief e) : False :=
  formal_separation.2 (desire disputed ok
    (valence disputed ok formal_separation.1))

-- Even if aversion is necessary for suffering, the question of what
-- makes something bad for someone is still open. Swapping the direction
-- of generation makes no difference to the observations in this model.
def fromFeeling (input : Bool) : Episode := ⟨true, input, input⟩
def fromDesire (input : Bool) : Episode := ⟨true, input, input⟩

-- The difference between the two toy mechanisms lies in how they
-- respond to overriding the desire alone. The override may be impossible
-- if desire partly constitutes unpleasantness. No experiment is assumed.
def overrideDesireDownstream (input imposed : Bool) : Episode :=
  ⟨true, input, imposed⟩
def overrideDesireUpstream (_input imposed : Bool) : Episode :=
  ⟨true, imposed, imposed⟩

theorem same_observations_different_predictions :
    (∀ i, fromFeeling i = fromDesire i) ∧
    (∀ i, overrideDesireDownstream i i = fromFeeling i ∧
          overrideDesireUpstream i i = fromDesire i) ∧
    Felt (overrideDesireDownstream true false) ∧
    ¬ Felt (overrideDesireUpstream true false) :=
  ⟨fun _ => rfl, fun _ => ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, fun h => by cases h.2⟩

theorem separating_override_unavailable {possible : Episode → Prop}
    (necessary : ∀ e, possible e → Felt e → WantsRelief e) :
    ¬ possible (overrideDesireDownstream true false) :=
  fun ok => formal_separation.2 (necessary disputed ok formal_separation.1)

end Suffering
