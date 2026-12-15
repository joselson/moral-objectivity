/-! # Prudence, psychological continuity and fission -/

namespace PersonalIdentity

/- 11. Prudence and concern for strangers

   Fix one deliberator. Each case offers the same costless opportunity
   to avert the same amount of pain at the same future date for one
   recipient. We consider possible lives, not simultaneous stages of
   one actual life. "care x" means there is SOME reason in favour of
   helping x. It says nothing about weight, felt sympathy or duty.

   "future x" is the class already granted a prudential reason.
   "key x" lists the properties allowed to distinguish cases.
   Deciding what to put in the key is a philosophical commitment.
   For background on connectedness, continuity and fission see
   https://plato.stanford.edu/entries/identity-ethics/ §§2–3. -/

variable {Case Feature : Type}

def Prudent (future care : Case → Prop) : Prop :=
  ∀ x, future x → care x

def Respects (key : Case → Feature) (care : Case → Prop) : Prop :=
  ∀ x y, key x = key y → (care x ↔ care y)

-- The weakest concern rule allowed by prudence and the chosen key.
def Covered (future : Case → Prop) (key : Case → Feature) (y : Case) : Prop :=
  ∃ x, future x ∧ key x = key y

theorem covered_prudent (future : Case → Prop) (key : Case → Feature) :
    Prudent future (Covered future key) :=
  fun x hx => ⟨x, hx, rfl⟩

theorem covered_respects (future : Case → Prop) (key : Case → Feature) :
    Respects key (Covered future key) := by
  intro x y eq
  constructor
  · rintro ⟨z, hz, e⟩
    exact ⟨z, hz, e.trans eq⟩
  · rintro ⟨z, hz, e⟩
    exact ⟨z, hz, e.trans eq.symm⟩

-- An exact criterion. If the match is absent, Covered itself is a
-- countermodel. Hence matching is necessary as well as sufficient for
-- logical entailment by these premises, not necessary for kindness.
theorem forced_iff_match (future : Case → Prop) (key : Case → Feature) (y : Case) :
    (∀ care, Prudent future care → Respects key care → care y) ↔
      ∃ x, future x ∧ key x = key y := by
  constructor
  · intro every
    exact every _ (covered_prudent future key) (covered_respects future key)
  · rintro ⟨x, hx, eq⟩ care prudent respects
    exact (respects x y eq).mp (prudent x hx)

theorem universal_iff_coverage (future : Case → Prop) (key : Case → Feature) :
    (∀ care, Prudent future care → Respects key care → ∀ y, care y) ↔
      ∀ y, Covered future key y := by
  constructor
  · intro all y
    exact (forced_iff_match future key y).mp (fun c p r => all c p r y)
  · intro cover c p r y
    exact (forced_iff_match future key y).mpr (cover y) c p r

-- Adding information to the key can only shrink the set of conclusions
-- that prudence forces: coarser descriptions tie more cases together.
theorem forget_feature {Extra : Type} {future : Case → Prop}
    {key : Case → Feature} {y : Case} (forget : Feature → Extra)
    (h : Covered future key y) :
    Covered future (fun x => forget (key x)) y := by
  obtain ⟨x, hx, eq⟩ := h
  exact ⟨x, hx, congrArg forget eq⟩

/- 12. A concrete test. "direct" represents a stipulated psychological
   link such as memory, not all similarity. In this example a path of
   such links is enough to place someone within prudential concern.
   No thesis about numerical identity is built into path composition. -/
inductive Stage where
  | now | middle | distant | stranger
  deriving DecidableEq

open Stage

inductive Link : Stage → Stage → Prop where
  | first : Link now middle
  | second : Link middle distant

inductive Chain : Stage → Stage → Prop where
  | one {x y} : Link x y → Chain x y
  | more {x y z} : Chain x y → Link y z → Chain x z

theorem distant_chain : Chain now distant :=
  .more (.one .first) .second

theorem no_direct_distant : ¬ Link now distant := by
  intro h
  cases h

theorem no_stranger_chain : ¬ Chain now stranger := by
  intro h
  cases h with
  | one e => cases e
  | more _ e => cases e

-- Three possible recipients. In one history the middle stage is
-- the endpoint. In another it connects the present to a later stage.
inductive Recipient where
  | close | remote | unrelated

open Recipient

def linkKey : Recipient → Bool
  | close => true
  | remote | unrelated => false

def endpoint : Recipient → Stage
  | close => middle
  | remote => distant
  | unrelated => stranger

def successor (x : Recipient) : Prop := Chain now (endpoint x)

theorem link_key_correct (x : Recipient) :
    linkKey x = true ↔ Link now (endpoint x) := by
  cases x with
  | close => exact ⟨fun _ => .first, fun _ => rfl⟩
  | remote => exact ⟨(by intro h; cases h),
      fun h => False.elim (no_direct_distant h)⟩
  | unrelated =>
    constructor
    · intro h; cases h
    · intro h; cases h

-- If only direct links can make a difference, the remote successor
-- supplies the otherwise missing case: someone without a direct link.
theorem direct_only_forces_everyone (care : Recipient → Prop)
    (p : Prudent successor care) (r : Respects linkKey care) :
    ∀ x, care x := by
  intro x
  cases x with
  | close => exact p close (.one .first)
  | remote => exact p remote distant_chain
  | unrelated => exact (r remote unrelated rfl).mp (p remote distant_chain)

-- Allowing the causal chain as additional information admits a rule
-- protecting all successors while giving no reason concerning strangers.
-- The rule uses no names, labels of ownership or primitive identity facts.
def richerKey (x : Recipient) : Bool × Prop := (linkKey x, successor x)

theorem continuity_countermodel :
    Prudent successor successor ∧ Respects richerKey successor ∧
    successor remote ∧ ¬ successor unrelated := by
  refine ⟨fun _ h => h, ?_, distant_chain, no_stranger_chain⟩
  intro x y eq
  exact Iff.of_eq (congrArg Prod.snd eq)

-- With continuity available, the unconditional rule also remains open.
theorem richer_key_undecided :
    (∃ c, Prudent successor c ∧ Respects richerKey c ∧ c unrelated) ∧
    (∃ c, Prudent successor c ∧ Respects richerKey c ∧ ¬ c unrelated) :=
  ⟨⟨fun _ => True, fun _ _ => trivial, fun _ _ _ => Iff.rfl, trivial⟩,
   ⟨successor, continuity_countermodel.1, continuity_countermodel.2.1,
     no_stranger_chain⟩⟩

/- 13. Fission. One earlier person has two equally connected but distinct
   successors. Numerical sameness with a given earlier person is unique
   among simultaneous individuals. Reasons can extend beyond that limit. -/
theorem branching {Person : Type} {left right : Person}
    (different : left ≠ right) (samePerson care : Person → Prop)
    (unique : ∀ a b, samePerson a → samePerson b → a = b)
    (symmetry : care left ↔ care right)
    (atLeastOne : care left ∨ care right) :
    care left ∧ care right ∧ ¬ (∀ x, care x → samePerson x) := by
  have l := atLeastOne.elim (fun h => h) symmetry.mpr
  have r := symmetry.mp l
  exact ⟨l, r, fun only => different (unique left right (only left l) (only right r))⟩

-- Equal treatment of the branches alone permits concern for neither.
-- Equal concern for the branches also need not reach an unrelated person.
inductive Branch where
  | left | right | outsider

def follows : Branch → Prop
  | .left | .right => True
  | .outsider => False

theorem two_is_not_everyone :
    (follows .left ↔ follows .right) ∧ follows .left ∧ ¬ follows .outsider :=
  ⟨Iff.rfl, trivial, fun h => h⟩

end PersonalIdentity
