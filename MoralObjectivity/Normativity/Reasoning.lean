/-! # Inference, epistemic commitments and moral denial -/

namespace Reasoning

/- 19. What follows from logic?
   P and Q stand for propositions. A stance records acceptance, not
   truth. Coherence below is only closure for one recognized inference.
   A revision can abandon a premise. It can also retain both premises.
   Background: https://plato.stanford.edu/entries/logic-normative/ -/

structure Stance where
  acceptsP : Prop
  acceptsIf : Prop
  acceptsQ : Prop

def ClosedMP (s : Stance) : Prop :=
  s.acceptsP → s.acceptsIf → s.acceptsQ

def KeepsPremises (s : Stance) : Prop := s.acceptsP ∧ s.acceptsIf

-- At the level of truth the inference is immediate.
theorem valid_mp {P Q : Prop} (hp : P) (hif : P → Q) : Q := hif hp

-- At the level of belief, quantify over admissible revised stances.
def Required (allowed property : Stance → Prop) : Prop :=
  ∀ s, allowed s → property s

theorem conclusion_if_retained {allowed : Stance → Prop}
    (closure : Required allowed ClosedMP)
    (retain : Required allowed KeepsPremises) :
    Required allowed Stance.acceptsQ :=
  fun s ok => closure s ok (retain s ok).1 (retain s ok).2

-- The two repairs of the pattern "accept P and P → Q, withhold Q".
-- Withholding a proposition does not mean accepting its negation.
def inferQ : Stance := ⟨True, True, True⟩
def withdrawP : Stance := ⟨False, True, False⟩

theorem two_repairs :
    ClosedMP inferQ ∧ ClosedMP withdrawP ∧
    KeepsPremises inferQ ∧ ¬ withdrawP.acceptsQ :=
  ⟨fun _ _ => trivial, fun hp _ => hp, ⟨trivial,trivial⟩, fun h => h⟩

theorem closure_alone_insufficient :
    ¬ Required ClosedMP Stance.acceptsQ :=
  fun force => force withdrawP two_repairs.2.1

/- 20. A performative challenge.
   A speaker presents a thesis as objectively supported. The content is
   tested jointly with the claim that at least one objective epistemic
   reason supports this very thesis. That claim may be wrong. Mere
   utterance or valid conditional reasoning does not make it true.

   "Reasons" describes what reasons obtain in a model. These are
   explicitly treated as objective reasons, i.e. ones whose authority
   does not come from endorsement. This is a primitive interpretation,
   not a derivation of independence from mere agreement.

   Related debates:
   https://plato.stanford.edu/entries/habermas/
   https://doi.org/10.1093/acprof:oso/9780199218837.001.0001
   https://doi.org/10.1093/oso/9780198805366.003.0007 -/

inductive Thesis where
  | noReasons | noEpistemic | noMoral | noDuties

structure Reasons where
  evidence : Thesis → Prop     -- a reason to believe this thesis
  elsewhere : Prop              -- epistemic support for any other claim
  moral : Prop                  -- some objective moral reason exists
  duty : Prop                   -- some objective moral duty exists
  dutyReason : duty → moral
  other : Prop                  -- a reason outside the two domains

def Epistemic (r : Reasons) : Prop := (∃ t, r.evidence t) ∨ r.elsewhere
def AnyReason (r : Reasons) : Prop := Epistemic r ∨ r.moral ∨ r.other

def Content (r : Reasons) : Thesis → Prop
  | .noReasons => ¬ AnyReason r
  | .noEpistemic => ¬ Epistemic r
  | .noMoral => ¬ r.moral
  | .noDuties => ¬ r.duty

-- A joint satisfiability test. Evidence is not stipulated to entail truth.
def TrueAndSupported (r : Reasons) (t : Thesis) : Prop :=
  Content r t ∧ r.evidence t

def SelfUndermining (t : Thesis) : Prop :=
  ∀ r, ¬ TrueAndSupported r t

theorem global_undermines : SelfUndermining .noReasons :=
  fun _ h => h.1 (Or.inl (Or.inl ⟨_,h.2⟩))

theorem epistemic_undermines : SelfUndermining .noEpistemic :=
  fun _ h => h.1 (Or.inl ⟨_,h.2⟩)

-- A world with no objective reasons: the global thesis is true in
-- this interpretation but lacks objective epistemic support there.
def empty : Reasons :=
  ⟨fun _ => False, False, False, False, fun h => h, False⟩

theorem true_without_support :
    Content empty .noReasons ∧ ¬ empty.evidence .noReasons := by
  constructor
  · intro h
    rcases h with (⟨_, ev⟩ | elsewhere) | moral | other
    · exact ev
    · exact elsewhere
    · exact moral
    · exact other
  · exact fun h => h

-- The conditional "if someone reasons, they have epistemic reasons"
-- would be a further bridge. An assertion can commit the speaker to
-- something even when that commitment is mistaken.
structure Speech where
  argues : Thesis → Prop
  claimsSupport : Thesis → Prop
  practice : ∀ t, argues t → claimsSupport t

def bold : Speech := ⟨fun _ => True, fun _ => True, fun _ _ => trivial⟩

theorem commitment_can_fail :
    bold.argues .noReasons ∧ bold.claimsSupport .noReasons ∧
    Content empty .noReasons ∧ ¬ empty.evidence .noReasons :=
  ⟨trivial, trivial, true_without_support⟩

-- An objective defence of a thesis incurs two commitments. Without
-- the claim of objective support (e.g. a merely conditional argument)
-- this performative test has no purchase.
def Compatible (s : Speech) (t : Thesis) : Prop :=
  ∃ r, Content r t ∧ (s.claimsSupport t → r.evidence t)

theorem practice_conflict {s : Speech} {t : Thesis}
    (act : s.argues t) (undermines : SelfUndermining t) :
    ¬ Compatible s t := by
  rintro ⟨r, truth, support⟩
  exact undermines r ⟨truth, support (s.practice t act)⟩

-- Here a reason to believe the moral denial is stipulated. This
-- demonstrates logical compatibility, not actual evidence against
-- morality. Even the stronger demand that all the reasons for belief
-- in this toy domain support true propositions is satisfied.
def epistemicOnly : Reasons :=
  ⟨fun t => t = .noMoral, False, False, False, fun h => h, False⟩

theorem moral_denial_model :
    TrueAndSupported epistemicOnly .noMoral ∧
    (∀ t, epistemicOnly.evidence t → Content epistemicOnly t) := by
  refine ⟨⟨fun h => h, rfl⟩, ?_⟩
  intro t eq
  change t = Thesis.noMoral at eq
  subst t
  exact fun h => h

def nonbinding : Reasons :=
  ⟨fun t => t = .noDuties, False, True, False, fun _ => trivial, False⟩

theorem reason_without_duty :
    nonbinding.moral ∧ TrueAndSupported nonbinding .noDuties :=
  ⟨trivial, fun h => h, rfl⟩

-- Exact classification in the restricted language, with no parity
-- axiom. The two positive witnesses also show that a distinction
-- between reasons and obligations is logically possible.
theorem classification (t : Thesis) :
    SelfUndermining t ↔ t = .noReasons ∨ t = .noEpistemic := by
  constructor
  · intro h
    cases t with
    | noReasons => exact Or.inl rfl
    | noEpistemic => exact Or.inr rfl
    | noMoral => exact False.elim (h _ moral_denial_model.1)
    | noDuties => exact False.elim (h _ reason_without_duty.2)
  · rintro (rfl | rfl)
    · exact global_undermines
    · exact epistemic_undermines

/- 21. Two distinct versions of the companions-in-guilt argument.
   A feature shared by moral and epistemic reasons may undermine an
   objection against both. That alone need not establish that either
   domain is populated. -/
variable {Feature : Prop}

theorem shared_objection_fails (r : Reasons)
    (epistemic : Epistemic r) (shared : Epistemic r → Feature) :
    ¬ (Feature → False) := fun objection => objection (shared epistemic)

-- Both kinds of reasons require a feature. Its presence does not
-- guarantee that moral reasons exist.
theorem common_requirement_insufficient :
    ∃ (r : Reasons) (f : Prop), Epistemic r ∧
      (Epistemic r → f) ∧ (r.moral → f) ∧ ¬ r.moral :=
  ⟨epistemicOnly, True, Or.inl ⟨.noMoral,rfl⟩, fun _ => trivial,
    fun _ => trivial, fun h => h⟩

-- Strong existential parity: eliminating morality eliminates epistemic
-- reasons too. This is stronger than sharing a contested feature.
def Parity (r : Reasons) : Prop := ¬ r.moral → ¬ Epistemic r

theorem parity_blocks_denial {r : Reasons} (p : Parity r) :
    ¬ TrueAndSupported r .noMoral :=
  fun h => p h.1 (Or.inl ⟨_,h.2⟩)

theorem parity_double_negation {r : Reasons} (ep : Epistemic r)
    (p : Parity r) : ¬ ¬ r.moral := fun no => p no ep

theorem parity_realism {r : Reasons} [Decidable r.moral]
    (ep : Epistemic r) (p : Parity r) : r.moral := by
  by_cases yes : r.moral
  · exact yes
  · exact False.elim (parity_double_negation ep p yes)

-- Even strong parity plus epistemic reasons need not give a duty.
theorem parity_without_duty :
    Epistemic nonbinding ∧ Parity nonbinding ∧ ¬ nonbinding.duty :=
  ⟨Or.inl ⟨.noDuties,rfl⟩, fun no _ => no trivial, fun h => h⟩

end Reasoning
