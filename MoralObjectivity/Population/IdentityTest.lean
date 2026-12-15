import MoralObjectivity.Population.Procreation

/-! # Anonymity and replacement across possible futures -/

namespace IdentityTest

open Procreation

/- 47. Identity test. At most one new person exists; everything else
   is fixed. Two possible labels distinguish WHO would be created.
   Renaming both options is weaker than replacing one possible person
   by a different person with the very same welfare in one option. -/

inductive Life where
  | bad | flat | good (n : Nat)

abbrev Plan := Option (Bool × Life)
abbrev Order := Plan → Plan → Prop

def child (i : Bool) (n : Nat) : Plan := some (i,.good n)

def forget : Plan → Future
  | none => .absent
  | some (_, .bad) => .miserable
  | some (_, .flat) => .neutral
  | some (_, .good n) => .happy n

def swap : Plan → Plan
  | none => none
  | some (i,l) => some (!i,l)

def Anonymous (r : Order) := ∀ x y, r x y ↔ r (swap x) (swap y)
def Replaceable (r : Order) :=
  ∀ x y u v, forget x = forget u → forget y = forget v → (r x y ↔ r u v)

def isBetter (r : Order) (x y : Plan) := r x y ∧ ¬ r y x
def transitive (r : Order) := ∀ x y z, r x y → r y z → r x z
def improves (r : Order) := ∀ i m n, m < n → isBetter r (child i m) (child i n)
def asymmetricCreation (r : Order) :=
  (∀ i, isBetter r (some (i,.bad)) none) ∧
  ∀ i n, ¬ isBetter r none (child i n) ∧ ¬ isBetter r (child i n) none

-- Preserve the whole previous partial ranking, ignoring labels.
def byLife (x y : Plan) := partialLE (forget x) (forget y)

theorem forget_swap (x : Plan) : forget x = forget (swap x) := by
  rcases x with _ | ⟨i,l⟩
  · rfl
  · cases l <;> rfl

theorem replaceable_life : Replaceable byLife := by
  intro x y u v a b
  unfold byLife
  rw [a,b]

theorem replacement_implies_anonymity {r : Order} (h : Replaceable r) : Anonymous r :=
  fun x y => h _ _ _ _ (forget_swap x) (forget_swap y)

theorem life_model :
    transitive byLife ∧ Anonymous byLife ∧ Replaceable byLife ∧
    improves byLife ∧ asymmetricCreation byLife :=
  ⟨fun _ _ _ => partial_trans _ _ _, replacement_implies_anonymity replaceable_life,
   replaceable_life,fun _ => partial_higher,fun _ => ⟨trivial,fun h => h⟩,
   fun _ _ => ⟨fun h => h.1,fun h => h.1⟩⟩

-- A distinct, person-specific standard. A move ending in no birth may
-- answer a bad-life complaint. A move between births requires the same
-- claimant to exist in both. This rule is deliberately incomplete.
def continuity (x y : Plan) : Prop :=
  match x,y with
  | some (i,_), some (j,_) => i = j
  | none, some _ => False
  | _, none => True

def byPerson (x y : Plan) := byLife x y ∧ continuity x y

theorem continuity_trans (x y z : Plan) :
    continuity x y → continuity y z → continuity x z := by
  rcases x with _ | ⟨i,l⟩ <;> rcases y with _ | ⟨j,m⟩ <;>
    rcases z with _ | ⟨k,n⟩ <;> intro a b <;>
    first | exact trivial | exact False.elim a | exact False.elim b | exact Eq.trans a b

theorem continuity_swap (x y : Plan) : continuity x y ↔ continuity (swap x) (swap y) := by
  rcases x with _ | ⟨i,l⟩ <;> rcases y with _ | ⟨j,m⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · change i = j ↔ (!i) = (!j)
    constructor
    · exact congrArg Bool.not
    · intro eq
      have twice : ∀ a : Bool, (!(!a)) = a := by intro a; cases a <;> rfl
      exact (twice i).symm.trans ((congrArg Bool.not eq).trans (twice j))

theorem person_model :
    transitive byPerson ∧ Anonymous byPerson ∧
    improves byPerson ∧ asymmetricCreation byPerson := by
  refine ⟨fun x y z a b => ⟨life_model.1 _ _ _ a.1 b.1,
    continuity_trans x y z a.2 b.2⟩, ?_, ?_, ?_⟩
  · intro x y
    exact and_congr (life_model.2.1 x y) (continuity_swap x y)
  · intro i m n lt
    have h := life_model.2.2.2.1 i m n lt
    exact ⟨⟨h.1,rfl⟩,fun back => h.2 back.1⟩
  · exact ⟨fun _ => ⟨⟨trivial,trivial⟩,fun h => h.1⟩,
      fun _ _ => ⟨fun h => h.1.1,fun h => h.1.1⟩⟩

-- Substituting a different person in just ONE alternative extends the
-- same-person improvement principle to a nonidentity comparison.
theorem nonidentity {r : Order} (replace : Replaceable r) (pareto : improves r)
    (i j : Bool) {m n : Nat} (lt : m < n) :
    isBetter r (child i m) (child j n) := by
  obtain ⟨yes,no⟩ := pareto i m n lt
  exact ⟨(replace (child i m) (child i n) (child i m) (child j n) rfl rfl).mp yes,
    fun rev => no ((replace (child j n) (child i m) (child i n) (child i m) rfl rfl).mp rev)⟩

-- A precise disagreement despite identical treatment of noncreation,
-- names, and improvements to the same person.
theorem decisive_case :
    isBetter byLife (child true 0) (child false 1) ∧
    ¬ byPerson (child true 0) (child false 1) ∧
    ¬ byPerson (child false 1) (child true 0) ∧ ¬ Replaceable byPerson := by
  have blocked : ¬ byPerson (child true 0) (child false 1) := by
    intro h
    have eq : true = false := h.2
    cases eq
  have reverse : ¬ byPerson (child false 1) (child true 0) := by
    intro h
    have eq : false = true := h.2
    cases eq
  exact ⟨nonidentity replaceable_life life_model.2.2.2.1 _ _ (Nat.lt_succ_self _),
    blocked, reverse, fun rep => blocked
      (nonidentity rep person_model.2.2.1 _ _ (Nat.lt_succ_self _)).1⟩

end IdentityTest
