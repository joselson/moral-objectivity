/-! # Asymmetry, completeness and permissible choices -/

namespace Procreation

/- 43. One possible life, all other lives held fixed. These are mutually
   exclusive alternatives before a creation decision. The model says
   nothing about ending a life or about anyone's actual prospects.
   An absent person is not assigned a welfare score.

   The binary claims below concern that life alone, with no side effects.
   Reasons, value comparisons and permission are modeled separately.

   Background on the asymmetry and complaints:
   https://academic.oup.com/edited-volume/41281/chapter/351599139
   https://doi.org/10.1093/analys/anac103
   The proofs are independent toy models of the issues, not reproductions
   of either author's argument. -/

inductive Future where
  | absent
  | miserable
  | neutral
  | happy (level : Nat) -- happy 0 is the first POSITIVE level

open Future

-- Ordered scores are assigned to existing lives only. The numbers are
-- labels. A miserable life is below neutral. No cardinal scale is used.
def welfare : Future → Option Nat
  | absent => none
  | miserable => some 0
  | neutral => some 1
  | happy n => some (n+2)

def Present (x : Future) := ∃ k, welfare x = some k

def Improves (x y : Future) : Prop :=
  ∃ a b, welfare x = some a ∧ welfare y = some b ∧ a < b

-- A reason relation points from a rejected option to an alternative
-- favoured by a consideration. A reason need not be decisive.
abbrev Rel := Future → Future → Prop

def Asymmetric (reason : Rel) : Prop :=
  reason miserable absent ∧ ∀ n, ¬ reason absent (happy n)

-- Complaints must be grounded in someone present under the challenged
-- option x. A miserable life is allowed to ground a noncomparative
-- objection when the alternative is absence. This is a moral premise.
def Standing (reason : Rel) : Prop := ∀ x y, reason x y → Present x

theorem absent_has_no_standing : ¬ Present absent := by
  rintro ⟨k,h⟩
  cases h

theorem from_standing {reason : Rel} (standing : Standing reason)
    (bad : reason miserable absent) : Asymmetric reason :=
  ⟨bad,fun _ h => absent_has_no_standing (standing _ _ h)⟩

-- Requiring a comparative gain by the same individual at BOTH
-- endpoints blocks the negative side of the asymmetry as well.
theorem neither_comparison (x : Future) :
    ¬ Improves absent x ∧ ¬ Improves x absent := by
  constructor
  · rintro ⟨a,b,h,_,_⟩; cases h
  · rintro ⟨a,b,_,h,_⟩; cases h

theorem comparative_only_fails {reason : Rel}
    (requiresGain : ∀ x y, reason x y → Improves x y) : ¬ Asymmetric reason :=
  fun h => (neither_comparison miserable).2 (requiresGain _ _ h.1)

theorem standing_alone_insufficient :
    Standing (fun _ _ => False) ∧ ¬ Asymmetric (fun _ _ => False) :=
  ⟨fun _ _ h => False.elim h, fun h => h.1⟩

/- 44. If reasons are tied to the ranking of worlds.
   r x y means y is at least as good as x. Strict improvement
   requires weak comparison in one direction and failure in reverse.
   A tie requires BOTH directions; a gap requires NEITHER. -/

def Strict (r : Rel) (x y : Future) := r x y ∧ ¬ r y x
def Gap (r : Rel) (x y : Future) := ¬ r x y ∧ ¬ r y x
def Tied (r : Rel) (x y : Future) := r x y ∧ r y x
def Trans (r : Rel) := ∀ x y z, r x y → r y z → r x z
def Higher (r : Rel) := ∀ m n, m < n → Strict r (happy m) (happy n)

-- Unlike "no duty to create", this denies a strict improvement.
def NoPositiveGain (r : Rel) := ∀ n, ¬ Strict r absent (happy n)
def NoPositiveLoss (r : Rel) := ∀ n, ¬ Strict r (happy n) absent

theorem bridge_to_value {r reason : Rel} (asym : Asymmetric reason)
    (bridge : ∀ x y, Strict r x y → reason x y) : NoPositiveGain r :=
  fun n win => asym.2 n (bridge _ _ win)

-- A local result. Even with neither completeness nor an infinite scale,
-- if the higher option is not a strict gain, absence cannot be weakly
-- below the lower one. Otherwise strict preference propagates.
theorem local_obstruction {r : Rel} {low high : Future}
    (trans : Trans r) (better : Strict r low high)
    (noGain : ¬ Strict r absent high) : ¬ r absent low := by
  intro weak
  exact noGain ⟨trans _ _ _ weak better.1,
    fun rev => better.2 (trans _ _ _ rev weak)⟩

theorem no_two_ties {r : Rel} {low high : Future}
    (trans : Trans r) (better : Strict r low high)
    (tie : Tied r absent low) : ¬ Tied r absent high :=
  fun other => better.2 (trans _ _ _ other.2 tie.1)

-- Every happy life in this model has a strictly better possible version.
-- Completeness only for absence vs that life suffices for the first
-- implication; no assumption orders absence against all possible goods.
theorem no_weak_gain {r : Rel} (trans : Trans r) (higher : Higher r)
    (noGain : NoPositiveGain r) (n : Nat) : ¬ r absent (happy n) :=
  local_obstruction trans (higher n (n+1) (Nat.lt_succ_self _)) (noGain _)

theorem comparable_forces_loss {r : Rel}
    (trans : Trans r) (higher : Higher r) (noGain : NoPositiveGain r)
    (n : Nat) (cmp : r absent (happy n) ∨ r (happy n) absent) :
    Strict r (happy n) absent := by
  have blocked := no_weak_gain trans higher noGain n
  exact ⟨cmp.resolve_left blocked,blocked⟩

theorem optionality_forces_gap {r : Rel}
    (trans : Trans r) (higher : Higher r)
    (noGain : NoPositiveGain r) (noLoss : NoPositiveLoss r) (n : Nat) :
    Gap r absent (happy n) := by
  have blocked := no_weak_gain trans higher noGain n
  exact ⟨blocked,fun rev => noLoss n ⟨rev,blocked⟩⟩

-- A bounded domain changes only the top case. Here the two available
-- happy lives are happy 0 and happy 1, and the latter ties with absence.
def capped : Future → Nat
  | miserable => 0
  | neutral => 1
  | happy n => 2+n
  | absent => 3

def cappedLE (x y : Future) := capped x ≤ capped y

theorem bounded_top :
    Trans cappedLE ∧ Strict cappedLE (happy 0) (happy 1) ∧
    Tied cappedLE absent (happy 1) ∧ Strict cappedLE (happy 0) absent :=
  ⟨fun _ _ _ => Nat.le_trans,
   ⟨by exact (by decide : 2 ≤ 3),fun h => (by decide : ¬ 3 ≤ 2) h⟩,
   ⟨Nat.le_refl _,Nat.le_refl _⟩,
   ⟨by exact (by decide : 2 ≤ 3),fun h => (by decide : ¬ 3 ≤ 2) h⟩⟩

/- 45. A consistency witness for the incomplete solution. Absence and
   the neutral life are distinct. Misery lies below absence. All
   existing lives are compared according to the given welfare order. -/
def partialLE : Rel
  | absent, absent => True
  | absent, _ => False
  | miserable, _ => True
  | neutral, neutral => True
  | neutral, happy _ => True
  | neutral, _ => False
  | happy n, happy m => n ≤ m
  | happy _, _ => False

theorem partial_refl (x : Future) : partialLE x x := by
  cases x <;> first | exact trivial | exact Nat.le_refl _

theorem partial_trans : Trans partialLE := by
  intro x y z
  cases x <;> cases y <;> cases z <;> intro a b <;>
    first | exact False.elim a | exact False.elim b | exact trivial | exact Nat.le_trans a b

theorem partial_higher : Higher partialLE :=
  fun _ _ h => ⟨Nat.le_of_lt h,Nat.not_le.mpr h⟩

theorem partial_model :
    Trans partialLE ∧ Higher partialLE ∧ Strict partialLE miserable absent ∧
    (∀ n, Gap partialLE absent (happy n)) :=
  ⟨partial_trans,partial_higher,⟨trivial,fun h => h⟩,fun _ => ⟨fun h => h,fun h => h⟩⟩

-- In this model, and only by this specification, strict superiority
-- is also the entire reason relation. The witness verifies compatibility.
theorem partial_standing : Standing (Strict partialLE) := by
  intro x y h
  cases x with
  | absent =>
    cases y with
    | absent => exact False.elim (h.2 trivial)
    | miserable | neutral | happy _ => exact False.elim h.1
  | miserable => exact ⟨0,rfl⟩
  | neutral => exact ⟨1,rfl⟩
  | happy n => exact ⟨n+2,rfl⟩

theorem partial_asymmetry : Asymmetric (Strict partialLE) :=
  from_standing partial_standing ⟨trivial,fun h => h⟩

/- 46. Choice and reasons. A menu is any collection of feasible futures.
   First theory: permit the undominated futures of the partial order.
   Second theory: use a complete order but allow a prerogative to decline
   creation. It is an exception to maximizing, not a denial that higher
   welfare is better. The two theories give the SAME permissible choices
   for every menu in this domain. -/

def score : Future → Nat
  | absent => 1
  | miserable => 0
  | neutral => 1
  | happy n => n+2

def completeLE (x y : Future) := score x ≤ score y

theorem complete_model :
    Trans completeLE ∧ (∀ x y, completeLE x y ∨ completeLE y x) ∧
    Higher completeLE ∧ Strict completeLE miserable absent ∧
    (∀ n, Strict completeLE absent (happy n)) := by
  refine ⟨fun _ _ _ => Nat.le_trans,fun _ _ => Nat.le_total _ _,?_,?_,?_⟩
  · intro m n h
    have lt := Nat.add_lt_add_right h 2
    exact ⟨Nat.le_of_lt lt,Nat.not_le.mpr lt⟩
  · exact ⟨Nat.zero_le _,Nat.not_le.mpr (Nat.lt_succ_self 0)⟩
  · intro n
    have lt : 1 < n+2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
    exact ⟨Nat.le_of_lt lt,Nat.not_le.mpr lt⟩

theorem strict_complete (x y : Future) :
    Strict completeLE x y ↔ score x < score y :=
  ⟨fun h => Nat.lt_of_not_ge h.2, fun h => ⟨Nat.le_of_lt h,Nat.not_le.mpr h⟩⟩

-- For every decision to create, both theories agree on exactly which
-- alternatives strictly defeat it. They differ when assessing absence.
theorem equal_defeaters {x : Future} (born : x ≠ absent) (y : Future) :
    Strict partialLE x y ↔ Strict completeLE x y := by
  cases x with
  | absent => exact False.elim (born rfl)
  | miserable =>
    cases y with
    | absent | neutral =>
      exact ⟨fun _ => complete_model.2.2.2.1,fun _ => ⟨trivial,fun h => h⟩⟩
    | miserable =>
      exact ⟨fun h => False.elim (h.2 trivial),
        fun h => False.elim (h.2 (Nat.le_refl _))⟩
    | happy n =>
      exact ⟨fun _ => ⟨Nat.zero_le _, Nat.not_le.mpr (Nat.zero_lt_succ _)⟩,
        fun _ => ⟨trivial,fun h => h⟩⟩
  | neutral =>
    cases y with
    | absent =>
      exact ⟨fun h => False.elim h.1,fun h => False.elim (h.2 (Nat.le_refl _))⟩
    | miserable =>
      exact ⟨fun h => False.elim h.1,fun h => False.elim (h.2 (Nat.zero_le _))⟩
    | neutral =>
      exact ⟨fun h => False.elim (h.2 trivial),fun h => False.elim (h.2 (Nat.le_refl _))⟩
    | happy n =>
      exact ⟨fun _ => complete_model.2.2.2.2 n,fun _ => ⟨trivial,fun h => h⟩⟩
  | happy m =>
    cases y with
    | absent | neutral =>
      exact ⟨fun h => False.elim h.1,fun h =>
        False.elim (h.2 (complete_model.2.2.2.2 m).1)⟩
    | miserable =>
      exact ⟨fun h => False.elim h.1,fun h => False.elim (h.2 (Nat.zero_le _))⟩
    | happy n =>
      constructor
      · intro h
        exact complete_model.2.2.1 m n (Nat.lt_of_not_ge h.2)
      · intro h
        exact partial_higher m n
          (Nat.lt_of_not_ge (fun rev => h.2 (Nat.add_le_add_right rev 2)))

abbrev Menu := Future → Prop

def Undominated (r : Rel) (menu : Menu) (x : Future) : Prop :=
  ∀ y, menu y → ¬ Strict r x y

def PermittedPartial (menu : Menu) (x : Future) :=
  menu x ∧ Undominated partialLE menu x

def PermittedComplete (menu : Menu) (x : Future) :=
  menu x ∧ (x = absent ∨ Undominated completeLE menu x)

theorem identical_permissions (menu : Menu) (x : Future) :
    PermittedPartial menu x ↔ PermittedComplete menu x := by
  constructor
  · rintro ⟨hx,ok⟩
    refine ⟨hx,?_⟩
    cases x with
    | absent => exact Or.inl rfl
    | miserable | neutral | happy _ =>
      exact Or.inr (fun y hy strict => ok y hy
        ((equal_defeaters (by intro eq; cases eq) y).mpr strict))
  · rintro ⟨hx,prerogative⟩
    refine ⟨hx,?_⟩
    cases x with
    | absent =>
      exact fun _ _ win => absent_has_no_standing (partial_standing _ _ win)
    | miserable | neutral | happy _ =>
      have best := prerogative.resolve_left (by intro eq; cases eq)
      exact fun y hy strict => best y hy
        ((equal_defeaters (by intro eq; cases eq) y).mp strict)

theorem decline_permitted (menu : Menu) (available : menu absent) :
    PermittedPartial menu absent ∧ PermittedComplete menu absent :=
  ⟨(identical_permissions _ _).mpr ⟨available,Or.inl rfl⟩,⟨available,Or.inl rfl⟩⟩

theorem happier_if_creating (menu : Menu) {m n : Nat}
    (better : m < n) (available : menu (happy n)) :
    ¬ PermittedPartial menu (happy m) ∧ ¬ PermittedComplete menu (happy m) := by
  have blocked : ¬ PermittedPartial menu (happy m) :=
    fun h => h.2 _ available (partial_higher _ _ better)
  exact ⟨blocked,fun h => blocked ((identical_permissions _ _).mpr h)⟩

-- Infinite-menu caveat: if the only options are positive lives
-- without a maximum, both procedures return an empty choice set.
theorem unbounded_menu (menu : Menu) (all : ∀ n, menu (happy n)) (n : Nat) :
    ¬ PermittedComplete menu (happy n) :=
  (happier_if_creating menu (Nat.lt_succ_self n) (all _)).2

end Procreation
