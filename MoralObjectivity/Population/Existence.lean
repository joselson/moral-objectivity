/-! # Existence and same-person comparisons -/

namespace Existence

/- 42. Person-affecting constraints. Worlds are alternative possible
   histories, not successive moments. None denotes absence. Some 0 is
   an existing life at level zero. "Gains" is strictly comparative:
   the very same person exists at both endpoints and fares better.
   We do not settle whether noncomparative benefits also make sense.
   Background: https://plato.stanford.edu/entries/nonidentity-problem/ -/

variable {Person : Type}
abbrev World (Person : Type) := Person → Option Nat

def Gains (x y : World Person) (p : Person) : Prop :=
  ∃ a b, x p = some a ∧ y p = some b ∧ a < b

def Preserved (x y : World Person) : Prop :=
  ∀ p a, x p = some a → y p = some a

theorem no_comparative_gain {x y : World Person} (same : Preserved x y) :
    ¬ ∃ p, Gains x y p := by
  rintro ⟨p,a,b,before,after,lt⟩
  have eq := Option.some.inj ((same p a before).symm.trans after)
  exact Nat.ne_of_lt lt eq

-- One unchanged resident and a possible newcomer; no empty world.
def base : World Bool := fun p => if p then none else some 10
def withChild (a : Nat) : World Bool := fun p => if p then some a else some 10

theorem same_resident (a : Nat) : Preserved base (withChild a) := by
  intro p v h
  cases p with
  | false => exact h
  | true => cases h

theorem absent_is_not_zero :
    ¬ Gains base (withChild 2) true ∧ Gains (withChild 0) (withChild 2) true :=
  ⟨fun h => no_comparative_gain (same_resident 2) ⟨true,h⟩,
   ⟨0,2,rfl,rfl,by decide⟩⟩

abbrev Rule := World Bool → World Bool → Prop
def Better (r : Rule) (x y : World Bool) := r x y ∧ ¬ r y x
def Narrow (r : Rule) : Prop :=
  ∀ x y, Better r x y → ∃ p, Gains x y p

-- Just three comparisons. No aggregation, transfers, anonymity,
-- completeness or numerical score for nonexistence.
theorem three_worlds {r : Rule}
    (trans : ∀ x y z, r x y → r y z → r x z)
    (addition : r base (withChild 1))
    (pareto : Better r (withChild 1) (withChild 2)) :
    Better r base (withChild 2) ∧ ¬ Narrow r := by
  have win : Better r base (withChild 2) :=
    ⟨trans _ _ _ addition pareto.1, fun back => pareto.2 (trans _ _ _ back addition)⟩
  exact ⟨win, fun narrow => no_comparative_gain (same_resident 2) (narrow _ _ win)⟩

-- A narrow theory retaining transitivity and Pareto MUST withhold the
-- weak addition verdict. It need not say that the addition is worse.
theorem must_withhold {r : Rule} (narrow : Narrow r)
    (trans : ∀ x y z, r x y → r y z → r x z)
    (pareto : Better r (withChild 1) (withChild 2)) :
    ¬ r base (withChild 1) :=
  fun addition => (three_worlds trans addition pareto).2 narrow

-- A partial-order witness. Fixed identities, componentwise improvements.
def preservesOrRaises : Option Nat → Option Nat → Prop
  | none, none => True
  | some a, some b => a ≤ b
  | _, _ => False

def samePeople (x y : World Bool) : Prop :=
  ∀ p, preservesOrRaises (x p) (y p)

theorem single_trans (a b c : Option Nat) :
    preservesOrRaises a b → preservesOrRaises b c → preservesOrRaises a c := by
  cases a <;> cases b <;> cases c <;> intro h g <;>
    first | exact False.elim h | exact False.elim g | exact trivial | exact Nat.le_trans h g

theorem single_gain (a b : Option Nat) (ok : preservesOrRaises a b) :
    preservesOrRaises b a ∨ (∃ i j, a = some i ∧ b = some j ∧ i < j) := by
  cases a with
  | none =>
    cases b with
    | none => exact Or.inl trivial
    | some _ => exact False.elim ok
  | some i =>
    cases b with
    | none => exact False.elim ok
    | some j =>
      rcases Nat.lt_or_eq_of_le (show i ≤ j from ok) with lt | eq
      · exact Or.inr ⟨i,j,rfl,rfl,lt⟩
      · exact Or.inl (Nat.le_of_eq eq.symm)

theorem partial_solution :
    Narrow samePeople ∧
    (∀ x y z, samePeople x y → samePeople y z → samePeople x z) ∧
    Better samePeople (withChild 1) (withChild 2) ∧
    ¬ samePeople base (withChild 1) ∧ ¬ samePeople (withChild 1) base := by
  refine ⟨?_,fun _ _ _ h g p => single_trans _ _ _ (h p) (g p),
    ⟨?_,fun back => (by decide : ¬ 2 ≤ 1) (back true)⟩,
    fun h => h true,fun h => h true⟩
  · intro x y win
    rcases single_gain _ _ (win.1 true) with t | gain
    · rcases single_gain _ _ (win.1 false) with f | gain
      · exact False.elim (win.2 (by intro p; cases p; exact f; exact t))
      · exact ⟨false,gain⟩
    · exact ⟨true,gain⟩
  · intro p
    cases p
    · exact Nat.le_refl 10
    · exact (by decide : 1 ≤ 2)

end Existence
