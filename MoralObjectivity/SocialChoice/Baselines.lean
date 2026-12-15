import MoralObjectivity.SocialChoice.Welfare

/-! # Independent origins and units of welfare -/

namespace Baselines

/- 30. Labeled people and different baselines.
   Switch to a weaker common core before varying assumptions: a complete
   transitive ranking, anonymity, and strict Pareto improvement.
   The earlier growth/equity requirements are not presumed here.
   At no point do we treat a change to one person's absolute score in
   isolation as a rescaling. A scale applies across both alternatives. -/
abbrev Profile := Nat × Nat
def flip (x : Profile) : Profile := (x.2, x.1)
def add (x z : Profile) : Profile := (x.1 + z.1, x.2 + z.2)
def total (x : Profile) := x.1 + x.2

structure Order where
  le : Profile → Profile → Prop
  complete : ∀ x y, le x y ∨ le y x
  trans : ∀ x y z, le x y → le y z → le x z
  anon : ∀ x y, le x y ↔ le (flip x) (flip y)
  pareto : ∀ x y, x.1 ≤ y.1 → x.2 ≤ y.2 → (x.1 < y.1 ∨ x.2 < y.2) →
    le x y ∧ ¬ le y x

-- Swapping two recipients never changes social rank. This follows
-- from completeness and simultaneous relabeling, even for one outcome.
theorem indifferent (r : Order) (x : Profile) : r.le x (flip x) := by
  rcases r.complete x (flip x) with h | h
  · exact h
  · exact (r.anon x (flip x)).mpr h

def IndependentOrigins (r : Order) : Prop :=
  ∀ x y z, r.le x y ↔ r.le (add x z) (add y z)

-- If x and y have equal totals, a single common vector z makes their
-- translated profiles mirror images. Apply anonymity, then undo z.
theorem equal_totals {r : Order} (orig : IndependentOrigins r)
    {x y : Profile} (eq : total x = total y) : r.le x y := by
  let z : Profile := (y.2,x.1)
  have mirror : add y z = flip (add x z) := by
    change (y.1+y.2, y.2+x.1) = (x.2+x.1, x.1+y.2)
    unfold total at eq
    rw [← eq, Nat.add_comm x.2 x.1, Nat.add_comm y.2 x.1]
  apply (orig x y z).mpr
  rw [mirror]
  exact indifferent _ _

theorem strict_totals {r : Order} (orig : IndependentOrigins r)
    {x y : Profile} (lt : total x < total y) : r.le x y ∧ ¬ r.le y x := by
  let a : Profile := (total x,0)
  let b : Profile := (total y,0)
  have ab := r.pareto a b (Nat.le_of_lt lt) (Nat.le_refl _) (Or.inl lt)
  have xa : total x = total a := rfl
  have yb : total y = total b := rfl
  exact ⟨r.trans x a y (equal_totals orig xa)
           (r.trans a b y ab.1 (equal_totals orig yb.symm)),
    fun back => ab.2 (r.trans b y a (equal_totals orig yb.symm)
      (r.trans y x a back (equal_totals orig xa)))⟩

theorem total_unique {r : Order} (orig : IndependentOrigins r) (x y : Profile) :
    r.le x y ↔ total x ≤ total y := by
  constructor
  · exact fun h => Nat.le_of_not_lt (fun lt => (strict_totals orig lt).2 h)
  · intro h
    rcases Nat.lt_or_eq_of_le h with lt | eq
    · exact (strict_totals orig lt).1
    · exact equal_totals orig eq

-- Existence witness.
def utilitarian : Order where
  le x y := total x ≤ total y
  complete _ _ := Nat.le_total _ _
  trans _ _ _ := Nat.le_trans
  anon x y := by
    change x.1+x.2 ≤ y.1+y.2 ↔ x.2+x.1 ≤ y.2+y.1
    rw [Nat.add_comm x.1 x.2,Nat.add_comm y.1 y.2]
  pareto x y a b strict := by
    have lt : total x < total y := by
      rcases strict with first | second
      · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right first x.2)
          (Nat.add_le_add (Nat.le_refl y.1) b)
      · exact Nat.lt_of_le_of_lt (Nat.add_le_add a (Nat.le_refl x.2))
          (Nat.add_lt_add_left second y.1)
    exact ⟨Nat.le_of_lt lt,Nat.not_le.mpr lt⟩

theorem total_add (x z : Profile) : total (add x z) = total x + total z :=
  Nat.add_add_add_comm _ _ _ _

theorem utilitarian_origins : IndependentOrigins utilitarian := by
  intro x y z
  change total x ≤ total y ↔ total (add x z) ≤ total (add y z)
  rw [total_add,total_add,Nat.add_comm (total x) (total z),
      Nat.add_comm (total y) (total z)]
  exact (Welfare.cancel_prefix _).symm

-- Even ONE strict equalizing transfer is incompatible with the above.
theorem equity_conflict {r : Order} (orig : IndependentOrigins r) :
    ¬ (r.le (2,6) (3,5) ∧ ¬ r.le (3,5) (2,6)) :=
  fun wins => wins.2 (equal_totals orig rfl)

/- 31. Independent units: even doubling just the first person's scale
   conflicts with the common core. Origins need not change at all. -/
def doubleFirst (x : Profile) : Profile := (2 * x.1,x.2)

theorem doubling_impossible (r : Order) :
    ¬ (∀ x y, r.le x y ↔ r.le (doubleFirst x) (doubleFirst y)) := by
  intro invariant
  have first : r.le (2,0) (0,1) :=
    (invariant (1,0) (0,1)).mp (indifferent r (1,0))
  have second : r.le (0,1) (1,0) := indifferent r (0,1)
  have strict := r.pareto (1,0) (2,0) (by decide) (by decide)
    (Or.inl (by decide))
  exact strict.2 (r.trans _ _ _ first second)

theorem independent_units_impossible (r : Order) :
    ¬ (∀ k m : Nat, 0 < k → 0 < m → ∀ x y,
      r.le x y ↔ r.le (k*x.1,m*x.2) (k*y.1,m*y.2)) := by
  intro all
  apply doubling_impossible r
  intro x y
  have h := all 2 1 (by decide) (by decide) x y
  rw [Nat.one_mul,Nat.one_mul] at h
  exact h

end Baselines
