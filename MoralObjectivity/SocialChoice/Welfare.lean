import MoralObjectivity.Normativity.Determination

/-! # Unanimous comparisons under growth and equity -/

namespace Welfare

/- 26. A constrained test with two people.
   Both receive nonnegative integer welfare on the same cardinal scale.
   Record the lower level and the total. The higher level is uniquely
   determined. Thus names never enter. Anonymity and welfare as the
   entire basis of comparison are modeling commitments.
   Background: https://plato.stanford.edu/entries/social-choice/

   x ⪯ y means y is at least as good as x, socially. We require
   completeness and transitivity, and two strict improvements:
     * higher total at the same minimum
     * higher minimum at the same total (an equalizing transfer).
   We give an exact characterization over ALL feasible pairs. -/

structure Outcome where
  low : Nat
  total : Nat
  feasible : low + low ≤ total

theorem same_outcome {x y : Outcome} (l : x.low = y.low) (t : x.total = y.total) :
    x = y := by
  cases x
  cases y
  cases l
  cases t
  rfl

abbrev Relation := Outcome → Outcome → Prop
def Strict (r : Relation) (x y : Outcome) : Prop := r x y ∧ ¬ r y x

structure Ranking where
  le : Relation
  complete : ∀ x y, le x y ∨ le y x
  trans : ∀ x y z, le x y → le y z → le x z
  growth : ∀ x y, x.low = y.low → x.total < y.total → Strict le x y
  equity : ∀ x y, x.total = y.total → x.low < y.low → Strict le x y

-- Generic lexicographic machinery. Larger numbers are better.
def Lex (a b c d : Nat) : Prop := a < c ∨ (a = c ∧ b ≤ d)

theorem lex_first {a b c d : Nat} (h : Lex a b c d) : a ≤ c := by
  rcases h with lt | ⟨eq,_⟩
  · exact Nat.le_of_lt lt
  · exact Nat.le_of_eq eq

theorem lex_complete (a b c d : Nat) : Lex a b c d ∨ Lex c d a b := by
  rcases Nat.lt_trichotomy a c with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases Nat.le_total b d with bd | db
    · exact Or.inl (Or.inr ⟨h,bd⟩)
    · exact Or.inr (Or.inr ⟨h.symm,db⟩)
  · exact Or.inr (Or.inl h)

theorem lex_trans {a b c d e f : Nat} (x : Lex a b c d) (y : Lex c d e f) :
    Lex a b e f := by
  rcases x with lt | ⟨eq,bd⟩
  · exact Or.inl (Nat.lt_of_lt_of_le lt (lex_first y))
  · subst c
    rcases y with lt | ⟨eq,df⟩
    · exact Or.inl lt
    · exact Or.inr ⟨eq,Nat.le_trans bd df⟩

theorem first_wins {a b c d : Nat} (lt : a < c) :
    Lex a b c d ∧ ¬ Lex c d a b :=
  ⟨Or.inl lt, fun back => Nat.not_le.mpr lt (lex_first back)⟩

theorem second_wins {a b c d : Nat} (eq : a = c) (lt : b < d) :
    Lex a b c d ∧ ¬ Lex c d a b := by
  refine ⟨Or.inr ⟨eq, Nat.le_of_lt lt⟩, ?_⟩
  subst c
  rintro (back | ⟨_,back⟩)
  · exact Nat.lt_irrefl _ back
  · exact Nat.not_le.mpr lt back

-- Leximin for two persons. Equal minima are resolved by the total.
def floorFirst : Ranking where
  le x y := Lex x.low x.total y.low y.total
  complete _ _ := lex_complete _ _ _ _
  trans _ _ _ := lex_trans
  growth _ _ eq lt := second_wins eq lt
  equity _ _ _ lt := first_wins lt

-- Total welfare first, with the higher minimum breaking ties.
def sumFirst : Ranking where
  le x y := Lex x.total x.low y.total y.low
  complete _ _ := lex_complete _ _ _ _
  trans _ _ _ := lex_trans
  growth _ _ _ lt := first_wins lt
  equity _ _ eq lt := second_wins eq lt

theorem refl (r : Ranking) (x : Outcome) : r.le x x :=
  (r.complete x x).elim id id

theorem growWeak (r : Ranking) (x y : Outcome)
    (same : x.low = y.low) (inc : x.total ≤ y.total) : r.le x y := by
  rcases Nat.lt_or_eq_of_le inc with h | h
  · exact (r.growth x y same h).1
  · rw [same_outcome same h]
    exact refl r _

theorem equityWeak (r : Ranking) (x y : Outcome)
    (same : x.total = y.total) (inc : x.low ≤ y.low) : r.le x y := by
  rcases Nat.lt_or_eq_of_le inc with h | h
  · exact (r.equity x y same h).1
  · rw [same_outcome h same]
    exact refl r _

def DominatedBy (x y : Outcome) : Prop :=
  x.low ≤ y.low ∧ x.total ≤ y.total

-- The intermediate distribution first increases the total without
-- raising the minimum. Then redistribute at that new total.
theorem dominance (r : Ranking) {x y : Outcome} (h : DominatedBy x y) :
    r.le x y := by
  let z : Outcome := ⟨x.low, y.total, Nat.le_trans x.feasible h.2⟩
  exact r.trans x z y (growWeak r x z rfl h.2) (equityWeak r z y rfl h.1)

theorem unanimous_iff (x y : Outcome) :
    (∀ r : Ranking, r.le x y) ↔ DominatedBy x y := by
  constructor
  · intro all
    exact ⟨lex_first (all floorFirst), lex_first (all sumFirst)⟩
  · exact fun h r => dominance r h

-- A strict improvement on at least one dimension with no loss on
-- the other is enough for unanimous STRICT preference as well.
theorem strict_dominance (r : Ranking) {x y : Outcome}
    (h : DominatedBy x y) (different : x ≠ y) : Strict r.le x y := by
  refine ⟨dominance r h, ?_⟩
  intro back
  let z : Outcome := ⟨x.low, y.total, Nat.le_trans x.feasible h.2⟩
  rcases Nat.lt_or_eq_of_le h.2 with inc | eq
  · exact (r.growth x z rfl inc).2
      (r.trans z y x (equityWeak r z y rfl h.1) back)
  · rcases Nat.lt_or_eq_of_le h.1 with higher | same
    · exact (r.equity x y eq higher).2 back
    · exact different (same_outcome same eq)

theorem unanimous_strict_iff (x y : Outcome) :
    (∀ r : Ranking, Strict r.le x y) ↔ DominatedBy x y ∧ x ≠ y := by
  constructor
  · intro all
    refine ⟨(unanimous_iff x y).mp (fun r => (all r).1), ?_⟩
    intro eq
    subst y
    exact (all floorFirst).2 (refl _ _)
  · exact fun h r => strict_dominance r h.1 h.2

-- The two explicit rankings disagree whenever the minimum rises
-- and total welfare falls. Both are defined on every feasible outcome.
theorem opposing_priorities {x y : Outcome} (lo : x.low < y.low)
    (sum : y.total < x.total) :
    Strict floorFirst.le x y ∧ Strict sumFirst.le y x :=
  ⟨first_wins lo, first_wins sum⟩

-- A = (2,6), B = (3,3), C = (3,5). A -> C is a pure transfer.
def A : Outcome := ⟨2,8,by decide⟩
def B : Outcome := ⟨3,6,by decide⟩
def C : Outcome := ⟨3,8,by decide⟩

theorem example_conflict : Strict floorFirst.le A B ∧ Strict sumFirst.le B A :=
  opposing_priorities (by decide) (by decide)

theorem example_consensus (r : Ranking) : Strict r.le A C ∧ Strict r.le B C :=
  ⟨r.equity A C rfl (by decide), r.growth B C rfl (by decide)⟩

-- A uniform consequence of the abstract theorem in section 25.
-- Facts about the pair can be arbitrarily specific, even complete.
-- A theory that rules out one of the rankings is a stronger background.
theorem no_description_settles (facts : Outcome × Outcome → Prop)
    (actual : facts (A,B)) :
    ¬ Determination.Entails facts (fun _ (_ : Ranking) => True)
      (fun p r => r.le p.1 p.2) ∧
    ¬ Determination.Entails facts (fun _ (_ : Ranking) => True)
      (fun p r => ¬ r.le p.1 p.2) :=
  Determination.surviving_disagreement (d := (A,B)) (A := fun _ _ => True) (m := floorFirst) (n := sumFirst)
    (v := fun p : Outcome × Outcome => fun r : Ranking => r.le p.1 p.2)
    trivial trivial example_conflict.1.1 example_conflict.2.2 facts actual


/- 27. Sensitivity test. Lexicographic priority is not needed for the
   disagreement above. Assign a finite extra weight k to the lower
   welfare level in addition to its ordinary contribution to the total.
   The natural number k counts additional units of total welfare
   equivalent to one extra unit at the minimum, total held fixed. -/

def score (k : Nat) (x : Outcome) : Nat := x.total + k * x.low

def weighted (k : Nat) (positive : 0 < k) : Ranking where
  le x y := score k x ≤ score k y
  complete _ _ := Nat.le_total _ _
  trans _ _ _ := Nat.le_trans
  growth x y same higher := by
    have lt : score k x < score k y := by
      unfold score
      rw [same]
      exact Nat.add_lt_add_right higher _
    exact ⟨Nat.le_of_lt lt, Nat.not_le.mpr lt⟩
  equity x y same higher := by
    have lt : score k x < score k y := by
      unfold score
      rw [same]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left higher positive) _
    exact ⟨Nat.le_of_lt lt, Nat.not_le.mpr lt⟩

-- For A=(2,6) and B=(3,3), score(B) minus score(A) is k minus 2.
-- Normalize the sums instead of using truncated subtraction.
theorem scores_normalized (k : Nat) :
    score k A = (6 + k * 2) + 2 ∧ score k B = (6 + k * 2) + k := by
  constructor
  · change (6 + 2) + k * 2 = (6 + k * 2) + 2
    rw [Nat.add_assoc, Nat.add_comm 2 (k * 2), ← Nat.add_assoc]
  · change 6 + k * (2+1) = (6 + k * 2) + k
    rw [Nat.mul_succ, Nat.add_assoc]

theorem cancel_prefix (k : Nat) {m n : Nat} :
    k + m ≤ k + n ↔ m ≤ n := by
  constructor
  · intro h
    exact Nat.le_of_not_lt (fun lt => Nat.not_lt_of_ge h (Nat.add_lt_add_left lt k))
  · exact fun h => Nat.add_le_add (Nat.le_refl k) h

theorem finite_threshold (k : Nat) (positive : 0 < k) :
    ((weighted k positive).le A B ↔ 2 ≤ k) ∧
    ((weighted k positive).le B A ↔ k ≤ 2) := by
  change (score k A ≤ score k B ↔ _) ∧ (score k B ≤ score k A ↔ _)
  rw [(scores_normalized k).1, (scores_normalized k).2]
  exact ⟨cancel_prefix _,cancel_prefix _⟩

theorem finite_disagreement :
    Strict (weighted 1 (by decide)).le B A ∧
    Strict (weighted 3 (by decide)).le A B :=
  ⟨⟨by change 9 ≤ 10; decide, by change ¬ 10 ≤ 9; decide⟩,
   ⟨by change 14 ≤ 15; decide, by change ¬ 15 ≤ 14; decide⟩⟩

end Welfare
