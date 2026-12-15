import MoralObjectivity.SocialChoice.Welfare

/-! # Welfare rankings under changes of scale -/

namespace Symmetry

open Welfare

/- 28. Which changes of welfare scale leave a comparison unchanged?
   These are two-person results on nonnegative integers. The common
   ordinal case uses the Ranking axioms of §26, including strict equity
   at fixed total. Reporting sorted pairs makes anonymity automatic.
   The later tests use labeled pairs and explicitly state anonymity.
   For the general taxonomy of comparability, see
   https://plato.stanford.edu/entries/social-choice/ §4.3.
   Neither Arrow's nor Harsanyi's full theorem is assumed here. -/

def Increasing (f : Nat → Nat) : Prop := ∀ a b, a < b → f a < f b

theorem reflects_le {f : Nat → Nat} (inc : Increasing f) (a b : Nat) :
    f a ≤ f b ↔ a ≤ b := by
  constructor
  · intro h
    exact Nat.le_of_not_lt (fun lt => Nat.not_lt_of_ge h (inc _ _ lt))
  · intro h
    rcases Nat.lt_or_eq_of_le h with lt | eq
    · exact Nat.le_of_lt (inc _ _ lt)
    · exact Nat.le_of_eq (congrArg f eq)

theorem reflects_eq {f : Nat → Nat} (inc : Increasing f) (a b : Nat) :
    f a = f b ↔ a = b :=
  ⟨fun h => Nat.le_antisymm ((reflects_le inc a b).mp (Nat.le_of_eq h))
    ((reflects_le inc b a).mp (Nat.le_of_eq h.symm)), congrArg f⟩

theorem reflects_lt {f : Nat → Nat} (inc : Increasing f) (a b : Nat) :
    f a < f b ↔ a < b :=
  ⟨fun lt => Nat.lt_of_not_ge (fun le =>
    Nat.not_lt_of_ge ((reflects_le inc b a).mpr le) lt), inc _ _⟩

def pair (a b : Nat) (h : a ≤ b) : Outcome :=
  ⟨a, a+b, Nat.add_le_add (Nat.le_refl _) h⟩

-- A common increasing scale preserves which value is lower.
def Invariant (r : Ranking) (f : Nat → Nat) (inc : Increasing f) : Prop :=
  ∀ (a b c d : Nat) (ab : a ≤ b) (cd : c ≤ d),
    r.le (pair a b ab) (pair c d cd) ↔
    r.le (pair (f a) (f b) ((reflects_le inc a b).mpr ab))
         (pair (f c) (f d) ((reflects_le inc c d).mpr cd))

def Ordinal (r : Ranking) : Prop :=
  ∀ f (inc : Increasing f), Invariant r f inc

theorem floor_pair {a b c d : Nat} (ab : a ≤ b) (cd : c ≤ d) :
    floorFirst.le (pair a b ab) (pair c d cd) ↔ Lex a b c d := by
  change Lex a (a+b) c (c+d) ↔ _
  constructor
  · rintro (lt | ⟨eq,h⟩)
    · exact Or.inl lt
    · subst c
      exact Or.inr ⟨rfl,(cancel_prefix a).mp h⟩
  · rintro (lt | ⟨eq,h⟩)
    · exact Or.inl lt
    · subst c
      exact Or.inr ⟨rfl,(cancel_prefix a).mpr h⟩

theorem floor_ordinal : Ordinal floorFirst := by
  intro f inc a b c d ab cd
  apply Iff.trans (floor_pair ab cd)
  refine Iff.trans ?_ (floor_pair _ _).symm
  constructor
  · rintro (lt | ⟨eq,h⟩)
    · exact Or.inl (inc _ _ lt)
    · exact Or.inr ⟨congrArg f eq, (reflects_le inc b d).mpr h⟩
  · rintro (lt | ⟨eq,h⟩)
    · exact Or.inl ((reflects_lt inc a c).mp lt)
    · exact Or.inr ⟨(reflects_eq inc a c).mp eq, (reflects_le inc b d).mp h⟩

-- Stretch the scale by inserting a gap above the smaller minimum.
-- All levels retain their order. The gap is the original first total.
def gap (cut size t : Nat) : Nat := if t ≤ cut then t else t + size

theorem gap_inc (cut size : Nat) : Increasing (gap cut size) := by
  intro a b lt
  unfold gap
  by_cases hb : b ≤ cut
  · rw [if_pos hb, if_pos (Nat.le_trans (Nat.le_of_lt lt) hb)]
    exact lt
  · rw [if_neg hb]
    by_cases ha : a ≤ cut
    · rw [if_pos ha]
      exact Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _)
    · rw [if_neg ha]
      exact Nat.add_lt_add_right lt _

theorem gap_total {a b c d : Nat} (cd : c ≤ d) (lt : a < c) :
    gap a (a+b) a + gap a (a+b) b ≤ gap a (a+b) c + gap a (a+b) d := by
  have bound : gap a (a+b) b ≤ b + (a+b) := by
    unfold gap
    by_cases h : b ≤ a
    · rw [if_pos h]
      exact Nat.le_add_right _ _
    · rw [if_neg h]
      exact Nat.le_refl _
  have top : a + gap a (a+b) b ≤ (a+b)+(a+b) := by
    rw [Nat.add_assoc a b (a+b)]
    exact Nat.add_le_add (Nat.le_refl a) bound
  unfold gap at *
  rw [if_pos (Nat.le_refl a), if_neg (Nat.not_le.mpr lt),
      if_neg (Nat.not_le.mpr (Nat.lt_of_lt_of_le lt cd))]
  exact Nat.le_trans top (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))

theorem higher_minimum {r : Ranking} (ord : Ordinal r)
    {a b c d : Nat} (ab : a ≤ b) (cd : c ≤ d) (lt : a < c) :
    Strict r.le (pair a b ab) (pair c d cd) := by
  let f := gap a (a+b)
  have inc : Increasing f := gap_inc _ _
  let x := pair (f a) (f b) ((reflects_le inc a b).mpr ab)
  let y := pair (f c) (f d) ((reflects_le inc c d).mpr cd)
  have lo : x.low < y.low := inc _ _ lt
  have dom : DominatedBy x y := ⟨Nat.le_of_lt lo, gap_total cd lt⟩
  have different : x ≠ y := fun e => Nat.ne_of_lt lo (congrArg Outcome.low e)
  have win := strict_dominance r dom different
  exact ⟨(ord f inc a b c d ab cd).mpr win.1,
         fun back => win.2 ((ord f inc c d a b cd ab).mp back)⟩

-- Every feasible distribution has a sorted presentation.
theorem remainder {a t : Nat} (h : a ≤ t) : ∃ b, t = a+b := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨b+1, congrArg Nat.succ hb⟩

theorem present (x : Outcome) : ∃ a b, ∃ h : a ≤ b, x = pair a b h := by
  have base := Nat.le_trans (Nat.le_add_right x.low x.low) x.feasible
  obtain ⟨b,eq⟩ := remainder base
  have ok : x.low ≤ b := (cancel_prefix x.low).mp (eq ▸ x.feasible)
  exact ⟨x.low,b,ok,same_outcome rfl eq⟩

-- Uniqueness of the induced comparison, not syntactic uniqueness.
theorem ordinal_unique {r : Ranking} (ord : Ordinal r) (x y : Outcome) :
    r.le x y ↔ floorFirst.le x y := by
  obtain ⟨a,b,ab,rfl⟩ := present x
  obtain ⟨c,d,cd,rfl⟩ := present y
  rcases Nat.lt_trichotomy a c with lt | eq | gt
  · exact ⟨fun _ => (higher_minimum floor_ordinal ab cd lt).1,
           fun _ => (higher_minimum ord ab cd lt).1⟩
  · subst c
    rcases Nat.le_total b d with h | h
    · have totals := Nat.add_le_add (Nat.le_refl a) h
      exact ⟨fun _ => growWeak _ _ _ rfl totals, fun _ => growWeak _ _ _ rfl totals⟩
    · rcases Nat.lt_or_eq_of_le h with less | same
      · have totals := Nat.add_lt_add_left less a
        exact ⟨fun bad => False.elim ((r.growth (pair a d cd) (pair a b ab) rfl totals).2 bad),
               fun bad => False.elim ((floorFirst.growth (pair a d cd) (pair a b ab) rfl totals).2 bad)⟩
      · subst d
        exact ⟨fun _ => Welfare.refl _ _,fun _ => Welfare.refl _ _⟩
  · exact ⟨fun bad => False.elim ((higher_minimum ord cd ab gt).2 bad),
           fun bad => False.elim ((higher_minimum floor_ordinal cd ab gt).2 bad)⟩

/- 29. A weaker requirement: common units and common origin changes.
   In the integer domain use positive integer multipliers and
   nonnegative shifts. A contrast between two admissible rules
   demonstrates that this requirement leaves comparisons open. -/

def affine (k m t : Nat) := k * t + m

theorem affine_inc {k : Nat} (positive : 0 < k) (m : Nat) :
    Increasing (affine k m) :=
  fun _ _ lt => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left lt positive) m

def CommonAffine (r : Ranking) : Prop :=
  ∀ k m (pos : 0 < k), Invariant r (affine k m) (affine_inc pos m)

theorem affine_total (k m a b : Nat) :
    affine k m a + affine k m b = affine k (m+m) (a+b) := by
  unfold affine
  rw [Nat.mul_add, Nat.add_add_add_comm]

theorem lex_invariance {f g : Nat → Nat} (hf : Increasing f) (hg : Increasing g)
    (a b c d : Nat) : Lex a b c d ↔ Lex (f a) (g b) (f c) (g d) := by
  constructor
  · rintro (lt | ⟨eq,h⟩)
    · exact Or.inl (hf _ _ lt)
    · exact Or.inr ⟨congrArg f eq, (reflects_le hg b d).mpr h⟩
  · rintro (lt | ⟨eq,h⟩)
    · exact Or.inl ((reflects_lt hf a c).mp lt)
    · exact Or.inr ⟨(reflects_eq hf a c).mp eq, (reflects_le hg b d).mp h⟩

theorem sum_affine : CommonAffine sumFirst := by
  intro k m pos a b c d _ _
  change Lex (a+b) a (c+d) c ↔
    Lex (affine k m a + affine k m b) (affine k m a)
      (affine k m c + affine k m d) (affine k m c)
  rw [affine_total,affine_total]
  exact lex_invariance (affine_inc pos (m+m)) (affine_inc pos m) _ _ _ _

theorem affine_disagreement :
    CommonAffine floorFirst ∧ CommonAffine sumFirst ∧
    Strict floorFirst.le A B ∧ Strict sumFirst.le B A :=
  ⟨fun _ _ _ => floor_ordinal _ _, sum_affine, example_conflict⟩

-- A=(2,6) has greater total than B=(3,3). Compressing this conflict
-- to an equal-total comparison needs only one strictly increasing map:
-- keep 2, send 3 to 5 and 6 to 8, using a gap of size 2.
theorem example_ordinal_verdict {r : Ranking} (h : Ordinal r) :
    Strict r.le A B :=
  ⟨(ordinal_unique h _ _).mpr example_conflict.1.1,
   fun rev => example_conflict.1.2 ((ordinal_unique h _ _).mp rev)⟩

end Symmetry
