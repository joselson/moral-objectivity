import MoralObjectivity.SocialChoice.Symmetry

/-! # Risk, separability and weighted costs -/

namespace Aggregation

/- 34. Whose risk? A discrete test of the Harsanyi argument.

   Inputs are two nonnegative integer burdens. Higher means worse.
   They are stylized personal disutilities, NOT raw clinical ratings.
   The social cost F of a realized pair is normalized by F(0,0)=0.
   A fair lottery between two pairs is evaluated by EXPECTED social
   cost. We compare twice that expectation, so no division is needed.
   This last assumption is substantive: a social evaluator who values
   the procedural fairness of the draw itself may reject it.

   Background on Harsanyi and the Diamond/Broome objections:
   https://plato.stanford.edu/entries/economic-justice/
   Pain scales: https://pubmed.ncbi.nlm.nih.gov/37851363/
   Within- and between-person EEG: https://doi.org/10.1371/journal.pbio.3003948
   The philosophical results do not depend on these empirical studies. -/

abbrev Cost := Nat → Nat → Nat

def Normalized (F : Cost) : Prop := F 0 0 = 0

-- Reassign the second person's outcomes across the two states.
-- Each individual's full personal lottery remains unchanged.
def IgnorePairing (F : Cost) : Prop :=
  ∀ a b c d, F a b + F c d = F a d + F c b

-- Each person may have their own nonlinear function.
def Separable (F : Cost) : Prop :=
  ∃ g h : Nat → Nat, ∀ a b, F a b = g a + h b

theorem separate_axes {F : Cost} (zero : Normalized F)
    (pairing : IgnorePairing F) (a b : Nat) :
    F a b = F a 0 + F 0 b := by
  have eq := pairing a b 0 0
  rw [zero,Nat.add_zero] at eq
  exact eq

theorem separable_iff {F : Cost} (zero : Normalized F) :
    IgnorePairing F ↔ Separable F := by
  constructor
  · intro h
    exact ⟨fun a => F a 0, F 0, separate_axes zero h⟩
  · rintro ⟨g,h,rep⟩ a b c d
    rw [rep,rep,rep,rep,Nat.add_add_add_comm (g a) (h b) (g c) (h d),
      Nat.add_add_add_comm (g a) (h d) (g c) (h b), Nat.add_comm (h b) (h d)]

-- Compare a shared shock to exactly one person suffering.
def Together (F : Cost) (n : Nat) := F 0 0 + F n n
def Apart (F : Cost) (n : Nat) := F 0 n + F n 0

theorem identical_risks_tie {F : Cost} (h : IgnorePairing F) (n : Nat) :
    Together F n = Apart F n := h 0 0 n n

-- The two personal lotteries below have identical marginal distributions.
-- An evaluator can penalize inequality or simultaneous exposure. The
-- models simply witness opposite rankings, without a strict Pareto axiom.
def spreadPenalty (x y : Nat) : Nat := x + y + (x - y) + (y - x)
def overlapPenalty (x y : Nat) : Nat := x + y + x*y

theorem pairing_can_matter :
    Together spreadPenalty 2 < Apart spreadPenalty 2 ∧
    Apart overlapPenalty 2 < Together overlapPenalty 2 ∧
    ¬ IgnorePairing spreadPenalty ∧ ¬ IgnorePairing overlapPenalty := by
  have a : Together spreadPenalty 2 < Apart spreadPenalty 2 := by decide
  have b : Apart overlapPenalty 2 < Together overlapPenalty 2 := by decide
  exact ⟨a,b,fun h => Nat.ne_of_lt a (identical_risks_tie h 2),
    fun h => Nat.ne_of_lt b (identical_risks_tie h 2).symm⟩

/- 35. Stronger premise: only individual expected disutilities matter.
   Same means now suffice even if a person's risk distribution changes.
   This is a restricted two-person integer version, not the general
   expected-utility representation theorem. -/

def SameMeans (F : Cost) : Prop :=
  ∀ a b c d x y z w,
    a + c = x + z → b + d = y + w →
    F a b + F c d = F x y + F z w

def Weighted (F : Cost) : Prop :=
  ∃ p q : Nat, ∀ x y, F x y = p*x + q*y

theorem means_implies_pairing {F : Cost} (h : SameMeans F) : IgnorePairing F :=
  fun a b c d => h a b c d a d c b rfl (Nat.add_comm b d)

-- A certain (a+c,b+d) in one state and zero in the other has the
-- same personal means as the lottery over (a,b) and (c,d).
theorem vector_additive {F : Cost} (zero : Normalized F) (h : SameMeans F)
    (a b c d : Nat) : F (a+c) (b+d) = F a b + F c d := by
  have eq := h (a+c) (b+d) 0 0 a b c d rfl rfl
  rw [zero,Nat.add_zero] at eq
  exact eq

theorem axes_linear {F : Cost} (zero : Normalized F) (h : SameMeans F) (n : Nat) :
    F n 0 = F 1 0 * n ∧ F 0 n = F 0 1 * n := by
  induction n with
  | zero => exact ⟨zero,zero⟩
  | succ n ih =>
    constructor
    · exact (vector_additive zero h n 0 1 0).trans
        ((congrArg (fun t => t + F 1 0) ih.1).trans (Nat.mul_succ _ _).symm)
    · exact (vector_additive zero h 0 n 0 1).trans
        ((congrArg (fun t => t + F 0 1) ih.2).trans (Nat.mul_succ _ _).symm)

theorem representation {F : Cost} (zero : Normalized F) (h : SameMeans F)
    (x y : Nat) : F x y = F 1 0 * x + F 0 1 * y := by
  rw [separate_axes zero (means_implies_pairing h) x y,
    (axes_linear zero h x).1, (axes_linear zero h y).2]

theorem weighted_iff {F : Cost} (zero : Normalized F) :
    SameMeans F ↔ Weighted F := by
  constructor
  · exact fun h => ⟨_,_,representation zero h⟩
  · rintro ⟨p,q,rep⟩ a b c d x y z w ac bd
    rw [rep,rep,rep,rep,Nat.add_add_add_comm (p*a) (q*b) (p*c) (q*d),
      Nat.add_add_add_comm (p*x) (q*y) (p*z) (q*w),
      ← Nat.mul_add,← Nat.mul_add,← Nat.mul_add,← Nat.mul_add,ac,bd]

-- A single extra symmetry condition on a shared unit forces equal weights.
theorem equal_weights {F : Cost} (zero : Normalized F) (h : SameMeans F)
    (unitEq : F 1 0 = F 0 1) (x y : Nat) : F x y = F 1 0 * (x+y) := by
  rw [representation zero h x y,← unitEq,Nat.mul_add]

-- Positive social cost for a single unit rules out the constant-zero rule.
theorem utilitarian_order {F : Cost} (zero : Normalized F) (h : SameMeans F)
    (unitEq : F 1 0 = F 0 1) (positive : 0 < F 1 0) (a b c d : Nat) :
    F a b ≤ F c d ↔ a+b ≤ c+d := by
  rw [equal_weights zero h unitEq a b,equal_weights zero h unitEq c d]
  exact Symmetry.reflects_le (f := fun t => F 1 0 * t)
    (fun _ _ lt => Nat.mul_lt_mul_of_pos_left lt positive) _ _

-- The stronger premise is essential. Squaring already given burdens
-- adds a second layer of severity sensitivity to the social evaluator.
def quadratic (a b : Nat) := a*a + b*b

theorem nonlinear_separation :
    Normalized quadratic ∧ IgnorePairing quadratic ∧ ¬ SameMeans quadratic := by
  have zero : Normalized quadratic := rfl
  refine ⟨zero, (separable_iff zero).mpr ⟨fun a => a*a, fun b => b*b, fun _ _ => rfl⟩, ?_⟩
  intro means
  have impossible : 4 = 2 := means 0 0 2 0 1 0 1 0 rfl rfl
  cases impossible

-- Even with unequal weights, the equal split cannot have strictly
-- smaller cost than BOTH ways of concentrating the same total burden.
theorem equity_conflict {F : Cost} (h : SameMeans F) (n : Nat) :
    ¬ (F n n < F (n+n) 0 ∧ F n n < F 0 (n+n)) := by
  rintro ⟨left,right⟩
  have eq := h n n n n (n+n) 0 0 (n+n) rfl (Nat.zero_add _).symm
  have lt := Nat.lt_trans (Nat.add_lt_add_right left (F n n))
    (Nat.add_lt_add_left right (F (n+n) 0))
  exact Nat.ne_of_lt lt eq

end Aggregation
