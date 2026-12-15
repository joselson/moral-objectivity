/-! # Pain, joy and compensation within lives -/

namespace ValueModels

/- 49. Compare possible histories from the outset. The empty history
   contains no people. This concerns rankings only, not actions or
   policies for changing an existing world. A score of zero does not
   identify a neutral experience with an absent person.

   Value here is ordered from worse to better. Numbers are artificial
   common units. Each finite world is a list of individual lives. -/

structure Life where
  joy : Nat
  pain : Nat

abbrev World := List Life
abbrev Order := World → World → Prop

def Strict (r : Order) (x y : World) := r x y ∧ ¬ r y x
def Tie (r : Order) (x y : World) := r x y ∧ r y x
def Complete (r : Order) := ∀ x y, r x y ∨ r y x
def Trans (r : Order) := ∀ x y z, r x y → r y z → r x z

def sumBy (f : Life → Nat) : World → Nat
  | [] => 0
  | x :: xs => f x + sumBy f xs

def J := sumBy Life.joy
def P := sumBy Life.pain

-- Pure suffering minimization. A joy-only world ties with absence.
def negative (x y : World) : Prop := P y ≤ P x

-- First minimize the cost, then maximize the reward at equal cost.
def priority (cost reward : World → Nat) (x y : World) : Prop :=
  cost y < cost x ∨ (cost x = cost y ∧ reward x ≤ reward y)

theorem priority_complete (cost reward : World → Nat) :
    Complete (priority cost reward) := by
  intro x y
  rcases Nat.lt_trichotomy (cost x) (cost y) with lt | eq | gt
  · exact Or.inr (Or.inl lt)
  · rcases Nat.le_total (reward x) (reward y) with le | ge
    · exact Or.inl (Or.inr ⟨eq,le⟩)
    · exact Or.inr (Or.inr ⟨eq.symm,ge⟩)
  · exact Or.inl (Or.inl gt)

theorem priority_trans (cost reward : World → Nat) :
    Trans (priority cost reward) := by
  intro x y z xy yz
  rcases xy with less | ⟨eq,h⟩ <;> rcases yz with lower | ⟨same,k⟩
  · exact Or.inl (Nat.lt_trans lower less)
  · exact Or.inl (Nat.lt_of_le_of_lt (Nat.le_of_eq same.symm) less)
  · exact Or.inl (Nat.lt_of_lt_of_le lower (Nat.le_of_eq eq.symm))
  · exact Or.inr ⟨eq.trans same,Nat.le_trans h k⟩

theorem lower_cost {c g : World → Nat} {x y : World} (lt : c y < c x) :
    Strict (priority c g) x y := by
  refine ⟨Or.inl lt, ?_⟩
  rintro (back | ⟨eq,_⟩)
  · exact Nat.lt_asymm lt back
  · exact Nat.ne_of_lt lt eq

theorem higher_reward {c g : World → Nat} {x y : World}
    (eq : c x = c y) (lt : g x < g y) : Strict (priority c g) x y := by
  refine ⟨Or.inr ⟨eq,Nat.le_of_lt lt⟩, ?_⟩
  rintro (back | ⟨_,rev⟩)
  · exact Nat.ne_of_lt back eq
  · exact Nat.not_lt_of_ge rev lt

def painFirst := priority P J

-- Finite trade-off: joy credits versus k times the pain debit.
-- Cross-add instead of truncating negative balances to zero.
def finite (k : Nat) (x y : World) : Prop := J x + k * P y ≤ J y + k * P x

theorem finite_above_empty (k : Nat) (w : World) :
    Strict (finite k) [] w ↔ k * P w < J w := by
  change (0 + k * P w ≤ J w + k*0 ∧ ¬ J w + k*0 ≤ 0 + k * P w) ↔ _
  rw [Nat.zero_add, Nat.mul_zero, Nat.add_zero]
  exact ⟨fun h => Nat.lt_of_not_ge h.2,fun h => ⟨Nat.le_of_lt h,Nat.not_le.mpr h⟩⟩

theorem empty_under_negative (w : World) :
    negative w [] ∧ (Strict negative w [] ↔ 0 < P w) :=
  ⟨Nat.zero_le _,fun h => Nat.lt_of_not_ge h.2,
    fun h => ⟨Nat.zero_le _,Nat.not_le.mpr h⟩⟩

theorem joy_distinguishes (w : World) (noPain : P w = 0) (joy : 0 < J w) :
    Tie negative [] w ∧ Strict painFirst [] w :=
  ⟨⟨Nat.le_of_eq noPain,Nat.zero_le _⟩,higher_reward noPain.symm joy⟩

theorem pain_dominates (w : World) (pain : 0 < P w) : Strict painFirst w [] :=
  lower_cost pain

-- For every finite exchange rate, a mixed life can beat the empty
-- history. That same life loses under absolute priority for pain.
theorem finite_vs_absolute (k : Nat) :
    ∃ w, Strict (finite k) [] w ∧ Strict painFirst w [] := by
  let w : World := [⟨k+1,1⟩]
  refine ⟨w,(finite_above_empty k w).mpr ?_,pain_dominates w (Nat.zero_lt_succ _)⟩
  change k*1 < k+1
  rw [Nat.mul_one]
  exact Nat.lt_succ_self _

/- 50. Deprivation. Set an aspiration for each existing person.
   The shortfall model values fulfilment only up to the target.
   A missing person has no target in the list. There is no inference
   here from the absence of a person to their having welfare zero. -/

def deprivation (target : Life → Nat) (w : World) : Nat :=
  sumBy (fun x => x.pain + (target x - x.joy)) w

def deficitOnly (target : Life → Nat) (x y : World) : Prop :=
  deprivation target y ≤ deprivation target x

-- Any comparison that only minimizes a nonnegative cost with zero
-- cost in the empty world gives that world at least a joint optimum.
theorem zero_cost_optimum (cost : World → Nat) (zero : cost [] = 0) :
    ∀ w, cost [] ≤ cost w :=
  fun _ => Nat.le_trans (Nat.le_of_eq zero) (Nat.zero_le _)

theorem no_unmet_claims (target : Life → Nat) (w : World) :
    deficitOnly target w [] ∧
    (Tie (deficitOnly target) w [] ↔ deprivation target w = 0) :=
  ⟨Nat.zero_le _,
    fun h => Nat.le_antisymm h.2 (Nat.zero_le _),
    fun eq => ⟨Nat.zero_le _,Nat.le_of_eq eq⟩⟩

-- The same joy and pain data can be evaluated differently depending
-- on whether a legitimate deprivation threshold is independently fixed.
theorem threshold_matters :
    Tie (deficitOnly (fun _ => 1)) [⟨1,0⟩] [] ∧
    Strict (deficitOnly (fun _ => 2)) [⟨1,0⟩] [] :=
  ⟨⟨Nat.le_refl 0,Nat.le_refl 0⟩,Nat.zero_le _,by exact (by decide : ¬ 1 ≤ 0)⟩

/- 51. A different possibility. First net each person's own benefits
   against their own burdens on the stipulated scale. Only then pool
   their deficits and surpluses in separate accounts. Minimize the
   sum of uncompensated deficits first; break ties by total surplus.
   This is one constructed rule. It still aggregates WITHIN each tier.
   It protects net deficits, not every painful episode. -/

def D := sumBy (fun x => x.pain - x.joy)
def S := sumBy (fun x => x.joy - x.pain)
def personal := priority D S

theorem personal_order : Complete personal ∧ Trans personal :=
  ⟨priority_complete _ _,priority_trans _ _⟩

theorem deficit_loses (w : World) : Strict personal w [] ↔ 0 < D w := by
  constructor
  · intro h
    rcases Nat.lt_or_eq_of_le (Nat.zero_le (D w)) with pos | eq
    · exact pos
    · exact False.elim (h.2 (Or.inr ⟨eq,Nat.zero_le _⟩))
  · exact fun pos => lower_cost pos

theorem surplus_wins (w : World) :
    Strict personal [] w ↔ D w = 0 ∧ 0 < S w := by
  constructor
  · rintro ⟨(bad | ⟨eq,_⟩),no⟩
    · exact False.elim (Nat.not_lt_zero _ bad)
    · exact ⟨eq.symm,Nat.lt_of_not_ge (fun le => no (Or.inr ⟨eq.symm,le⟩))⟩
  · exact fun h => higher_reward h.1.symm h.2

-- The identities of the people do not enter either sum.
theorem swap_sum (f : Life → Nat) (x y : Life) (rest : World) :
    sumBy f (x :: y :: rest) = sumBy f (y :: x :: rest) :=
  Nat.add_left_comm _ _ _

theorem exchange_people (x y : Life) (rest : World) :
    Tie personal (x :: y :: rest) (y :: x :: rest) := by
  have d : D (x :: y :: rest) = D (y :: x :: rest) :=
    swap_sum (fun p => p.pain - p.joy) x y rest
  have s : S (x :: y :: rest) = S (y :: x :: rest) :=
    swap_sum (fun p => p.joy - p.pain) x y rest
  exact ⟨Or.inr ⟨d,Nat.le_of_eq s⟩,Or.inr ⟨d.symm,Nat.le_of_eq s.symm⟩⟩

-- The exact same population size and totals. One unit of pain falls
-- on the recipient of all joy in the first world and on the other
-- person in the second. The example uses very small numbers only to
-- display the mechanism; n may be any natural number.
def together (n : Nat) : World := [⟨n+2,1⟩,⟨0,0⟩]
def apart (n : Nat) : World := [⟨n+2,0⟩,⟨0,1⟩]

theorem same_totals (n : Nat) :
    J (together n) = J (apart n) ∧ P (together n) = P (apart n) :=
  ⟨rfl,rfl⟩

theorem split_verdict (n : Nat) :
    Strict personal (apart n) [] ∧ Strict personal [] (together n) := by
  constructor
  · apply (deficit_loses _).mpr
    change 0 < (0 - (n+2)) + 1
    exact Nat.zero_lt_succ _
  · apply (surplus_wins _).mpr
    change 1 - (n+2) + 0 = 0 ∧ 0 < (n+2)-1 + 0
    exact ⟨(Nat.succ_sub_succ_eq_sub 0 (n+1)).trans (Nat.zero_sub (n+1)),Nat.zero_lt_succ n⟩

-- Arbitrary other lives may be added: the deficit of one life is
-- enough. The first entry has one unit of pain and no joy.
theorem protected_person (others : World) :
    Strict personal (⟨0,1⟩ :: others) [] := by
  apply (deficit_loses _).mpr
  change 0 < 1 + D others
  exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right _ _)

-- This protection leaves improvements to other lives strictly relevant.
theorem other_joy_matters (n : Nat) : Strict personal (apart n) (apart (n+1)) := by
  apply higher_reward
  · change 0 - (n+2) + 1 = 0 - (n+1+2) + 1
    rw [Nat.zero_sub,Nat.zero_sub]
  · exact Nat.lt_succ_self (n+2)

/- 52. The trade-off with aggregation. Does social ranking depend only
   on total joy and total pain? This assumption allows benefits to move
   between people while holding burdens fixed. It is substantially
   stronger than exchanging whole lives. -/

def TotalsOnly (r : Order) : Prop :=
  ∀ x y, J x = J y → P x = P y → Tie r x y

theorem finite_pools (k : Nat) : TotalsOnly (finite k) := by
  intro x y joy pain
  unfold Tie finite
  rw [joy,pain]
  exact ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem personal_does_not_pool : ¬ TotalsOnly personal := by
  intro pools
  have equal := pools _ _ (same_totals 0).1 (same_totals 0).2
  obtain ⟨against,forIt⟩ := split_verdict 0
  exact against.2 (personal_order.2 _ _ _ forIt.1 equal.1)

-- Stronger: under transitivity and pooling, even a weak protection of
-- the person who receives pain only excludes a strict win for the
-- otherwise identical mixed life. No completeness or addition of value
-- is used in this argument.
theorem pooling_dilemma {r : Order} (trans : Trans r) (pool : TotalsOnly r)
    (n : Nat) (worthwhile : Strict r [] (together n)) :
    Strict r [] (apart n) := by
  have eq := pool _ _ (same_totals n).1 (same_totals n).2
  exact ⟨trans _ _ _ worthwhile.1 eq.1,
    fun back => worthwhile.2 (trans _ _ _ eq.1 back)⟩

-- If even one joy unit per person is allowed, piling up enough distinct
-- beneficiaries also offsets the same burden under any finite linear
-- rate. Here the benchmark is the empty history.
def many (n : Nat) : World := ⟨0,1⟩ :: List.replicate n ⟨1,0⟩

theorem joy_copies (n : Nat) :
    J (List.replicate n ⟨1,0⟩) = n ∧ P (List.replicate n ⟨1,0⟩) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    change 1 + J (List.replicate n ⟨1,0⟩) = n+1 ∧ 0 + P (List.replicate n ⟨1,0⟩) = 0
    rw [ih.1,ih.2,Nat.add_comm 1]
    exact ⟨rfl,rfl⟩

theorem finite_and_personal_disagree (k : Nat) :
    Strict (finite k) [] (many (k+1)) ∧ Strict personal (many (k+1)) [] := by
  refine ⟨(finite_above_empty _ _).mpr ?_, protected_person _⟩
  change k * (1 + P (List.replicate (k+1) ⟨1,0⟩)) <
    0 + J (List.replicate (k+1) ⟨1,0⟩)
  rw [(joy_copies _).1,(joy_copies _).2,Nat.zero_add,Nat.mul_one]
  exact Nat.lt_succ_self _

end ValueModels
