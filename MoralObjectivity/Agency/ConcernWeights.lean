import MoralObjectivity.Agency.PersonalIdentity

/-! # Positive concern and equal weight -/

namespace ConcernWeights

open PersonalIdentity

/- 14. How strong is a reason? In this toy model a natural number
   represents an ordinal level of concern. Zero means no reason.
   We only compare levels for identical benefits. We never add them.

   links counts direct psychological ties. By assumption, a greater
   count never reduces the weight. This is stronger than treating
   equal counts alike. No identity or causal-chain premium is included. -/
variable {Case : Type}

def MonotoneConcern (links weight : Case → Nat) : Prop :=
  ∀ x y, links x ≤ links y → weight x ≤ weight y

def PositiveOn (future : Case → Prop) (weight : Case → Nat) : Prop :=
  ∀ x, future x → 0 < weight x

-- Exact generalization of the earlier matching criterion. A future
-- person at or below y's connection level suffices. For necessity,
-- a threshold rule at y's level witnesses the failure of coverage.
-- Assume decidability of finding such a witness for the reverse
-- inference from double negation. Finite examples need no classical axiom.
theorem forced_positive_iff (future : Case → Prop) (links : Case → Nat) (y : Case)
    [Decidable (∃ x, future x ∧ links x ≤ links y)] :
    (∀ w, PositiveOn future w → MonotoneConcern links w → 0 < w y) ↔
      ∃ x, future x ∧ links x ≤ links y := by
  constructor
  · intro forced
    by_cases found : ∃ x, future x ∧ links x ≤ links y
    · exact found
    let w := fun x => if links y < links x then 1 else 0
    have pos : PositiveOn future w := by
      intro x hx
      have above := Nat.lt_of_not_ge (fun le => found ⟨x, hx, le⟩)
      change 0 < (if links y < links x then 1 else 0 : Nat)
      rw [if_pos above]
      exact Nat.zero_lt_succ 0
    have mono : MonotoneConcern links w := by
      intro a b le
      change (if links y < links a then 1 else 0 : Nat) ≤ (if links y < links b then 1 else 0)
      by_cases ha : links y < links a
      · rw [if_pos ha, if_pos (Nat.lt_of_lt_of_le ha le)]
        exact Nat.le_refl _
      · rw [if_neg ha]
        exact Nat.zero_le _
    have bad := forced w pos mono
    change 0 < (if links y < links y then 1 else 0 : Nat) at bad
    rw [if_neg (Nat.lt_irrefl _)] at bad
    exact False.elim (Nat.lt_irrefl 0 bad)
  · rintro ⟨x, hx, le⟩ w pos mono
    exact Nat.lt_of_lt_of_le (pos x hx) (mono x y le)

-- No decidability premise needed in this direction.
theorem zero_link_floor {future : Case → Prop} {links w : Case → Nat}
    (pos : PositiveOn future w) (mono : MonotoneConcern links w)
    (remote : ∃ x, future x ∧ links x = 0) : ∀ y, 0 < w y := by
  obtain ⟨x, hx, zero⟩ := remote
  intro y
  have le : links x ≤ links y := by rw [zero]; exact Nat.zero_le _
  exact Nat.lt_of_lt_of_le (pos x hx) (mono x y le)

-- Positive concern for all is compatible with prioritizing closer ties.
def count : Recipient → Nat
  | .close => 1
  | .remote | .unrelated => 0

def graduated (x : Recipient) := count x + 1

theorem positive_but_partial :
    MonotoneConcern count graduated ∧
    (∀ x, 0 < graduated x) ∧
    graduated .unrelated < graduated .close :=
  ⟨fun _ _ h => Nat.succ_le_succ h, fun x => Nat.zero_lt_succ (count x),
   Nat.lt_succ_self 1⟩

-- To force equality, add equal prudential weight at both extremes.
-- In particular, a weakly connected future self must count just as
-- much as a strongly connected one. All other cases lie between them.
theorem equal_between {links w : Case → Nat} (mono : MonotoneConcern links w)
    {low high : Case} (equal : w low = w high)
    (span : ∀ x, links low ≤ links x ∧ links x ≤ links high) :
    ∀ x, w x = w low := by
  intro x
  obtain ⟨l, h⟩ := span x
  have upper := mono x high h
  rw [← equal] at upper
  exact Nat.le_antisymm upper (mono low x l)

-- In the three-recipient example this premise concerns only two
-- successors. The stranger enters via the monotonicity assumption.
theorem impartial_if_equal_prudence {w : Recipient → Nat}
    (mono : MonotoneConcern count w) (equal : w .remote = w .close) :
    ∀ x, w x = w .remote :=
  equal_between mono equal (by intro x; cases x <;> decide)

end ConcernWeights
