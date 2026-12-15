import MoralObjectivity.SocialChoice.Symmetry

/-! # Independent rescaling and interpersonal comparisons -/

namespace Calibration

/- 36. How much can we infer if individual units can change separately?
   Isolate scale uncertainty: even positive integer rescalings suffice.
   Inputs may also represent benefits if the direction of preference
   is reversed. The arithmetic comparison below is always "no larger".
   Changing a unit while retaining equal numeric coefficients changes
   the implicit tradeoff. This is not a relabeling of a fixed ethic. -/

def Robust (a b c d : Nat) : Prop :=
  ∀ p q : Nat, 0 < p → 0 < q → p*a + q*b ≤ p*c + q*d

-- Any increase in the first component can outweigh the whole second
-- component of the alternative. An explicit multiplier is d+1.
theorem amplify {x y : Nat} (lt : x < y) (d : Nat) :
    (d+1)*x + d < (d+1)*y := by
  have step := Nat.add_lt_add_left (Nat.lt_succ_self d) ((d+1)*x)
  rw [← Nat.mul_succ] at step
  exact Nat.lt_of_lt_of_le step (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt lt))

theorem first_bound {a b c d : Nat} (robust : Robust a b c d) : a ≤ c := by
  have h := robust (d+1) 1 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  rw [Nat.one_mul,Nat.one_mul] at h
  exact Nat.le_of_not_lt (fun lt => Nat.not_lt_of_ge h
    (Nat.lt_of_lt_of_le (amplify lt d) (Nat.le_add_right _ _)))

theorem robust_iff (a b c d : Nat) :
    Robust a b c d ↔ a ≤ c ∧ b ≤ d := by
  constructor
  · intro h
    refine ⟨first_bound h, first_bound (a := b) (b := a) (c := d) (d := c) ?_⟩
    intro p q hp hq
    rw [Nat.add_comm (p*b), Nat.add_comm (p*d)]
    exact h q p hq hp
  · rintro ⟨l,r⟩ p q _ _
    exact Nat.add_le_add (Nat.mul_le_mul_left p l) (Nat.mul_le_mul_left q r)

-- Same personal ordering, opposite aggregate verdicts. Both scales
-- are strictly increasing. Profiles are (1,0) and (0,2).
theorem reversal :
    Symmetry.Increasing (fun x => 3*x) ∧
    1+0 < 0+2 ∧ 3*1+0 > 3*0+2 :=
  ⟨fun _ _ lt => Nat.mul_lt_mul_of_pos_left lt (by decide),by decide,by decide⟩

-- With known multipliers p and q, cross-weighting the displayed scores
-- restores the original ratio, up to a common positive multiplier.
-- A direct induction avoids additional algebra libraries.
theorem associate (p q x : Nat) : (p*q)*x = p*(q*x) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [Nat.mul_succ, ih, Nat.mul_succ q x, Nat.mul_add]

theorem calibrated {p q : Nat} (hp : 0 < p) (hq : 0 < q) (a b c d : Nat) :
    q*(p*a) + p*(q*b) ≤ q*(p*c) + p*(q*d) ↔ a+b ≤ c+d := by
  rw [← associate q p a, ← associate p q b, ← associate q p c,
    ← associate p q d, Nat.mul_comm q p, ← Nat.mul_add, ← Nat.mul_add]
  have bound := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hq)
  rw [Nat.mul_one] at bound
  have pos : 0 < p*q := Nat.lt_of_lt_of_le hp bound
  exact Symmetry.reflects_le (f := fun x => (p*q)*x)
    (fun _ _ lt => Nat.mul_lt_mul_of_pos_left lt pos) _ _

end Calibration
