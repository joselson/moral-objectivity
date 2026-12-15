import MoralObjectivity.SocialChoice.Welfare

/-! # Many small harms and one severe harm -/

namespace Numbers

/- 37. Can enough small harms outweigh one large harm?
   Compare equal populations of n+1 people, no lottery. In S a single
   person bears severe harm and n bear zero. In M the first person
   bears zero and each of the other n bears a mild harm. We assume
   one common cost function g, fixed as the population changes.
   These axioms extend beyond the preceding two-person lottery model. -/

def charge (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => g x + charge g xs

def copies (n x : Nat) : List Nat := List.replicate n x

theorem copy_charge (g : Nat → Nat) (n x : Nat) :
    charge g (copies n x) = g x * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change g x + charge g (copies n x) = _
    rw [ih,Nat.mul_succ,Nat.add_comm]

def severe (n big : Nat) := big :: copies n 0
def mild (n small : Nat) := 0 :: copies n small

theorem same_population (n big small : Nat) :
    (severe n big).length = (mild n small).length := by
  have hh : (copies n 0).length = (copies n small).length := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  exact congrArg Nat.succ hh

theorem threshold {g : Nat → Nat} (zero : g 0 = 0) (n big small : Nat) :
    charge g (severe n big) < charge g (mild n small) ↔ g big < g small * n := by
  change g big + charge g (copies n 0) < g 0 + charge g (copies n small) ↔ _
  rw [copy_charge,copy_charge,zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero]

-- No linearity assumption on g. A positive mild cost forces a switch
-- for a sufficiently large population. g(big)+1 is a sufficient bound,
-- not necessarily the smallest. No infinite harm or infinite sum is used.
theorem enough_people {g : Nat → Nat} (zero : g 0 = 0)
    {small : Nat} (positive : 0 < g small) (big : Nat) :
    ∃ n, charge g (severe n big) < charge g (mild n small) := by
  refine ⟨g big + 1, (threshold zero _ _ _).mpr ?_⟩
  have bound := Nat.mul_le_mul_right (g big + 1) (Nat.succ_le_of_lt positive)
  rw [Nat.one_mul] at bound
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) bound

-- Exact alternative for additive natural-number costs. A ban on every
-- reversal for fixed big and small forces the mild contribution to zero.
theorem never_iff_zero {g : Nat → Nat} (zero : g 0 = 0) (small big : Nat) :
    (∀ n, ¬ charge g (severe n big) < charge g (mild n small)) ↔ g small = 0 := by
  constructor
  · intro never
    rcases Nat.lt_or_eq_of_le (Nat.zero_le (g small)) with pos | eq
    · obtain ⟨n,h⟩ := enough_people zero pos big
      exact False.elim (never n h)
    · exact eq.symm
  · intro free n h
    have lt := (threshold zero _ _ _).mp h
    rw [free,Nat.zero_mul] at lt
    exact Nat.not_lt_zero _ lt

-- A different rule ranks the count of severe cases first, then total
-- harm. One extra mild case increases cost within a tier, yet no number
-- of mild cases crosses into the severe tier. The cutoff is an explicit
-- ethical choice. Both components use the same functions for everyone.
def flag (cut x : Nat) : Nat := if cut ≤ x then 1 else 0
def TierLE (cut : Nat) (x y : List Nat) : Prop :=
  Welfare.Lex (charge (flag cut) x) (charge id x)
              (charge (flag cut) y) (charge id y)

theorem severe_priority {small cut big : Nat}
    (lo : small < cut) (hi : cut ≤ big) (n : Nat) :
    TierLE cut (mild n small) (severe n big) ∧
    ¬ TierLE cut (severe n big) (mild n small) := by
  have f0 : flag cut 0 = 0 :=
    if_neg (Nat.not_le.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) lo))
  have fs : flag cut small = 0 := if_neg (Nat.not_le.mpr lo)
  have fb : flag cut big = 1 := if_pos hi
  apply Welfare.first_wins
  change flag cut 0 + charge (flag cut) (copies n small) <
    flag cut big + charge (flag cut) (copies n 0)
  rw [copy_charge,copy_charge,f0,fs,fb,Nat.zero_mul]
  exact Nat.zero_lt_succ _

-- The zero and mild cases have identical first-tier cost; the second
-- tier strictly prefers removing a positive mild harm, at fixed population.
theorem mild_still_matters {small cut : Nat} (pos : 0 < small) (lo : small < cut)
    (others : List Nat) :
    TierLE cut (0 :: others) (small :: others) ∧
    ¬ TierLE cut (small :: others) (0 :: others) := by
  apply Welfare.second_wins
  · have f0 : flag cut 0 = 0 := if_neg (Nat.not_le.mpr (Nat.lt_trans pos lo))
    have fs : flag cut small = 0 := if_neg (Nat.not_le.mpr lo)
    change flag cut 0 + _ = flag cut small + _
    rw [f0,fs]
  · exact Nat.add_lt_add_right pos _

end Numbers
