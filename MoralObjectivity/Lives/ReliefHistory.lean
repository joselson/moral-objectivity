/-! # A ledger of unmet needs and relief -/

namespace ReliefHistory

/- 48. Desire, relief and the value of a whole history.

   Schopenhauer, The World as Will and Idea I §58:
   https://www.gutenberg.org/files/38427/38427-h/38427-h.html
   See also https://doi.org/10.1111/ejop.12830 and, on wanting and
   liking, https://pmc.ncbi.nlm.nih.gov/articles/PMC2813042/.

   Two reconstructions, not an attribution of these equations to
   Schopenhauer. A qualitative condition on the occurrence of pleasure
   differs from a quantitative law linking its size to prior deprivation.
   No clinical or metaphysical conclusions follow from the units chosen. -/

-- A toy episode starts with a lack, ends with it completely satisfied.
-- Requiring a prior want puts no bound on hedonic intensity by itself.
def RequiresLack (pleasure : Nat → Nat) : Prop :=
  ∀ n, 0 < pleasure n → 0 < n

theorem qualitative_unbounded (k : Nat) :
    ∃ pleasure, RequiresLack pleasure ∧ k < pleasure 1 := by
  let f : Nat → Nat := fun n => n * (k+1)
  refine ⟨f, ?_, ?_⟩
  · intro n h
    cases n with
    | zero =>
      change 0 < 0*(k+1) at h
      rw [Nat.zero_mul] at h
      exact False.elim (Nat.lt_irrefl _ h)
    | succ n => exact Nat.zero_lt_succ _
  · change k < 1*(k+1)
    rw [Nat.one_mul]
    exact Nat.lt_succ_self _

-- Exact relief ledger. Indices: initial shortfall, cumulative new
-- shortfall, cumulative relief, final shortfall. No unmet need can
-- be "relieved" twice unless it first returns.
inductive History : Nat → Nat → Nat → Nat → Prop where
  | start (initial : Nat) : History initial 0 0 initial
  | need {i n r s} (past : History i n r s) : History i (n+1) r (s+1)
  | satisfy {i n r s} (past : History i n r (s+1)) : History i n (r+1) s

theorem balance {i n r s : Nat} (h : History i n r s) : i + n = r + s := by
  induction h with
  | start => exact (Nat.zero_add i).symm
  | need _ ih => exact congrArg Nat.succ ih
  | satisfy past ih =>
    rw [Nat.succ_add]
    exact ih

theorem closed_cycle {n r : Nat} (h : History 0 n r 0) : n = r :=
  (Nat.zero_add n).symm.trans (balance h)

-- This conclusion needs TWO evaluative assumptions beyond the history:
-- each new unit costs at least one, and relief is worth at most one
-- per unit. It is not a theorem about the duration of a lived episode.
theorem no_surplus {n r s benefit cost : Nat}
    (h : History 0 n r s) (cap : benefit ≤ r) (price : n ≤ cost) :
    benefit ≤ cost := by
  have eq : n = r+s := (Nat.zero_add n).symm.trans (balance h)
  exact Nat.le_trans cap (Nat.le_trans
    (Nat.le_trans (Nat.le_add_right r s) (Nat.le_of_eq eq.symm)) price)

-- Starting in need is different from generating a need in order to
-- relieve it. A common starting shortfall cancels in a comparison.
theorem prior_need :
    History 1 0 0 1 ∧ History 1 0 1 0 ∧ History 0 1 1 0 :=
  ⟨.start 1, .satisfy (.start 1), .satisfy (.need (.start 0))⟩

-- A closed cycle can still be strictly bad if positive waiting cost
-- is charged. With no waiting cost it ties on this specific ledger.
theorem delay_cost {n r wait : Nat}
    (h : History 0 n r 0) (delay : 0 < wait) : r < n + wait := by
  rw [closed_cycle h]
  exact Nat.lt_add_of_pos_right delay

end ReliefHistory
