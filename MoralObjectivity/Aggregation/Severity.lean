/-! # Replication and chains of severity -/

namespace Severity

/- 38. Does rejecting numerical addition by itself prevent aggregation?
   A lot consists of n people each bearing harm of level h, with any
   additional people at zero. No social score is assumed. The relation
   compares the burdens themselves; unaffected people are left implicit.
   Replication is a separate premise, not a consequence of transitivity.
   This model allows arbitrarily large finite populations. -/

structure Lot where
  level : Nat
  count : Nat

def replicate (k : Nat) (x : Lot) : Lot := ⟨x.level, x.count*k⟩

structure Comparison where
  worse : Lot → Lot → Prop
  irrefl : ∀ x, ¬ worse x x
  trans : ∀ x y z, worse x y → worse y z → worse x z
  replicate_strict : ∀ x y k, 0 < k → worse x y →
    worse (replicate k x) (replicate k y)

-- Can some finite number of cases at the first level be worse than
-- one case at the second level?
def CanExceed (r : Comparison) (a b : Nat) : Prop :=
  ∃ n, 0 < n ∧ r.worse ⟨a,n⟩ ⟨b,1⟩

-- n cases at a beat one b. Copy that comparison m times, then use
-- the fact that m cases at b beat one c. The witness is n*m cases.
theorem compound {r : Comparison} {a b c : Nat}
    (ab : CanExceed r a b) (bc : CanExceed r b c) : CanExceed r a c := by
  obtain ⟨n,hn,first⟩ := ab
  obtain ⟨m,hm,second⟩ := bc
  have large := r.replicate_strict _ _ m hm first
  change r.worse ⟨a,n*m⟩ ⟨b,1*m⟩ at large
  rw [Nat.one_mul] at large
  have positive : 0 < n*m := by
    have le := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hn)
    rw [Nat.one_mul] at le
    exact Nat.lt_of_lt_of_le hm le
  exact ⟨n*m, positive, r.trans _ _ _ large second⟩

-- If every adjacent step on a finite ladder permits a trade-off, then
-- so do the endpoints. Works on arbitrary subintervals above zero.
theorem ladder (r : Comparison) (start steps : Nat)
    (adjacent : ∀ j, j ≤ steps → CanExceed r (start+j) (start+j+1)) :
    CanExceed r start (start+steps+1) := by
  induction steps with
  | zero => exact adjacent 0 (Nat.le_refl _)
  | succ k ih =>
    have below := ih (fun j hj => adjacent j (Nat.le_trans hj (Nat.le_succ k)))
    exact compound below (adjacent (k+1) (Nat.le_refl _))

-- A fully protected endpoint rules out unrestricted local trade-offs.
-- Stated constructively: the premises cannot all hold together.
theorem protection_cost {r : Comparison} {start steps : Nat}
    (protectedEnd : ¬ CanExceed r start (start+steps+1)) :
    ¬ (∀ j, j ≤ steps → CanExceed r (start+j) (start+j+1)) :=
  fun adjacent => protectedEnd (ladder r start steps adjacent)

-- If it is decidable for each level whether ANY finite multiplier
-- suffices, an actual adjacent pair with no such multiplier exists.
theorem locate_boundary (r : Comparison) (start steps : Nat)
    (test : ∀ j, Decidable (CanExceed r (start+j) (start+j+1)))
    (protectedEnd : ¬ CanExceed r start (start+steps+1)) :
    ∃ j, j ≤ steps ∧ ¬ CanExceed r (start+j) (start+j+1) := by
  induction steps with
  | zero => exact ⟨0,Nat.le_refl _,protectedEnd⟩
  | succ k ih =>
    cases test (k+1) with
    | isFalse no => exact ⟨k+1,Nat.le_refl _,no⟩
    | isTrue yes =>
      obtain ⟨j,hj,bad⟩ := ih (fun prior => protectedEnd (compound prior yes))
      exact ⟨j,Nat.le_trans hj (Nat.le_succ k),bad⟩

end Severity
