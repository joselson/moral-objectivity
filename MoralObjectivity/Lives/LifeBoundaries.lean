import MoralObjectivity.Lives.ValueModels

/-! # Grouping episodes and pooling totals -/

namespace LifeBoundaries

open ValueModels

/- 53. How much work is the boundary of a life doing?
   Counterfactual grouping test. An ordered stream of two episodes
   can be assigned to one subject or two. Assume no temporal discount
   and no extra causal effects. Concatenation sums each component.
   This compares hypothetical descriptions, not an actual act of
   fusing people. There is no assumption that grouping is irrelevant. -/

def merge (a b : Life) : Life := ⟨a.joy + b.joy, a.pain + b.pain⟩

-- Invariance under joining adjacent entries in a list of episodes.
-- Iterating the operation is enough to reconstruct total pooling
-- for all NONEMPTY worlds. No anonymity assumption is required.
def MergeInvariant (r : Order) : Prop :=
  ∀ a b tail, Tie r (a :: b :: tail) (merge a b :: tail)

def NonemptyPooling (r : Order) : Prop :=
  ∀ x y, x ≠ [] → y ≠ [] → J x = J y → P x = P y → Tie r x y

theorem merge_totals (a b : Life) (tail : World) :
    J (a::b::tail) = J (merge a b::tail) ∧
    P (a::b::tail) = P (merge a b::tail) :=
  ⟨(Nat.add_assoc a.joy b.joy (J tail)).symm,
    (Nat.add_assoc a.pain b.pain (P tail)).symm⟩

theorem tie_trans {r : Order} (t : Trans r) {x y z : World}
    (xy : Tie r x y) (yz : Tie r y z) : Tie r x z :=
  ⟨t _ _ _ xy.1 yz.1,t _ _ _ yz.2 xy.2⟩

def single (w : World) : World := [⟨J w,P w⟩]

theorem collapse {r : Order} (trans : Trans r) (refl : ∀ x, r x x)
    (inv : MergeInvariant r) (a : Life) (tail : World) :
    Tie r (a::tail) (single (a::tail)) := by
  induction tail generalizing a with
  | nil => exact ⟨refl _,refl _⟩
  | cons b tail ih =>
    apply tie_trans trans (inv a b tail)
    obtain ⟨j,p⟩ := merge_totals a b tail
    unfold single
    rw [j,p]
    exact ih (merge a b)

theorem grouping_iff_pooling {r : Order} (trans : Trans r) (refl : ∀ x, r x x) :
    MergeInvariant r ↔ NonemptyPooling r := by
  constructor
  · intro inv x y hx hy j p
    have reduce : ∀ w : World, w ≠ [] → Tie r w (single w) := by
      intro w hw
      cases w with
      | nil => exact False.elim (hw rfl)
      | cons a t => exact collapse trans refl inv a t
    have a := reduce x hx
    have b := reduce y hy
    have same : single x = single y := by unfold single; rw [j,p]
    rw [same] at a
    exact tie_trans trans a ⟨b.2,b.1⟩
  · intro pools a b tail
    exact pools _ _ (by intro h; cases h) (by intro h; cases h)
      (merge_totals a b tail).1 (merge_totals a b tail).2

-- Identical sequence: one painful episode followed by joy, either for
-- the same person or for a different one. No neutral bystander needed.
theorem one_or_two (n : Nat) :
    Strict personal [⟨0,1⟩,⟨n+2,0⟩] [] ∧
    Strict personal [] [merge ⟨0,1⟩ ⟨n+2,0⟩] := by
  refine ⟨protected_person _,(surplus_wins _).mpr ?_⟩
  change 1 - (0 + (n+2)) + 0 = 0 ∧ 0 < (0 + (n+2)) - 1 + 0
  rw [Nat.zero_add]
  exact ⟨(Nat.succ_sub_succ_eq_sub 0 (n+1)).trans (Nat.zero_sub (n+1)),
    Nat.zero_lt_succ n⟩

theorem personal_rejects_merging : ¬ MergeInvariant personal := by
  intro inv
  obtain ⟨apart,mixed⟩ := one_or_two 0
  exact apart.2 (personal_order.2 _ _ _ mixed.1 (inv _ _ []).2)

end LifeBoundaries
