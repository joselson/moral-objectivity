/-! # Extending concern to other agents -/

namespace OtherAgents

/- 10. From my agency to yours. Two controllers, each able to retain
   or relinquish control. The outcome specifies who retains control.
   A swap renames everyone, including the person deliberating. It does
   not change anyone's actual prospects. No conflict or cost is assumed
   when a second person's agency is preserved. -/
abbrev Outcome := Bool → Bool

def swap (x : Outcome) : Outcome := fun i => x (!i)
def both : Outcome := fun _ => true
def just (i : Bool) : Outcome := fun j => j == i

abbrev Reason := Bool → Outcome → Outcome → Prop

-- Every agent has a reason for preserving their own agency.
def SelfConcern (r : Reason) : Prop :=
  ∀ i x y, x i = true → y i = false → r i x y

-- Treating agent names uniformly.
def Anonymous (r : Reason) : Prop :=
  ∀ i x y, r i x y ↔ r (!i) (swap x) (swap y)

-- A much stronger condition: the reason transfers to the other
-- deliberator while the actual allocation of agency stays fixed.
def Transfer (r : Reason) : Prop :=
  ∀ i j x y, r i x y → r j x y

def own : Reason := fun i x y => x i = true ∧ y i = false

-- Both agents follow the same rule and value their own agency.
-- Each lacks a reason under this rule to preserve the other's agency
-- when their own prospects are identical. This is absence of strict
-- support, not a reason to deprive anyone of agency.
theorem self_concern_is_insufficient :
    SelfConcern own ∧ Anonymous own ∧
    (∀ i, own (!i) both (just i) ∧ ¬ own i both (just i)) := by
  refine ⟨fun _ _ _ a b => ⟨a, b⟩, ?_, ?_⟩
  · intro i x y
    cases i <;> exact Iff.rfl
  · intro i
    constructor
    · exact ⟨rfl, by cases i <;> rfl⟩
    · intro h
      have impossible : true = false := by
        cases i <;> exact h.2
      cases impossible

-- Restrict transfer to a single kind of improvement: preserving both
-- instead of one. No general requirement to share every reason is needed.
def LimitedTransfer (r : Reason) : Prop :=
  ∀ i, r (!i) both (just i) → r i both (just i)

theorem general_implies_limited {r : Reason} (h : Transfer r) :
    LimitedTransfer r := fun i => h (!i) i both (just i)

-- Given self-concern, even the limited transfer premise is equivalent
-- to the desired conclusion in this case. It needs independent support.
theorem missing_bridge {r : Reason} (self : SelfConcern r) :
    LimitedTransfer r ↔ ∀ i, r i both (just i) := by
  constructor
  · intro transfer i
    exact transfer i (self (!i) both (just i) rfl (by cases i <;> rfl))
  · exact fun protect i _ => protect i

-- A positive comparison: any gain in someone's agency supplies a
-- reason in favour. This relation represents individual considerations,
-- not a strict overall ranking. In conflicts it can favour both options.
def anyGain : Reason := fun _ x y => ∃ j, x j = true ∧ y j = false

theorem inclusive_model :
    SelfConcern anyGain ∧ Anonymous anyGain ∧ Transfer anyGain := by
  refine ⟨fun i _ _ a b => ⟨i, a, b⟩, ?_, fun _ _ _ _ h => h⟩
  intro i x y
  constructor
  · rintro ⟨j, h⟩
    exact ⟨!j, by cases j <;> exact h⟩
  · rintro ⟨j, h⟩
    exact ⟨!j, h⟩

end OtherAgents
