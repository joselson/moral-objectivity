import MoralObjectivity.Foundations.Morality

/-! # Personal and impartial reasons for relief -/

namespace Relief

/- 17. Objective judgements about agent-relative reasons.

   Distinguish the evaluator reporting a reason, the person who could
   help, and the person who suffers. Fix one episode of equal severity
   for either possible sufferer. Everyone can help without cost.
   A reason here is a consideration in favour, not a duty.
   Invariance under changes of evaluator is the earlier formal test.
   It leaves metaphysical grounding open. -/

structure Case where
  helper : Bool
  patient : Bool

abbrev Rule := Bool → Case → Prop

def Prudence (r : Rule) : Prop := ∀ e i, r e ⟨i,i⟩

def Symmetric (r : Rule) : Prop :=
  ∀ e i j, r e ⟨i,j⟩ ↔ r e ⟨!i,!j⟩

def Everyone (r : Rule) : Prop := ∀ e i j, r e ⟨i,j⟩

def OnlySelf (r : Rule) : Prop := ∀ e i j, r e ⟨i,j⟩ ↔ i = j

def personal : Rule := fun _ c => c.helper = c.patient
def impartial : Rule := fun _ _ => True

theorem personal_model :
    Morality.Objective personal ∧ Prudence personal ∧ Symmetric personal ∧
    ¬ Everyone personal := by
  refine ⟨fun _ _ _ => Iff.rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro e i j
    cases i <;> cases j
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · intro all
    have impossible : true = false := all true true false
    cases impossible

theorem impartial_model :
    Morality.Objective impartial ∧ Prudence impartial ∧ Symmetric impartial ∧
    Everyone impartial :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ => trivial, fun _ _ _ => Iff.rfl,
   fun _ _ _ => trivial⟩

-- For this fixed two-person problem, all cross-person cases reduce
-- to ONE independent verdict. No assumptions about the subject's
-- desire can fill that slot without a rule connecting it to the helper.
theorem classify {r : Rule} (inv : Morality.Objective r)
    (self : Prudence r) (symm : Symmetric r) (e i j : Bool) :
    r e ⟨i,j⟩ ↔ i = j ∨ r false ⟨false,true⟩ := by
  apply Iff.trans (inv e false ⟨i,j⟩)
  cases i <;> cases j
  · exact ⟨fun _ => Or.inl rfl, fun _ => self _ _⟩
  · exact ⟨Or.inr, fun h => h.elim (fun eq => by cases eq) id⟩
  · exact ⟨fun h => Or.inr ((symm false true false).mp h),
       fun h => h.elim (fun eq => by cases eq) (symm false true false).mpr⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => self _ _⟩

theorem exactly_two_patterns {r : Rule} (inv : Morality.Objective r)
    (self : Prudence r) (symm : Symmetric r)
    [Decidable (r false ⟨false,true⟩)] :
    Everyone r ∨ OnlySelf r := by
  by_cases cross : r false ⟨false,true⟩
  · exact Or.inl (fun e i j => (classify inv self symm e i j).mpr (Or.inr cross))
  · refine Or.inr ?_
    intro e i j
    exact (classify inv self symm e i j).trans
      ⟨fun h => h.resolve_right cross, Or.inl⟩

/- 18. Can uncertainty about who suffers supply the missing reason?

   Before learning who they are, a chooser assigns positive integer
   weights to both possible roles. Utility is one unit for avoiding
   their own pain, zero otherwise. The policy relieves the fixed patient
   at zero cost. Scores use unnormalized probabilities; no interpersonal
   comparison of welfare is involved. Once the chooser learns their role,
   the alternative role has zero weight. For this simple model only the
   patient's weight contributes to the difference between the policies. -/

def gain (patient role : Bool) : Nat := if role = patient then 1 else 0

def expectedGain (mass : Bool → Nat) (patient : Bool) : Nat :=
  mass false * gain patient false + mass true * gain patient true

theorem score (mass : Bool → Nat) (patient : Bool) :
    expectedGain mass patient = mass patient := by
  cases patient
  · change mass false * 1 + mass true * 0 = mass false
    rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  · change mass false * 0 + mass true * 1 = mass true
    rw [Nat.mul_zero, Nat.mul_one, Nat.zero_add]

theorem before_and_after (mass : Bool → Nat) (possible : ∀ i, 0 < mass i)
    (patient : Bool) :
    0 < expectedGain mass patient ∧
    gain patient patient = 1 ∧ gain patient (!patient) = 0 ∧
    (∀ i, 0 ≤ gain patient i) := by
  rw [score]
  exact ⟨possible _, by cases patient <;> rfl, by cases patient <;> rfl,
    fun _ => Nat.zero_le _⟩

-- The policy remains weakly optimal for the unaffected chooser.
-- This does not produce a strict personal advantage in that role.
-- Requiring strict preference to survive every disclosure is stronger.
theorem strict_need_not_persist :
    ¬ (∀ (mass : Bool → Nat) p, (∀ i, 0 < mass i) →
        0 < expectedGain mass p → ∀ i, 0 < gain p i) := by
  intro persists
  have pos : ∀ _i : Bool, 0 < (1 : Nat) := fun _ => Nat.zero_lt_succ _
  have bad := persists (fun _ => 1) true pos
    (before_and_after (fun _ => 1) pos true).1 false
  exact Nat.lt_irrefl 0 bad

end Relief
