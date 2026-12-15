/-! # When restrictions change semantic consequences -/

namespace Determination

/- 25. Semantic consequence with arbitrary descriptive premises.
   D can encode a complete descriptive history. N is a normative
   interpretation, possibly an entire rule book. A d n records which
   pairs the background theory permits. These are models; no assumption
   that each model represents a metaphysically possible world is made.
   Background: https://plato.stanford.edu/entries/naturalism-moral/ -/
variable {D N : Type}

def Entails (facts : D → Prop) (A verdict : D → N → Prop) : Prop :=
  ∀ d n, facts d → A d n → verdict d n

-- For a conclusion purely about N and no restrictions linking the two
-- domains, consistent descriptive premises add no normative information.
theorem free_interpretations (facts : D → Prop) (consistent : ∃ d, facts d)
    (verdict : N → Prop) :
    Entails facts (fun _ _ => True) (fun _ n => verdict n) ↔ ∀ n, verdict n := by
  obtain ⟨d,actual⟩ := consistent
  exact ⟨fun h n => h d n actual trivial, fun h _ n _ _ => h n⟩

-- More generally, if every interpretation still appears with SOME
-- permissible description, even a nontrivial restriction cannot help.
-- Conversely, a missing interpretation gives a conclusion: membership
-- in the image. No assumption of independence is needed for this iff.
theorem no_new_consequences_iff (facts : D → Prop) (A : D → N → Prop) :
    (∀ v : N → Prop, Entails facts A (fun _ n => v n) → ∀ n, v n) ↔
    (∀ n, ∃ d, facts d ∧ A d n) := by
  constructor
  · intro noNew
    exact noNew (fun n => ∃ d, facts d ∧ A d n)
      (fun d _ fd ok => ⟨d,fd,ok⟩)
  · intro cover v proof n
    obtain ⟨d,fd,ok⟩ := cover n
    exact proof d n fd ok

-- A fixed naturalistic identification (or other fixed bridge) works.
-- The question is whether this particular function is justified.
theorem fixed_rule (facts : D → Prop) (rule : D → N) (v : D → N → Prop) :
    Entails facts (fun d n => n = rule d) v ↔ ∀ d, facts d → v d (rule d) := by
  constructor
  · exact fun h d fd => h d _ fd rfl
  · intro h d n fd eq
    subst n
    exact h d fd

-- Two competing theories can each assign a unique output per input.
-- This is different from allowing variation within a single theory.
def Deterministic (A : D → N → Prop) : Prop :=
  ∀ d m n, A d m → A d n → m = n

theorem function_deterministic (rule : D → N) :
    Deterministic (fun d n => n = rule d) :=
  fun _ _ _ hm hn => hm.trans hn.symm

-- If even necessary background restrictions allow reversal at a fixed
-- description, adding facts true there cannot decide that verdict.
theorem surviving_disagreement {d : D} {m n : N} {A v : D → N → Prop}
    (am : A d m) (an : A d n) (yes : v d m) (no : ¬ v d n)
    (facts : D → Prop) (trueHere : facts d) :
    ¬ Entails facts A v ∧ ¬ Entails facts A (fun x k => ¬ v x k) :=
  ⟨fun h => no (h d n trueHere an), fun h => h d m trueHere am yes⟩

end Determination
