import MoralObjectivity.Foundations.Morality

/-! # Consciousness, descriptions and standards of value -/

namespace Value

/- 2. Can anything matter without mattering to someone?
   Keep value, concern and consciousness separate. "MattersTo" denotes
   an actual evaluative attitude, not merely a benefit to someone. -/
variable {World Subject : Type}

def NeedsConsciousness (V C : World → Prop) : Prop :=
  ∀ w, V w → C w

def NeedsConcern (V : World → Prop) (MattersTo : World → Subject → Prop) : Prop :=
  ∀ w, V w → ∃ s, MattersTo w s

theorem no_value_without_consciousness {V C : World → Prop}
    (h : NeedsConsciousness V C) : ∀ w, ¬ C w → ¬ V w :=
  fun w absent value => absent (h w value)

-- The converse uses decidability of consciousness at each world.
theorem converse {V C : World → Prop} [DecidablePred C]
    (h : ∀ w, ¬ C w → ¬ V w) : NeedsConsciousness V C := by
  intro w value
  by_cases c : C w
  · exact c
  · exact False.elim (h w c value)

theorem concern_requires_consciousness {V C : World → Prop}
    {M : World → Subject → Prop}
    (matters : NeedsConcern V M)
    (aware : ∀ w s, M w s → C w) : NeedsConsciousness V C := by
  intro w value
  obtain ⟨s, cares⟩ := matters w value
  exact aware w s cares

-- Two worlds. Only the inhabited one has value. Nobody evaluates it.
def inhabitedWorld (w : Bool) : Prop := w = true
def indifferent (_ : Bool) (_ : Unit) : Prop := False

theorem consciousness_alone_insufficient :
    NeedsConsciousness inhabitedWorld inhabitedWorld ∧
    ¬ NeedsConcern inhabitedWorld indifferent := by
  refine ⟨fun _ h => h, ?_⟩
  intro h
  obtain ⟨_, impossible⟩ := h true rfl
  exact impossible

/- 3. The is–ought gap. A description d admits multiple interpretations
   of a normative claim. The relation Allowed represents any constraints
   connecting descriptions to verdicts. -/
variable {Description : Type}

def Determines (Allowed : Description → Bool → Prop) : Prop :=
  ∀ d a b, Allowed d a → Allowed d b → a = b

theorem underdetermined {Allowed : Description → Bool → Prop}
    {d : Description} (yes : Allowed d true) (no : Allowed d false) :
    ¬ Determines Allowed := by
  intro unique
  have contra := unique d true false yes no
  cases contra

-- A purely descriptive constraint ignores the normative coordinate.
theorem is_ought (D : Description → Prop) (consistent : ∃ d, D d) :
    ¬ Determines (fun d _ => D d) := by
  obtain ⟨d, h⟩ := consistent
  exact underdetermined (Allowed := fun x _ => D x) (d := d) h h

-- A bridge principle can restore uniqueness.
theorem with_bridge (D : Description → Prop) (rule : Description → Bool) :
    Determines (fun d verdict => D d ∧ verdict = rule d) :=
  fun _ _ _ a b => a.2.trans b.2.symm

/- 4. The argument from evaluative standards.
   A strict partial order allows incomparable options. We model moral
   claims of the form "a is morally better than b". Extending this to all
   moral claims would require a further account of their representation. -/
structure Standard (OptionType : Type) where
  ranks : OptionType → OptionType → Prop
  irrefl : ∀ a, ¬ ranks a a
  transitive : ∀ a b c, ranks a b → ranks b c → ranks a c

variable {A K : Type}

-- P1 connects a true comparison to a standard with normative authority.
-- P2 is represented by the type Standard. Merely ranking two options
-- does not give a standard authority.
def Supported (better : A → A → Prop) (criteria : K → Standard A)
    (authoritative : K → Prop) : Prop :=
  ∀ a b, better a b → ∃ k, authoritative k ∧ (criteria k).ranks a b

-- P4 and P5 concern the grounds of a standard's authority.
theorem all_authority_dependent
    {auth independent dependent : K → Prop}
    (p4 : ∀ k, auth k → independent k ∨ dependent k)
    (p5 : ∀ k, auth k → ¬ independent k) :
    ∀ k, auth k → dependent k := by
  intro k hk
  exact (p4 k hk).resolve_left (p5 k hk)

-- P3 (underdetermination) is not needed once P5 is assumed.
theorem dependent_support
    {better : A → A → Prop} {criteria : K → Standard A}
    {auth independent dependent : K → Prop}
    (p1 : Supported better criteria auth)
    (p4 : ∀ k, auth k → independent k ∨ dependent k)
    (p5 : ∀ k, auth k → ¬ independent k) :
    ∀ a b, better a b →
      ∃ k, auth k ∧ dependent k ∧ (criteria k).ranks a b := by
  intro a b hab
  obtain ⟨k, hk, ranks⟩ := p1 a b hab
  exact ⟨k, hk, all_authority_dependent p4 p5 k hk, ranks⟩

-- To rule out objective truths, specify what would ground one.
-- This premise rules out brute objective comparisons without a standard.
theorem no_objective_comparison
    {better objective : A → A → Prop} {criteria : K → Standard A}
    {auth independent : K → Prop}
    (ground : ∀ a b, better a b → objective a b →
      ∃ k, auth k ∧ independent k ∧ (criteria k).ranks a b)
    (p5 : ∀ k, auth k → ¬ independent k) :
    ¬ ∃ a b, better a b ∧ objective a b := by
  rintro ⟨a, b, hab, obj⟩
  obtain ⟨k, hk, hi, _⟩ := ground a b hab obj
  exact p5 k hk hi

-- Countermodel to deriving P5 from P3. A bare description leaves the
-- verdict open, yet a single independent standard settles it.
def oneRanking : Standard Bool where
  ranks a b := a = true ∧ b = false
  irrefl a h := by cases h.1.symm.trans h.2
  transitive _ _ _ h g := ⟨h.1, g.2⟩

theorem p3_allows_independent_authority :
    ¬ Determines (fun (_ : Unit) _ => True) ∧
    ∃ (auth independent : Unit → Prop) (criteria : Unit → Standard Bool),
      Supported oneRanking.ranks criteria auth ∧
      (∃ k, auth k ∧ independent k ∧ (criteria k).ranks true false) :=
  ⟨is_ought (fun _ : Unit => True) ⟨(), trivial⟩,
   fun _ => True, fun _ => True, fun _ => oneRanking,
   fun _ _ h => ⟨(), trivial, h⟩, (), trivial, trivial, rfl, rfl⟩

-- Vary the shared attitude while holding the case fixed. At each
-- setting, both evaluators agree. Across settings the verdict changes.
def sharedVerdict (attitude : Bool) (_ : Bool) (_ : Unit) : Prop :=
  attitude = true

def AttitudeInvariant (T : Bool → Bool → Unit → Prop) : Prop :=
  ∀ x y p c, T x p c ↔ T y p c

theorem agreement_without_independence :
    (∀ x, Morality.Objective (sharedVerdict x)) ∧
    ¬ AttitudeInvariant sharedVerdict := by
  refine ⟨fun _ _ _ _ => Iff.rfl, ?_⟩
  intro invariant
  have contra : false = true := (invariant true false true ()).mp rfl
  cases contra

end Value
