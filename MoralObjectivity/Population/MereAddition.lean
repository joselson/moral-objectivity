import MoralObjectivity.SocialChoice.Welfare

/-! # Mere addition, transfers and the welfare grid -/

namespace Population

/- 39. A finite version of Parfit's Mere Addition argument.
   Background: https://plato.stanford.edu/entries/repugnant-conclusion/
   This is a separate construction, not a formalization of all of
   Parfit's or Arrhenius's arguments.

   A list records welfare levels on one common integer scale. A positive
   level is worthwhile by stipulation; an absent person has no entry.
   One unit has the same size across lives. No social sum is assumed.
   Lists are presented in blocks to track the local changes. Each step
   can be performed amid any unchanged people on the left and right.
   Weak x y means y is at least as good as x. No completeness axiom. -/

abbrev Pop := List Nat
abbrev Weak := Pop → Pop → Prop

def Strict (r : Weak) (x y : Pop) := r x y ∧ ¬ r y x

structure Fixed (r : Weak) : Prop where
  refl : ∀ x, r x x
  trans : ∀ x y z, r x y → r y z → r x z
  -- One person's welfare rises by a unit without any other change.
  improve : ∀ (l s : Pop) (a : Nat),
    Strict r (l ++ (a :: s)) (l ++ ((a+1) :: s))
  -- A unit moves from the better-off to the worse-off. They are
  -- listed in reverse order afterwards. The original gap is ≥ 2.
  -- This is WEAK: the transfer can leave the worlds equally good.
  transfer : ∀ (l s : Pop) (a b : Nat), b+1 ≤ a →
    r (l ++ ((a+1) :: b :: s)) (l ++ ((b+1) :: a :: s))

def Addition (r : Weak) : Prop :=
  ∀ (l s : Pop) (a : Nat), 0 < a → r (l ++ s) (l ++ (a :: s))

def NoStrictLoss (r : Weak) : Prop :=
  ∀ (l s : Pop) (a : Nat), 0 < a → ¬ Strict r (l ++ (a :: s)) (l ++ s)

def ComparableAdditions (r : Weak) : Prop :=
  ∀ (l s : Pop) (a : Nat), 0 < a →
    r (l ++ s) (l ++ (a :: s)) ∨ r (l ++ (a :: s)) (l ++ s)

-- Prepend n lives at a common level to an unchanged tail.
def block : Nat → Nat → Pop → Pop
  | 0, _, s => s
  | n+1, a, s => a :: block n a s

def uniform (n a : Nat) : Pop := block n a []

theorem block_length (n a : Nat) (s : Pop) :
    (block n a s).length = s.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem block_add (n m a : Nat) (s : Pop) :
    block (n+m) a s = block m a (block n a s) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (List.cons a) ih

theorem extend (l : Pop) (a : Nat) (s : Pop) :
    (l ++ [a]) ++ s = l ++ (a :: s) := by
  induction l with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

variable {r : Weak}

theorem weak_strict (h : Fixed r) {x y z : Pop} (xy : r x y) (yz : Strict r y z) :
    Strict r x z :=
  ⟨h.trans _ _ _ xy yz.1, fun zx => yz.2 (h.trans _ _ _ zx xy)⟩

theorem strict_strict (h : Fixed r) {x y z : Pop} (xy : Strict r x y)
    (yz : Strict r y z) : Strict r x z := weak_strict h xy.1 yz

theorem add_block (h : Fixed r) (add : Addition r)
    (l s : Pop) (n a : Nat) (pos : 0 < a) : r (l ++ s) (l ++ block n a s) := by
  induction n with
  | zero => exact h.refl _
  | succ n ih => exact h.trans _ _ _ ih (add l (block n a s) a pos)

-- Put t = b+1. One incumbent is at t+k. Add k+1 people at b.
-- Transfer k units, one per newcomer. The last newcomer is still
-- at b and receives a strict improvement to t.
theorem equalize (h : Fixed r) (b k : Nat) (l s : Pop) :
    Strict r (l ++ ((b+1+k) :: block (k+1) b s))
             (l ++ block (k+2) (b+1) s) := by
  induction k generalizing l with
  | zero =>
    have step := h.improve (l ++ [b+1]) s b
    rw [extend,extend] at step
    exact step
  | succ k ih =>
    have move := h.transfer l (block (k+1) b s) (b+1+k) b (Nat.le_add_right _ _)
    have rest := ih (l ++ [b+1])
    rw [extend,extend] at rest
    exact weak_strict h move rest

theorem replace_one (h : Fixed r) (add : Addition r)
    (b k : Nat) (pos : 0 < b) (l s : Pop) :
    Strict r (l ++ ((b+1+k) :: s)) (l ++ block (k+2) (b+1) s) := by
  have grow := add_block h add (l ++ [b+1+k]) s (k+1) b pos
  rw [extend,extend] at grow
  exact weak_strict h grow (equalize h b k l s)

-- Expand an arbitrary positive number n+1 of original lives.
-- The conclusion is a strict comparison even though both addition
-- and every equalizing transfer only preserve weak preference.
theorem expand (h : Fixed r) (add : Addition r)
    (b k n : Nat) (pos : 0 < b) (l s : Pop) :
    Strict r (l ++ block (n+1) (b+1+k) s)
      (l ++ block ((k+2)*(n+1)) (b+1) s) := by
  induction n generalizing l with
  | zero =>
    rw [Nat.mul_one]
    exact replace_one h add b k pos l s
  | succ n ih =>
    have rest := ih (l ++ [b+1+k])
    rw [extend,extend] at rest
    have finalStep := replace_one h add b k pos l (block ((k+2)*(n+1)) (b+1) s)
    rw [Nat.mul_succ (k+2) (n+1),block_add ((k+2)*(n+1)) (k+2)]
    exact strict_strict h rest finalStep

theorem repugnant (h : Fixed r) (add : Addition r)
    (b k n : Nat) (pos : 0 < b) :
    Strict r (uniform (n+1) (b+1+k)) (uniform ((k+2)*(n+1)) (b+1)) :=
  expand h add b k n pos [] []

-- Use a fixed low target of 2. Level 1 remains positive and available
-- for newcomers. The target is never the lowest positive grid point.
theorem arbitrarily_high (h : Fixed r) (add : Addition r) (k n : Nat) :
    Strict r (uniform (n+1) (2+k)) (uniform ((k+2)*(n+1)) 2) :=
  repugnant h add 1 k n (Nat.zero_lt_succ _)

theorem example_100 (h : Fixed r) (add : Addition r) :
    Strict r (uniform 1 100) (uniform 100 2) :=
  arbitrarily_high h add 98 0

-- "No strict loss" is weaker than "at least as good" in a partial
-- ordering. Local comparability closes the gap without global completeness.
theorem comparable_suffices [DecidableRel r] (safe : NoStrictLoss r) (compare : ComparableAdditions r) :
    Addition r := by
  intro l s a pos
  rcases compare l s a pos with yes | rev
  · exact yes
  · by_cases yes : r (l ++ s) (l ++ (a :: s))
    · exact yes
    · exact False.elim (safe l s a pos ⟨rev,yes⟩)

/- 40. Two countermodels. The first charges a critical level of one
   per life. It CAN compare different sizes. The second keeps its
   comparisons within each population size. Neither is asserted true. -/

def mass : Pop → Nat
  | [] => 0
  | a :: s => a + mass s

-- Compare mass(x)-length(x) with mass(y)-length(y) by cross addition,
-- avoiding truncated subtraction even on lists containing zeros.
def critical (x y : Pop) : Prop := mass x + y.length ≤ mass y + x.length

def within (x y : Pop) : Prop := x.length = y.length ∧ mass x ≤ mass y

theorem critical_trans (x y z : Pop) (p : critical x y) (q : critical y z) :
    critical x z := by
  unfold critical at *
  apply (Welfare.cancel_prefix y.length).mp
  have a := Nat.add_le_add_right p z.length
  have b := Nat.add_le_add_right q x.length
  rw [Nat.add_comm (mass x) y.length, Nat.add_assoc y.length,
      Nat.add_right_comm (mass y) x.length] at a
  rw [Nat.add_comm (mass z) y.length, Nat.add_assoc y.length] at b
  exact Nat.le_trans a b

theorem cons_critical (a : Nat) (x y : Pop) :
    critical (a::x) (a::y) ↔ critical x y := by
  change a + mass x + (y.length+1) ≤ a + mass y + (x.length+1) ↔ _
  rw [Nat.add_assoc a, Nat.add_assoc a]
  apply Iff.trans (Welfare.cancel_prefix a)
  exact ⟨Nat.le_of_succ_le_succ, Nat.succ_le_succ⟩

theorem mass_context (l x : Pop) : mass (l ++ x) = mass l + mass x := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih =>
    change a + mass (l ++ x) = a + mass l + mass x
    rw [ih,Nat.add_assoc]

theorem size_context (l x : Pop) : (l ++ x).length = l.length + x.length := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons _ l ih =>
    change (l ++ x).length + 1 = (l.length+1) + x.length
    rw [ih,Nat.succ_add]

-- Common verification: within a given size the two rankings agree.
theorem fixed_from_mass {r : Weak}
    (reflex : ∀ x, r x x) (trans : ∀ x y z, r x y → r y z → r x z)
    (same : ∀ x y : Pop, x.length = y.length → (r x y ↔ mass x ≤ mass y)) :
    Fixed r := by
  refine ⟨reflex,trans,?_,?_⟩
  · intro l s a
    have len : (l ++ (a :: s)).length = (l ++ ((a+1) :: s)).length := by
      rw [size_context,size_context]; rfl
    have lt : mass (l ++ (a :: s)) < mass (l ++ ((a+1) :: s)) := by
      rw [mass_context,mass_context]
      exact Nat.add_lt_add_left (Nat.add_lt_add_right (Nat.lt_succ_self a) (mass s)) _
    exact ⟨(same _ _ len).mpr (Nat.le_of_lt lt),
      fun back => Nat.not_lt_of_ge ((same _ _ len.symm).mp back) lt⟩
  · intro l s a b _
    apply (same _ _ (by rw [size_context,size_context]; rfl)).mpr
    rw [mass_context,mass_context]
    apply Nat.add_le_add (Nat.le_refl _)
    change a+1 + (b + mass s) ≤ b+1 + (a + mass s)
    rw [Nat.succ_add,Nat.succ_add,Nat.add_left_comm a b]
    exact Nat.le_refl _

theorem critical_fixed : Fixed critical := by
  apply fixed_from_mass (fun _ => Nat.le_refl _) critical_trans
  intro x y eq
  unfold critical
  rw [eq,Nat.add_comm (mass x),Nat.add_comm (mass y)]
  exact Welfare.cancel_prefix _

theorem critical_addition : Addition critical := by
  intro l s a pos
  induction l with
  | nil =>
    change mass s + (s.length+1) ≤ a + mass s + s.length
    rw [Nat.add_assoc a, ← Nat.add_assoc (mass s), Nat.add_comm _ 1]
    exact Nat.add_le_add pos (Nat.le_refl _)
  | cons t l ih => exact (cons_critical t _ _).mpr ih

theorem critical_complete (x y : Pop) : critical x y ∨ critical y x :=
  Nat.le_total _ _

theorem ones (n : Nat) : mass (uniform n 1) = n ∧ (uniform n 1).length = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    change 1 + mass (uniform n 1) = n+1 ∧ (uniform n 1).length + 1 = n+1
    rw [ih.1,ih.2,Nat.add_comm 1]
    exact ⟨rfl,rfl⟩

-- All level-1 lives have zero net contribution here. This model
-- satisfies every premise of repugnant, including strong addition.
theorem level_one_boundary (n : Nat) :
    Strict critical (uniform n 1) (uniform 1 100) := by
  unfold Strict critical
  rw [(ones n).1,(ones n).2]
  change n+1 ≤ 100+n ∧ ¬ 100+n ≤ n+1
  rw [Nat.add_comm 100 n]
  have lt := Nat.add_lt_add_left (by decide : 1 < 100) n
  exact ⟨Nat.le_of_lt lt,Nat.not_le.mpr lt⟩

theorem mass_twos (n : Nat) : mass (uniform n 2) = n+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2 + mass (uniform n 2) = n+1+(n+1)
    rw [ih, Nat.add_add_add_comm n 1 n 1,Nat.add_comm 2]

-- Sharp for the example: a smaller level-2 population fails to beat
-- the original in at least one ranking satisfying the assumptions.
theorem sharp_bound (n : Nat) (small : n < 100) :
    ¬ Strict critical (uniform 1 100) (uniform n 2) := by
  intro win
  apply win.2
  unfold critical
  have len : (uniform n 2).length = n :=
    (block_length n 2 []).trans (Nat.zero_add n)
  rw [len,mass_twos]
  change n+n+1 ≤ 100+n
  rw [Nat.add_assoc,Nat.add_comm 100]
  exact Nat.add_le_add (Nat.le_refl n) small

theorem within_fixed : Fixed within := by
  refine fixed_from_mass (fun _ => ⟨rfl,Nat.le_refl _⟩)
    (fun _ _ _ a b => ⟨a.1.trans b.1,Nat.le_trans a.2 b.2⟩) ?_
  exact fun _ _ len => ⟨fun h => h.2, fun h => ⟨len,h⟩⟩

theorem incomparable_addition (l s : Pop) (a : Nat) :
    ¬ within (l ++ s) (l ++ (a::s)) ∧ ¬ within (l ++ (a::s)) (l ++ s) := by
  have diff : (l ++ s).length ≠ (l ++ (a::s)).length := by
    rw [size_context,size_context]
    exact Nat.ne_of_lt (Nat.lt_succ_self _)
  exact ⟨fun h => diff h.1, fun h => diff h.1.symm⟩

theorem weak_wording_insufficient :
    Fixed within ∧ NoStrictLoss within ∧ ¬ Addition within ∧
    ¬ Strict within (uniform 1 100) (uniform 100 2) := by
  refine ⟨within_fixed, fun l s a _ h => (incomparable_addition l s a).2 h.1,
    fun h => (incomparable_addition [] [] 1).1 (h [] [] 1 (by decide)), ?_⟩
  intro win
  exact (by decide : (1:Nat) ≠ 100) win.1.1

/- 41. What changes if we refine the welfare grid?
   One old unit equals two new ones. The finer grid adds a positive
   intermediate level below the old level 1. We require agreement on
   the comparisons expressible on both grids, not on all new cases.
   "fine" must itself satisfy the ethics of addition and transfer.
   This is a new premise about possible lives and their comparisons. -/

def Refines (coarse fine : Weak) : Prop :=
  ∀ n m a b, coarse (uniform n a) (uniform m b) ↔
    fine (uniform n (a+a)) (uniform m (b+b))

theorem refinement_reaches_one {coarse fine : Weak} (consistent : Refines coarse fine)
    (h : Fixed fine) (add : Addition fine) (d n : Nat) :
    Strict coarse (uniform (n+1) (d+1)) (uniform (((d+1)+(d+1))*(n+1)) 1) := by
  have win := arbitrarily_high h add (d+d) n
  have eq : d+1+(d+1) = 2+(d+d) :=
    (Nat.add_add_add_comm d 1 d 1).trans (Nat.add_comm (d+d) 2)
  rw [Nat.add_comm (d+d) 2, ← eq] at win
  exact ⟨(consistent _ _ _ _).mpr win.1, fun back => win.2 ((consistent _ _ _ _).mp back)⟩

theorem refinement_example {coarse fine : Weak} (consistent : Refines coarse fine)
    (h : Fixed fine) (add : Addition fine) :
    Strict coarse (uniform 1 100) (uniform 200 1) :=
  refinement_reaches_one consistent h add 99 0

-- Treating the first positive point as a privileged population threshold
-- is incompatible with preserving this entire package on refinement.
theorem critical_cannot_extend {fine : Weak} (h : Fixed fine) (add : Addition fine) :
    ¬ Refines critical fine :=
  fun consistent => (level_one_boundary 200).2 (refinement_example consistent h add).1

-- The refinement premise is consistent: ordinary total welfare witnesses it.
def totalRule (x y : Pop) := mass x ≤ mass y

theorem total_fixed : Fixed totalRule :=
  fixed_from_mass (fun _ => Nat.le_refl _) (fun _ _ _ => Nat.le_trans)
    (fun _ _ _ => Iff.rfl)

theorem total_addition : Addition totalRule := by
  intro l s a _
  unfold totalRule
  rw [mass_context,mass_context]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.le_add_left _ _)

theorem double_mass (n a : Nat) :
    mass (uniform n (a+a)) = mass (uniform n a) + mass (uniform n a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change a+a + mass (uniform n (a+a)) =
      (a + mass (uniform n a)) + (a + mass (uniform n a))
    rw [ih,Nat.add_add_add_comm a a]

theorem total_refines : Refines totalRule totalRule := by
  intro n m a b
  unfold totalRule
  rw [double_mass,double_mass]
  constructor
  · exact fun h => Nat.add_le_add h h
  · intro h
    apply Nat.le_of_not_lt
    intro lt
    exact Nat.not_lt_of_ge h (Nat.lt_trans (Nat.add_lt_add_right lt _)
      (Nat.add_lt_add_left lt _))

end Population
