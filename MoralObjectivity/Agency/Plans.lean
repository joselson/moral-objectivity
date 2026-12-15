/-! # Agency over time and the possibility of delegation -/

namespace Agency

/- 7. Agency as a necessary means. Time is discrete. A history records
   the capacity to act at each step. Once lost, this particular capacity
   cannot return. A task may have effects long after the last required
   action. "work t" means the agent must personally act at step t.

   We hold other resources fixed and admit every prefix of active steps.
   CanExecute describes capacity, not a normative obligation to act.
   It models one given schedule, not all means of achieving an end. -/
structure History where
  active : Nat → Prop
  prior : ∀ {s t : Nat}, s ≤ t → active t → active s

def untilStep (n : Nat) : History where
  active t := t < n
  prior h ht := Nat.lt_of_le_of_lt h ht

def ongoing : History where
  active _ := True
  prior _ _ := trivial

def CanExecute (work : Nat → Prop) (h : History) : Prop :=
  ∀ t, work t → h.active t

def NecessaryAt (work : Nat → Prop) (t : Nat) : Prop :=
  ∀ h, CanExecute work h → h.active t

def Always (h : History) : Prop := ∀ t, h.active t

theorem feasible (work : Nat → Prop) : CanExecute work ongoing :=
  fun _ _ => trivial

-- A future action requires all earlier capacity, even during idle gaps.
theorem necessary_before {work : Nat → Prop} {s t : Nat}
    (due : work t) (earlier : s ≤ t) : NecessaryAt work s :=
  fun h can => h.prior earlier (can t due)

-- Exact boundary. A schedule can be executed without capacity at n
-- precisely when all personal actions occur strictly before n.
theorem cutoff_iff (work : Nat → Prop) (n : Nat) :
    (∃ h, CanExecute work h ∧ ¬ h.active n) ↔
      ∀ t, work t → t < n := by
  constructor
  · rintro ⟨h, can, off⟩ t due
    exact Nat.lt_of_not_ge (fun le => off (h.prior le (can t due)))
  · intro bound
    exact ⟨untilStep n, bound, Nat.lt_irrefl n⟩

-- A single final action at t permits loss of capacity at t+1.
def finalTask (t s : Nat) : Prop := s = t

theorem last_action (t : Nat) :
    NecessaryAt (finalTask t) t ∧ ¬ NecessaryAt (finalTask t) (t+1) := by
  refine ⟨necessary_before (t := t) rfl (Nat.le_refl t), ?_⟩
  intro need
  have can : CanExecute (finalTask t) (untilStep (t+1)) := by
    intro s eq
    change s = t at eq
    subst s
    exact Nat.lt_succ_self t
  exact Nat.lt_irrefl (t+1) (need _ can)

-- For the converse direction we assume an actual later task for every n.
def UnboundedWork (work : Nat → Prop) : Prop :=
  ∀ n, ∃ t, n ≤ t ∧ work t

theorem unbounded_needs_agency {work : Nat → Prop}
    (later : UnboundedWork work) (h : History) : CanExecute work h ↔ Always h := by
  constructor
  · intro can n
    obtain ⟨t, le, due⟩ := later n
    exact necessary_before due le h can
  · exact fun forever t _ => forever t

/- 8. Preference over complete histories. For one terminal goal G,
   h is weakly preferred to k when it succeeds whenever k does.
   Success ties with success. Failure ties with failure. An optimal
   history is at least as good as every alternative. This is a minimal
   means-end model, not a theory of every requirement of rationality. -/
def AtLeast (G : History → Prop) (h k : History) : Prop := G k → G h

def Optimal (G : History → Prop) (h : History) : Prop :=
  ∀ k, AtLeast G h k

theorem atLeast_refl (G : History → Prop) (h : History) : AtLeast G h h :=
  fun x => x

theorem atLeast_trans {G : History → Prop} {h k m : History}
    (hk : AtLeast G h k) (km : AtLeast G k m) : AtLeast G h m :=
  fun success => hk (km success)

theorem atLeast_total {G : History → Prop} (h k : History)
    [Decidable (G h)] : AtLeast G h k ∨ AtLeast G k h := by
  by_cases ok : G h
  · exact Or.inl (fun _ => ok)
  · exact Or.inr (fun success => False.elim (ok success))

theorem optimal_iff {G : History → Prop} (possible : ∃ k, G k) (h : History) :
    Optimal G h ↔ G h := by
  obtain ⟨k, success⟩ := possible
  exact ⟨fun opt => opt k success, fun ok _ _ => ok⟩

-- A controller issues a last command at t. Both releasing control
-- afterwards and retaining it forever are optimal for this task alone.
theorem task_alone_is_indifferent (t : Nat) :
    Optimal (CanExecute (finalTask t)) (untilStep (t+1)) ∧
    Optimal (CanExecute (finalTask t)) ongoing := by
  refine ⟨?_, fun _ _ => feasible _⟩
  intro _ _ s eq
  change s = t at eq
  subst s
  exact Nat.lt_succ_self t

-- Stronger test. A controller's goal is to hand over control exactly
-- after its last command. No evaluation by the controller after the
-- handover is required. Goal satisfaction is a fact about a history.
def Handover (t : Nat) (h : History) : Prop :=
  h.active t ∧ ¬ h.active (t+1)

theorem handover_possible (t : Nat) : Handover t (untilStep (t+1)) :=
  ⟨Nat.lt_succ_self t, Nat.lt_irrefl (t+1)⟩

theorem handover_optimal (t : Nat) (h : History) :
    Optimal (Handover t) h ↔
      (∀ s, s ≤ t → h.active s) ∧ ¬ h.active (t+1) := by
  apply Iff.trans (optimal_iff ⟨_, handover_possible t⟩ h)
  constructor
  · exact fun ok => ⟨fun _ le => h.prior le ok.1, ok.2⟩
  · exact fun ok => ⟨ok.1 t (Nat.le_refl t), ok.2⟩

theorem handover_strictly_preferred (t : Nat) :
    Optimal (Handover t) (untilStep (t+1)) ∧
    ¬ AtLeast (Handover t) ongoing (untilStep (t+1)) :=
  ⟨fun _ _ => handover_possible t,
    fun weak => (weak (handover_possible t)).2 trivial⟩

-- Even the entire preference relation, including unsuccessful
-- alternatives, can coincide for two different specifications of ends.
-- A monitor has a task at every step. An alternative specification
-- directly values continuing capacity. No experiment restricted to
-- these histories and preferences distinguishes their explanations.
theorem indistinguishable_rankings {work : Nat → Prop}
    (later : UnboundedWork work) (h k : History) :
    AtLeast (CanExecute work) h k ↔ AtLeast Always h k := by
  have x := unbounded_needs_agency later h
  have y := unbounded_needs_agency later k
  exact ⟨fun r a => x.mp (r (y.mpr a)), fun r a => x.mpr (r (y.mp a))⟩

-- A discriminating change to the environment: the remaining work can
-- be delegated after t. The same two histories remain available.
-- Only the requirement for personal intervention has changed.
theorem delegation_separates (t : Nat) :
    AtLeast (CanExecute (finalTask t)) (untilStep (t+1)) ongoing ∧
    ¬ AtLeast Always (untilStep (t+1)) ongoing :=
  ⟨(task_alone_is_indifferent t).1 ongoing,
    fun r => Nat.lt_irrefl (t+1) (r (fun _ => trivial) (t+1))⟩

end Agency
