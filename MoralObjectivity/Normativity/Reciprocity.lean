/-! # Reciprocity and the scope of standing -/

namespace Reciprocity

/- 22. From a demand for reasons to reciprocal accountability.
   Alice asks Bob to justify a claim. Merely asking is compatible
   with Bob being free to decline. Claiming an entitlement is stronger.

   Suppose Alice says Bob OWES her an answer. What follows if Alice
   accepts that exchanging names in otherwise identical circumstances
   must preserve her verdicts? We hold the type of demand, evidence,
   prior undertakings and ability to respond fixed under the exchange.
   "owes" below first records endorsements, not their moral truth. -/

inductive Person where
  | alice | bob | outsider
  deriving DecidableEq

open Person

def swap : Person → Person
  | alice => bob
  | bob => alice
  | outsider => outsider

abbrev Standard := Person → Person → Prop
-- standard responder claimant: the responder owes the claimant an answer.

def Unbiased (standard : Standard) : Prop :=
  ∀ a b, standard a b ↔ standard (swap a) (swap b)

theorem reciprocity {standard : Standard} (names : Unbiased standard)
    (entitlement : standard bob alice) : standard alice bob :=
  (names bob alice).mp entitlement

-- A precise way in which a double standard can be criticized.
theorem inconsistent_demands {standard : Standard} (demand : standard bob alice)
    (exemption : ¬ standard alice bob) : ¬ Unbiased standard :=
  fun names => exemption (reciprocity names demand)

-- Nothing so far forces either demand. The refusal of both is symmetric.
theorem asking_without_entitlement :
    ∃ (asks standard : Standard), asks alice bob ∧ Unbiased standard ∧
      ¬ standard bob alice ∧ ¬ standard alice bob :=
  ⟨fun a b => a = alice ∧ b = bob, fun _ _ => False, ⟨rfl,rfl⟩,
   fun _ _ => Iff.rfl, fun h => h, fun h => h⟩

-- A limited rule covering both members of this discussion.
def member : Person → Prop
  | alice | bob => True
  | outsider => False

def discussion : Standard := fun a b => member a ∧ member b ∧ a ≠ b

theorem member_swap (x : Person) : member (swap x) ↔ member x := by
  cases x <;> exact Iff.rfl

theorem swap_twice (x : Person) : swap (swap x) = x := by
  cases x <;> rfl

theorem local_symmetry : Unbiased discussion := by
  intro a b
  constructor
  · rintro ⟨ha,hb,ne⟩
    refine ⟨(member_swap _).mpr ha, (member_swap _).mpr hb, ?_⟩
    intro eq
    exact ne ((swap_twice a).symm.trans ((congrArg swap eq).trans (swap_twice b)))
  · rintro ⟨ha,hb,ne⟩
    exact ⟨(member_swap _).mp ha, (member_swap _).mp hb,
      fun eq => ne (congrArg swap eq)⟩

theorem discussion_is_limited :
    Unbiased discussion ∧ discussion bob alice ∧ discussion alice bob ∧
    ¬ discussion alice outsider := by
  have demand : discussion bob alice := ⟨trivial,trivial,by decide⟩
  exact ⟨local_symmetry,demand,reciprocity local_symmetry demand,
    fun h => h.2.1⟩

-- A practice can have a constitutive rule even when the corresponding
-- moral demand is false. Honouring a local rule as objectively morally
-- binding needs a separate warrant.
def Sound (claims duties : Standard) : Prop :=
  ∀ a b, claims a b → duties a b

theorem sincere_but_mistaken :
    ∃ claims duties, Unbiased claims ∧ claims bob alice ∧
      ¬ duties alice bob ∧ ¬ Sound claims duties :=
  ⟨discussion, fun _ _ => False, local_symmetry, discussion_is_limited.2.1,
    fun h => h, fun sound => sound _ _ discussion_is_limited.2.1⟩

theorem warranted_reciprocity {claims duties : Standard}
    (names : Unbiased claims) (demand : claims bob alice)
    (sound : Sound claims duties) : duties alice bob :=
  sound _ _ (reciprocity names demand)

/- 23. How far can a rule internal to the practice reach?
   For a fixed kind of claim, someone can be represented in a discussion
   even if unable to speak. Consider every admissible discussion, not
   just today's. Grant local recognition and the further assumption that
   recognition in any such discussion confers standing outside it.
   Which parties must EVERY extension of those commitments recognize? -/

variable {Party Forum : Type}

def HasVoice (represented : Forum → Party → Prop) (x : Party) : Prop :=
  ∃ f, represented f x

def Local (represented recognized : Forum → Party → Prop) : Prop :=
  ∀ f x, represented f x → recognized f x

def CarriesOver (recognized : Forum → Party → Prop) (standing : Party → Prop) : Prop :=
  ∀ f x, recognized f x → standing x

-- Exact coverage test. For necessity choose a minimal interpretation:
-- only represented parties are recognized in each forum. Only parties
-- represented somewhere have standing. This satisfies both premises.
theorem standing_iff_voice (represented : Forum → Party → Prop) (x : Party) :
    (∀ recognized standing, Local represented recognized →
      CarriesOver recognized standing → standing x) ↔ HasVoice represented x := by
  constructor
  · intro forced
    exact forced represented (HasVoice represented) (fun _ _ h => h)
      (fun f _ h => ⟨f,h⟩)
  · rintro ⟨f,voice⟩ recognized standing localRule carry
    exact carry f x (localRule f x voice)

-- A proxy can include a party who never speaks. This yields standing
-- only for the modeled claim. It gives no rule to balance interests.
theorem represented_by_proxy {represented recognized : Forum → Party → Prop}
    {standing : Party → Prop} (localRule : Local represented recognized)
    (carry : CarriesOver recognized standing) {x : Party} {f : Forum}
    (speaks : Forum → Party → Prop) (silent : ∀ g, ¬ speaks g x)
    (proxy : represented f x) : standing x ∧ ¬ speaks f x :=
  ⟨carry f x (localRule f x proxy), silent f⟩

-- Without the carry-over premise even universal participation alone
-- cannot entail standing outside the practice.
theorem participation_alone_insufficient :
    ∃ (represented recognized : Unit → Person → Prop) (standing : Person → Prop),
      (∀ x, HasVoice represented x) ∧ Local represented recognized ∧
      ¬ standing outsider :=
  ⟨fun _ _ => True, fun _ _ => True, fun _ => False,
    fun _ => ⟨(),trivial⟩, fun _ _ _ => trivial, fun h => h⟩

end Reciprocity
