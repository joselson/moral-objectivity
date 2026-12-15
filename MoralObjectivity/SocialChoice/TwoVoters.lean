/-! # A voting impossibility for two voters and three alternatives -/

namespace TwoVoters

/- 32. Arrow-style result for two voters and three alternatives.
   This section is separate from the welfare-scale theorems.
   Inputs contain only strict ordinal preferences, outputs permit ties.
   Rather than assuming a voting formula, consider any domain of
   profiles containing all the required pairs of strict rankings.
   A voter dictates if their strict preference always prevails.

   The proof works with only these pieces of the usual hypotheses:
   completeness on split votes, unanimity, transitivity, and IIA on
   splits. The latter says that retaining exactly who supports which
   side preserves the social comparison, regardless of the third option.
   Reference: https://plato.stanford.edu/entries/social-choice/ §3. -/

variable {A P : Type}

structure Rule (A P : Type) where
  prefers : P → Bool → A → A → Prop
  weak : P → A → A → Prop  -- at least as good as
  strictInput : ∀ p i x y, x ≠ y → prefers p i x y ∨ prefers p i y x
  asymmetric : ∀ p i x y, prefers p i x y → ¬ prefers p i y x
  transInput : ∀ p i x y z, prefers p i x y → prefers p i y z → prefers p i x z
  complete : ∀ p x y, weak p x y ∨ weak p y x
  trans : ∀ p x y z, weak p x y → weak p y z → weak p x z
  unanimous : ∀ p i x y, prefers p i x y → prefers p (!i) x y →
    weak p x y ∧ ¬ weak p y x
  iia : ∀ p q i x y, prefers p i x y → prefers p (!i) y x →
    prefers q i x y → prefers q (!i) y x → weak p x y → weak q x y
  rich : ∀ i a b c d e f, a ≠ b → b ≠ c → a ≠ c → d ≠ e → e ≠ f → d ≠ f →
    ∃ p, prefers p i a b ∧ prefers p i b c ∧ prefers p (!i) d e ∧ prefers p (!i) e f

variable (r : Rule A P)

def Wins (i : Bool) (x y : A) : Prop :=
  ∀ p, r.prefers p i x y → r.prefers p (!i) y x →
    r.weak p x y ∧ ¬ r.weak p y x

def WeakWin (i : Bool) (x y : A) : Prop :=
  ∀ p, r.prefers p i x y → r.prefers p (!i) y x → r.weak p x y

theorem weaken {i : Bool} {x y : A} (h : Wins r i x y) : WeakWin r i x y :=
  fun p a b => (h p a b).1

-- IIA propagates a strict social comparison in both directions.
theorem transfer {i : Bool} {x y : A} {p : P}
    (a : r.prefers p i x y) (b : r.prefers p (!i) y x)
    (win : r.weak p x y ∧ ¬ r.weak p y x) : Wins r i x y := by
  intro q c d
  refine ⟨r.iia p q i x y a b c d win.1, ?_⟩
  intro rev
  have inv : (!(!i)) = i := by cases i <;> rfl
  apply win.2
  exact r.iia q p (!i) y x d (inv.symm ▸ c) b (inv.symm ▸ a) rev

-- Even a weak win on x over y implies two strict wins involving z.
theorem spread {i : Bool} {x y z : A} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (w : WeakWin r i x y) : Wins r i x z ∧ Wins r i z y := by
  constructor
  · -- i: x > y > z. Other: y > z > x. Both rank y above z.
    obtain ⟨p,a,b,c,d⟩ := r.rich i x y z y z x xy yz xz yz xz.symm xy.symm
    have h := w p a (r.transInput p (!i) y z x c d)
    have u := r.unanimous p i y z b c
    exact transfer r (r.transInput p i x y z a b) d
      ⟨r.trans p x y z h u.1, fun back => u.2 (r.trans p z x y back h)⟩
  · -- i: z > x > y. Other: y > z > x. Both rank z above x.
    obtain ⟨p,a,b,c,d⟩ := r.rich i z x y y z x xz.symm xy yz.symm yz xz.symm xy.symm
    have h := w p b (r.transInput p (!i) y z x c d)
    have u := r.unanimous p i z x a d
    exact transfer r (r.transInput p i z x y a b) c
      ⟨r.trans p z x y u.1 h, fun back => u.2 (r.trans p x y z h back)⟩

def Dictates (i : Bool) : Prop :=
  ∀ p x y, r.prefers p i x y → r.weak p x y ∧ ¬ r.weak p y x

theorem all_pairs {i : Bool} {x y z : A}
    (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (three : ∀ t, t = x ∨ t = y ∨ t = z)
    (w : WeakWin r i x y) : Dictates r i := by
  obtain ⟨wxz,wzy⟩ := spread r xy yz xz w
  obtain ⟨wxy,wyz⟩ := spread r xz yz.symm xy (weaken r wxz)
  have wzx := (spread r yz.symm xy.symm xz.symm (weaken r wzy)).1
  have wyx := (spread r yz xz.symm xy.symm (weaken r wyz)).1
  intro p a b pref
  have ne : a ≠ b := by
    intro eq
    subst b
    exact r.asymmetric p i a a pref pref
  rcases r.strictInput p (!i) a b ne with same | opp
  · exact r.unanimous p i a b pref same
  · have all : Wins r i a b := by
      rcases three a with rfl | rfl | rfl <;>
        rcases three b with rfl | rfl | rfl <;>
        first | exact False.elim (ne rfl) | assumption
    exact all p pref opp

theorem dictatorship {x y z : A} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (three : ∀ t, t = x ∨ t = y ∨ t = z) : ∃ i, Dictates r i := by
  obtain ⟨p,a,_,b,_⟩ := r.rich true x y z y x z xy yz xz xy.symm xz yz
  rcases r.complete p x y with left | right
  · exact ⟨true, all_pairs r xy yz xz three
      (fun q c d => r.iia p q true x y a b c d left)⟩
  · have reorder : ∀ t, t = y ∨ t = x ∨ t = z := by
      intro t
      rcases three t with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    exact ⟨false, all_pairs r xy.symm xz yz reorder
      (fun q c d => r.iia p q false y x b a c d right)⟩

theorem impossibility {x y z : A} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (three : ∀ t, t = x ∨ t = y ∨ t = z) (noDictator : ∀ i, ¬ Dictates r i) :
    False := by
  obtain ⟨i,dict⟩ := dictatorship r xy yz xz three
  exact noDictator i dict

/- 33. Consistency check for the Arrow-style model. Each voter can
   submit any of six strict rankings. Always copy one chosen ballot.
   Verify the premises and exhibit a profile where the other voter loses. -/
inductive Option3 where | a | b | c deriving DecidableEq
inductive Ballot where | abc | acb | bac | bca | cab | cba
open Option3 Ballot

def level : Ballot → Option3 → Nat
  | abc => fun | a => 3 | b => 2 | c => 1
  | acb => fun | a => 3 | b => 1 | c => 2
  | bac => fun | a => 2 | b => 3 | c => 1
  | bca => fun | a => 1 | b => 3 | c => 2
  | cab => fun | a => 2 | b => 1 | c => 3
  | cba => fun | a => 1 | b => 2 | c => 3

theorem ballot_strict (v : Ballot) (x y : Option3) :
    x ≠ y → level v y < level v x ∨ level v x < level v y := by
  cases v <;> cases x <;> cases y <;> decide

def ballotFor : Option3 → Option3 → Ballot
  | a,b => abc | a,c => acb | b,a => bac
  | b,c => bca | c,a => cab | c,b => cba
  | _,_ => abc

theorem realizes (x y z : Option3) : x ≠ y → y ≠ z → x ≠ z →
    level (ballotFor x y) y < level (ballotFor x y) x ∧
    level (ballotFor x y) z < level (ballotFor x y) y := by
  cases x <;> cases y <;> cases z <;> decide

abbrev Poll := Bool → Ballot

def copyBallot (chosen : Bool) : Rule Option3 Poll where
  prefers p i x y := level (p i) y < level (p i) x
  weak p x y := level (p chosen) y ≤ level (p chosen) x
  strictInput p i := ballot_strict (p i)
  asymmetric _ _ _ _ := Nat.lt_asymm
  transInput _ _ _ _ _ h g := Nat.lt_trans g h
  complete _ _ _ := Nat.le_total _ _
  trans _ _ _ _ h g := Nat.le_trans g h
  unanimous p i x y h g := by
    have winner : level (p chosen) y < level (p chosen) x := by
      cases chosen <;> cases i <;> first | exact h | exact g
    exact ⟨Nat.le_of_lt winner,Nat.not_le.mpr winner⟩
  iia p q i x y _ b1 c1 _ h := by
    cases chosen <;> cases i <;>
      first | exact Nat.le_of_lt c1 | exact False.elim (Nat.not_lt_of_ge h b1)
  rich i x y z u v w xy yz xz uv vw uw := by
    have h := realizes x y z xy yz xz
    have g := realizes u v w uv vw uw
    cases i
    · exact ⟨(fun | false => ballotFor x y | true => ballotFor u v),h.1,h.2,g⟩
    · exact ⟨(fun | true => ballotFor x y | false => ballotFor u v),h.1,h.2,g⟩

theorem witness (chosen : Bool) :
    Dictates (copyBallot chosen) chosen ∧ ¬ Dictates (copyBallot chosen) (!chosen) := by
  constructor
  · intro p x y h
    exact ⟨Nat.le_of_lt h, Nat.not_le.mpr h⟩
  · intro other
    cases chosen
    · have h : 3 ≤ 1 :=
        (other (fun | false => abc | true => cba) c a (by exact Nat.lt_succ_of_le (by decide : 1 ≤ 2))).1
      exact (by decide : ¬ 3 ≤ 1) h
    · have h : 3 ≤ 1 :=
        (other (fun | true => abc | false => cba) c a (by exact Nat.lt_succ_of_le (by decide : 1 ≤ 2))).1
      exact (by decide : ¬ 3 ≤ 1) h

end TwoVoters
