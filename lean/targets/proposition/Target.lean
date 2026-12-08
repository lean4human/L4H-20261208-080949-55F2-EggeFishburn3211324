import Mathlib

/-- A Fishburn permutation has no adjacent ascent whose first entry has its
immediate predecessor in value at a later position. Indices are zero-based. -/
def EggeFishburn3211324.isFishburn (p : List ℕ) : Prop :=
  ∀ i j, i + 1 < j → j < p.length →
    ¬ (p.getD i 0 = p.getD j 0 + 1 ∧ p.getD j 0 + 1 < p.getD (i + 1) 0)

/-- A classical pattern occurs if replacing its ranks by increasing values
gives a sublist of the permutation. -/
def EggeFishburn3211324.occurs (pattern p : List ℕ) : Prop :=
  let ranks := pattern.foldr max 0
  ∃ value : ℕ → ℕ,
    (∀ r, 1 ≤ r → r < ranks → value r < value (r + 1)) ∧
    (∀ r, 1 ≤ r → r ≤ ranks → value r ∈ p) ∧
    (pattern.map value).Sublist p

/-- Fishburn permutations of 1 through n avoiding each listed classical pattern. -/
def EggeFishburn3211324.avoiders (n : ℕ) (patterns : List (List ℕ)) : Set (List ℕ) :=
  {p | p.Perm (List.range' 1 n) ∧ EggeFishburn3211324.isFishburn p ∧
    ∀ pattern ∈ patterns, ¬ EggeFishburn3211324.occurs pattern p}

/-- Egge, arXiv:2208.01484v1, Conjecture 10.17, equation (39).
Multiplying by 2 lets us write the polynomial exactly over the integers. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let count := (EggeFishburn3211324.avoiders n [[3, 2, 1], [1, 3, 2, 4]]).ncard
    (2 : ℤ) * (count : ℤ) = 3 * (n : ℤ)^2 - 13 * (n : ℤ) + 20
