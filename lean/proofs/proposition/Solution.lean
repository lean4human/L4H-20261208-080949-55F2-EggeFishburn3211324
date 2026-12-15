import Target
import Chains

open EggeFishburn3211324

/-- Count by insertion of the largest value. Deleting it recovers the parent
    and the insertion position. The parents avoiding 132 contribute
    m(m-1)+2 children, and each parent containing 132 with an active position
    contributes one child. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  let m := n - 1
  have hm : 2 ≤ m := by omega
  have hnm : n = m + 1 := by omega
  change (2 : ℤ) * ((Nat.card (Family n) : ℕ) : ℤ) =
    3 * (n : ℤ)^2 - 13 * (n : ℤ) + 20
  rw [hnm, card_family_succ m (by omega)]
  have hchain := twice_card_chain m hm
  have hsub : 1 ≤ m := by omega
  push_cast [Nat.cast_sub hsub]
  nlinarith
