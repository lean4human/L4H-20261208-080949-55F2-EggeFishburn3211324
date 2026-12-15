import Structure


namespace EggeFishburn3211324

theorem ascending_tail_of_avoids132 {n : ℕ} {p : List ℕ} (hn : 1 ≤ n)
    (hp : p ∈ Family n) (h132 : ¬ occurs [1, 3, 2] p) :
    ∀ i j, 1 ≤ i → i < j → j < p.length → p.getD i 0 < p.getD j 0 := by
  intro i j hi hij hj
  have hperm := (family_iff.mp hp).1
  have hpj := getD_bounds hperm hj
  have hne : p.getD i 0 ≠ p.getD j 0 := fun h =>
    (Nat.ne_of_lt hij) ((getD_inj_perm hperm (by omega) hj).mp h)
  have below (k : ℕ) (hk : k < i) (hv : p.getD k 0 = 1) :
      p.getD i 0 < p.getD j 0 := by
    by_contra! hnlt
    have hkj : p.getD k 0 ≠ p.getD j 0 := fun h =>
      (Nat.ne_of_lt (by omega : k < j)) ((getD_inj_perm hperm (by omega) hj).mp h)
    exact h132 ((occurs132_iff p).mpr ⟨k, i, j, hk, hij, hj, by omega, by omega⟩)
  rcases one_at_start hn hp with h0 | h1
  · exact below 0 (by omega) h0
  · by_cases hi' : i = 1
    · subst i
      omega
    · exact below 1 (by omega) h1

theorem head_one_of_active_small {n : ℕ} {p : List ℕ} (hn : 1 ≤ n)
    (hp : p ∈ Family n) {cut : ℕ} (hc : cut < 2) (ha : Active p cut) :
    p.getD 0 0 = 1 := by
  have hperm := (family_iff.mp hp).1
  have hlen := length_perm hperm
  have hzero := getD_bounds hperm (by omega : 0 < p.length)
  by_contra h0
  rcases one_at_start hn hp with heq | h1
  · exact h0 heq
  have h1bound : 1 < p.length := by
    by_contra! hb
    rw [List.getD_eq_default _ _ hb] at h1
    omega
  interval_cases cut
  · exact ha.2.2.1 0 1 (by omega) (by omega) h1bound (by omega)
  · have hmem : p.getD 0 0 - 1 ∈ p := (mem_perm_iff hperm).mpr (by omega)
    obtain ⟨j, hj, hv⟩ := exists_getD_of_mem hmem
    have hj0 : j ≠ 0 := by
      intro heq
      subst j
      omega
    exact ha.2.1 0 j (by omega) (by omega) hj (by omega)

theorem one_in_active_prefix {n cut : ℕ} {p : List ℕ} (hp : p ∈ Family n)
    (hc : 0 < cut) (ha : Active p cut) :
    ∃ i < cut, p.getD i 0 = 1 := by
  have hlen := length_perm (family_iff.mp hp).1
  have hn : 1 ≤ n := by have := ha.1; omega
  by_cases hsmall : cut < 2
  · exact ⟨0, hc, head_one_of_active_small hn hp hsmall ha⟩
  rcases one_at_start hn hp with h0 | h1
  · exact ⟨0, hc, h0⟩
  · exact ⟨1, by omega, h1⟩

theorem no132_of_active_zero {p : List ℕ} (ha : Active p 0) :
    ¬ occurs [1, 3, 2] p := by
  rw [occurs132_iff]
  rintro ⟨_, j, k, _, hjk, hk, _, hvk⟩
  exact ha.2.2.1 j k (Nat.zero_le j) hjk hk hvk

theorem no132_of_active_end {p : List ℕ} (ha : Active p p.length) :
    ¬ occurs [1, 3, 2] p := by
  rw [occurs132_iff]
  rintro ⟨i, j, k, hij, hjk, hk, hvi, hvk⟩
  exact ha.2.2.2 i j k hij hjk hk ⟨hvi, hvk⟩

theorem active_iff_of_avoids132 {n cut : ℕ} {p : List ℕ} (hn : 1 ≤ n)
    (hp : p ∈ Family n) (h132 : ¬ occurs [1, 3, 2] p) :
    Active p cut ↔ cut ≤ p.length ∧ (p.getD 0 0 = 1 ∨ 2 ≤ cut) := by
  have hperm := (family_iff.mp hp).1
  have tail := ascending_tail_of_avoids132 hn hp h132
  have h132' := mt (occurs132_iff p).mpr h132
  have hfirst (h0 : p.getD 0 0 = 1) (j : ℕ) (hj : 0 < j) (hjl : j < p.length) :
      p.getD 0 0 < p.getD j 0 := by
    have hb := getD_bounds hperm hjl
    have hne := mt ((getD_inj_perm hperm (i := 0) (by omega) hjl).mp) (by omega : 0 ≠ j)
    omega
  constructor
  · intro ha
    refine ⟨ha.1, ?_⟩
    by_cases hc : 2 ≤ cut
    · exact Or.inr hc
    · exact Or.inl (head_one_of_active_small hn hp (by omega) ha)
  · rintro ⟨hcut, hc⟩
    refine ⟨hcut, ?_, ?_, ?_⟩
    · intro before later hbefore hlater hb
      have hpos : before < later := by omega
      rcases hc with h0 | h2
      · by_cases hb0 : before = 0
        · subst before
          have := hfirst h0 later hpos hb
          omega
        · have := tail before later (by omega) hpos hb
          omega
      · have := tail before later (by omega) hpos hb
        omega
    · intro j k hcj hjk hk
      by_cases hj0 : j = 0
      · subst j
        rcases hc with h0 | h2
        · exact not_lt_of_ge (hfirst h0 k hjk hk).le
        · omega
      · exact not_lt_of_ge (tail j k (by omega) hjk hk).le
    · intro i j k hij hjk hk hbad
      exact h132' ⟨i, j, k, hij, hjk, by omega, hbad⟩

end EggeFishburn3211324
