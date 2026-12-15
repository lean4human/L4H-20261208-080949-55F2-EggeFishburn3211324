import Pattern
import FishburnInsertion


namespace EggeFishburn3211324

def shift (cut index : ℕ) : ℕ := if index < cut then index else index + 1

theorem shift_mono (cut : ℕ) : StrictMono (shift cut) := by
  intro i j hij
  unfold shift
  split <;> split <;> omega

theorem shift_lt_iff (cut index : ℕ) : shift cut index < cut ↔ index < cut := by
  unfold shift
  split <;> omega

theorem cut_lt_shift_iff (cut index : ℕ) : cut < shift cut index ↔ cut ≤ index := by
  unfold shift
  split <;> omega

theorem length_insert_max {p : List ℕ} {cut m : ℕ} (hcut : cut ≤ p.length) :
    (p.insertIdx cut m).length = p.length + 1 :=
  List.length_insertIdx_of_le_length hcut _

theorem getD_insert_max {p : List ℕ} {cut m : ℕ} (hcut : cut ≤ p.length) :
    (p.insertIdx cut m).getD cut 0 = m := by
  have hlen := length_insert_max (m := m) hcut
  rw [List.getD_eq_getElem _ _ (by omega), List.getElem_insertIdx_self]

theorem getD_insert_shift {p : List ℕ} {cut m i : ℕ} (hcut : cut ≤ p.length)
    (hi : i < p.length) :
    (p.insertIdx cut m).getD (shift cut i) 0 = p.getD i 0 := by
  have hlen := length_insert_max (m := m) hcut
  by_cases h : i < cut
  · rw [shift, ite_eq_left h, List.getD_eq_getElem _ _ (by omega),
      List.getElem_insertIdx_of_lt h, List.getD_eq_getElem _ _ hi]
  · rw [shift, ite_eq_right h, List.getD_eq_getElem _ _ (by omega),
      List.getElem_insertIdx_of_gt (by omega), List.getD_eq_getElem _ _ hi]
    simp only [Nat.add_sub_cancel]

theorem exists_shift {p : List ℕ} {cut m i : ℕ} (hcut : cut ≤ p.length)
    (hi : i < (p.insertIdx cut m).length) (hne : i ≠ cut) :
    ∃ j < p.length, shift cut j = i := by
  have hlen := length_insert_max (m := m) hcut
  by_cases h : i < cut
  · exact ⟨i, by omega, by simp [shift, h]⟩
  · have hj : ¬ i - 1 < cut := by omega
    exact ⟨i - 1, by omega, by simp only [shift, ite_eq_right hj]; omega⟩

theorem getD_insert_le_max {p : List ℕ} {cut m i : ℕ} (hcut : cut ≤ p.length)
    (hmax : ∀ a ∈ p, a < m) (hi : i < (p.insertIdx cut m).length) :
    (p.insertIdx cut m).getD i 0 ≤ m := by
  by_cases h : i = cut
  · rw [h, getD_insert_max hcut]
  · obtain ⟨j, hj, rfl⟩ := exists_shift hcut hi h
    rw [getD_insert_shift hcut hj, List.getD_eq_getElem _ _ hj]
    exact (hmax _ (List.getElem_mem hj)).le

theorem avoids321_insert_max {p : List ℕ} {cut m : ℕ} (hcut : cut ≤ p.length)
    (hmax : ∀ a ∈ p, a < m) :
    ¬ occurs [3, 2, 1] (p.insertIdx cut m) ↔
      (¬ occurs [3, 2, 1] p) ∧
        ∀ j k, cut ≤ j → j < k → k < p.length → ¬ p.getD k 0 < p.getD j 0 := by
  let child := p.insertIdx cut m
  have hlen : child.length = p.length + 1 := length_insert_max hcut
  have htop : child.getD cut 0 = m := getD_insert_max hcut
  have hshift (i : ℕ) (hi : i < p.length) : child.getD (shift cut i) 0 = p.getD i 0 :=
    getD_insert_shift hcut hi
  have hbound (i : ℕ) (hi : i < child.length) : child.getD i 0 ≤ m :=
    getD_insert_le_max hcut hmax hi
  rw [occurs321_iff, occurs321_iff]
  change (¬ ∃ i j k, i < j ∧ j < k ∧ k < child.length ∧
      child.getD k 0 < child.getD j 0 ∧ child.getD j 0 < child.getD i 0) ↔ _
  constructor
  · intro ha
    constructor
    · rintro ⟨i, j, k, hij, hjk, hk, hvk, hvj⟩
      exact ha ⟨shift cut i, shift cut j, shift cut k, shift_mono cut hij,
        shift_mono cut hjk, by unfold shift; split <;> omega,
        by rwa [hshift k hk, hshift j (by omega)],
        by rwa [hshift j (by omega), hshift i (by omega)]⟩
    · intro j k hj hjk hk hv
      have hm : p.getD j 0 < m := by
        rw [List.getD_eq_getElem _ _ (by omega : j < p.length)]
        exact hmax _ (List.getElem_mem _)
      exact ha ⟨cut, shift cut j, shift cut k, (cut_lt_shift_iff cut j).mpr hj,
        shift_mono cut hjk, by unfold shift; split <;> omega,
        by rwa [hshift k hk, hshift j (by omega)], by rwa [hshift j (by omega), htop]⟩
  · rintro ⟨hparent, hsuffix⟩ ⟨i, j, k, hij, hjk, hk, hvk, hvj⟩
    have hjcut : j ≠ cut := by
      intro heq
      exact (not_lt_of_ge (hbound i (by omega))) (by rwa [heq, htop] at hvj)
    have hkcut : k ≠ cut := by
      intro heq
      exact (not_lt_of_ge (hbound j (by omega))) (by rwa [heq, htop] at hvk)
    obtain ⟨a, ha, rfl⟩ := exists_shift (m := m) hcut (by omega : j < child.length) hjcut
    obtain ⟨b, hb, rfl⟩ := exists_shift (m := m) hcut hk hkcut
    have hab := (shift_mono cut).lt_iff_lt.mp hjk
    rw [hshift b hb, hshift a ha] at hvk
    by_cases hic : i = cut
    · exact hsuffix a b ((cut_lt_shift_iff cut a).mp (hic ▸ hij)) hab hb hvk
    · obtain ⟨c, hc, rfl⟩ := exists_shift (m := m) hcut (by omega : i < child.length) hic
      rw [hshift a ha, hshift c hc] at hvj
      exact hparent ⟨c, a, b, (shift_mono cut).lt_iff_lt.mp hij, hab, hb, hvk, hvj⟩

theorem avoids132_insert_max {p : List ℕ} {cut m : ℕ} (hcut : cut ≤ p.length)
    (hmax : ∀ a ∈ p, a < m) :
    ¬ occurs [1, 3, 2] (p.insertIdx cut m) ↔
      (¬ occurs [1, 3, 2] p) ∧
        ∀ i k, i < cut → cut ≤ k → k < p.length → ¬ p.getD i 0 < p.getD k 0 := by
  let child := p.insertIdx cut m
  have hlen : child.length = p.length + 1 := length_insert_max hcut
  have htop : child.getD cut 0 = m := getD_insert_max hcut
  have hshift (i : ℕ) (hi : i < p.length) : child.getD (shift cut i) 0 = p.getD i 0 :=
    getD_insert_shift hcut hi
  have hbound (i : ℕ) (hi : i < child.length) : child.getD i 0 ≤ m :=
    getD_insert_le_max hcut hmax hi
  rw [occurs132_iff, occurs132_iff]
  change (¬ ∃ i j k, i < j ∧ j < k ∧ k < child.length ∧
      child.getD i 0 < child.getD k 0 ∧ child.getD k 0 < child.getD j 0) ↔ _
  constructor
  · intro ha
    constructor
    · rintro ⟨i, j, k, hij, hjk, hk, hvi, hvk⟩
      exact ha ⟨shift cut i, shift cut j, shift cut k, shift_mono cut hij,
        shift_mono cut hjk, by unfold shift; split <;> omega,
        by rwa [hshift i (by omega), hshift k hk],
        by rwa [hshift k hk, hshift j (by omega)]⟩
    · intro i k hi hck hk hv
      have hm : p.getD k 0 < m := by
        rw [List.getD_eq_getElem _ _ hk]
        exact hmax _ (List.getElem_mem _)
      exact ha ⟨shift cut i, cut, shift cut k, (shift_lt_iff cut i).mpr hi,
        (cut_lt_shift_iff cut k).mpr hck, by unfold shift; split <;> omega,
        by rwa [hshift i (by omega), hshift k hk], by rwa [hshift k hk, htop]⟩
  · rintro ⟨hparent, hcross⟩ ⟨i, j, k, hij, hjk, hk, hvi, hvk⟩
    have hic : i ≠ cut := by
      intro heq
      exact (not_lt_of_ge (hbound k hk)) (by rwa [heq, htop] at hvi)
    have hkc : k ≠ cut := by
      intro heq
      exact (not_lt_of_ge (hbound j (by omega))) (by rwa [heq, htop] at hvk)
    obtain ⟨a, ha, rfl⟩ := exists_shift (m := m) hcut (by omega : i < child.length) hic
    obtain ⟨b, hb, rfl⟩ := exists_shift (m := m) hcut hk hkc
    rw [hshift a ha, hshift b hb] at hvi
    by_cases hjc : j = cut
    · exact hcross a b ((shift_lt_iff cut a).mp (hjc ▸ hij))
        ((cut_lt_shift_iff cut b).mp (hjc ▸ hjk)) hb hvi
    · obtain ⟨c, hc, rfl⟩ := exists_shift (m := m) hcut (by omega : j < child.length) hjc
      rw [hshift b hb, hshift c hc] at hvk
      exact hparent ⟨a, c, b, (shift_mono cut).lt_iff_lt.mp hij,
        (shift_mono cut).lt_iff_lt.mp hjk, hb, hvi, hvk⟩

theorem avoids1324_insert_max {p : List ℕ} {cut m : ℕ} (hcut : cut ≤ p.length)
    (hmax : ∀ a ∈ p, a < m) :
    ¬ occurs [1, 3, 2, 4] (p.insertIdx cut m) ↔
      (¬ occurs [1, 3, 2, 4] p) ∧
        ∀ i j k, i < j → j < k → k < cut →
          ¬ (p.getD i 0 < p.getD k 0 ∧ p.getD k 0 < p.getD j 0) := by
  let child := p.insertIdx cut m
  have hlen : child.length = p.length + 1 := length_insert_max hcut
  have htop : child.getD cut 0 = m := getD_insert_max hcut
  have hshift (i : ℕ) (hi : i < p.length) : child.getD (shift cut i) 0 = p.getD i 0 :=
    getD_insert_shift hcut hi
  have hbound (i : ℕ) (hi : i < child.length) : child.getD i 0 ≤ m :=
    getD_insert_le_max hcut hmax hi
  rw [occurs1324_iff, occurs1324_iff]
  change (¬ ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < child.length ∧
      child.getD i 0 < child.getD k 0 ∧ child.getD k 0 < child.getD j 0 ∧
      child.getD j 0 < child.getD l 0) ↔ _
  constructor
  · intro ha
    constructor
    · rintro ⟨i, j, k, l, hij, hjk, hkl, hl, hvi, hvk, hvj⟩
      exact ha ⟨shift cut i, shift cut j, shift cut k, shift cut l, shift_mono cut hij,
        shift_mono cut hjk, shift_mono cut hkl, by unfold shift; split <;> omega,
        by rwa [hshift i (by omega), hshift k (by omega)],
        by rwa [hshift k (by omega), hshift j (by omega)],
        by rwa [hshift j (by omega), hshift l hl]⟩
    · intro i j k hij hjk hkc hv
      have hm : p.getD j 0 < m := by
        rw [List.getD_eq_getElem _ _ (by omega : j < p.length)]
        exact hmax _ (List.getElem_mem _)
      exact ha ⟨shift cut i, shift cut j, shift cut k, cut, shift_mono cut hij,
        shift_mono cut hjk, (shift_lt_iff cut k).mpr hkc, by omega,
        by rw [hshift i (by omega), hshift k (by omega)]; exact hv.1,
        by rw [hshift k (by omega), hshift j (by omega)]; exact hv.2,
        by rwa [hshift j (by omega), htop]⟩
  · rintro ⟨hparent, hprefix⟩ ⟨i, j, k, l, hij, hjk, hkl, hl, hvi, hvk, hvj⟩
    have hic : i ≠ cut := by
      intro heq
      exact (not_lt_of_ge (hbound k (by omega))) (by rwa [heq, htop] at hvi)
    have hjc : j ≠ cut := by
      intro heq
      exact (not_lt_of_ge (hbound l hl)) (by rwa [heq, htop] at hvj)
    have hkc : k ≠ cut := by
      intro heq
      exact (not_lt_of_ge (hbound j (by omega))) (by rwa [heq, htop] at hvk)
    obtain ⟨a, ha, rfl⟩ := exists_shift (m := m) hcut (by omega : i < child.length) hic
    obtain ⟨b, hb, rfl⟩ := exists_shift (m := m) hcut (by omega : j < child.length) hjc
    obtain ⟨c, hc, rfl⟩ := exists_shift (m := m) hcut (by omega : k < child.length) hkc
    have hab := (shift_mono cut).lt_iff_lt.mp hij
    have hbc := (shift_mono cut).lt_iff_lt.mp hjk
    rw [hshift a ha, hshift c hc] at hvi
    rw [hshift c hc, hshift b hb] at hvk
    by_cases hlc : l = cut
    · exact hprefix a b c hab hbc ((shift_lt_iff cut c).mp (hlc ▸ hkl)) ⟨hvi, hvk⟩
    · obtain ⟨d, hd, rfl⟩ := exists_shift (m := m) hcut hl hlc
      rw [hshift b hb, hshift d hd] at hvj
      exact hparent ⟨a, b, c, d, hab, hbc, (shift_mono cut).lt_iff_lt.mp hkl, hd,
        hvi, hvk, hvj⟩

end EggeFishburn3211324
