import ActiveSites


namespace EggeFishburn3211324

theorem getD_insert_before {p : List ℕ} {cut m i : ℕ} (hcut : cut ≤ p.length)
    (hi : i < cut) :
    (p.insertIdx cut m).getD i 0 = p.getD i 0 := by
  have h := getD_insert_shift (m := m) hcut (by omega : i < p.length)
  rwa [shift, ite_eq_left hi] at h

theorem getD_insert_after {p : List ℕ} {cut m i : ℕ} (hcut : cut ≤ p.length)
    (hci : cut ≤ i) (hi : i < p.length) :
    (p.insertIdx cut m).getD (i + 1) 0 = p.getD i 0 := by
  have h := getD_insert_shift (m := m) hcut hi
  rwa [shift, ite_eq_right (not_lt_of_ge hci)] at h

theorem avoids132_front {n : ℕ} {p : List ℕ} (hp : p ∈ Family n) (ha : Active p 0) :
    ¬ occurs [1, 3, 2] (p.insertIdx 0 (n + 1)) := by
  have hmax : ∀ a ∈ p, a < n + 1 := fun a ha =>
    Nat.lt_succ_of_le ((mem_perm_iff (family_iff.mp hp).1).mp ha).2
  exact (avoids132_insert_max ha.1 hmax).mpr
    ⟨no132_of_active_zero ha, fun _ _ hi => by omega⟩

theorem avoids132_end {n : ℕ} {p : List ℕ} (hp : p ∈ Family n)
    (ha : Active p p.length) :
    ¬ occurs [1, 3, 2] (p.insertIdx p.length (n + 1)) := by
  have hmax : ∀ a ∈ p, a < n + 1 := fun a ha =>
    Nat.lt_succ_of_le ((mem_perm_iff (family_iff.mp hp).1).mp ha).2
  exact (avoids132_insert_max ha.1 hmax).mpr
    ⟨no132_of_active_end ha, fun _ _ _ hk hc => by omega⟩

/-- An interior insertion creates a 132 with the new maximum and its successor. -/
theorem interior_creates132 {n cut : ℕ} {p : List ℕ} (hp : p ∈ Family n)
    (hpos : 0 < cut) (hcut : cut < p.length) (ha : Active p cut) :
    ∃ i < cut, (p.insertIdx cut (n + 1)).getD i 0 <
        (p.insertIdx cut (n + 1)).getD (cut + 1) 0 ∧
      (p.insertIdx cut (n + 1)).getD (cut + 1) 0 <
        (p.insertIdx cut (n + 1)).getD cut 0 := by
  have hperm := (family_iff.mp hp).1
  obtain ⟨i, hi, h1⟩ := one_in_active_prefix hp hpos ha
  have hb := getD_bounds hperm hcut
  have hne := mt ((getD_inj_perm hperm (by omega : i < p.length) hcut).mp)
    (Nat.ne_of_lt hi)
  refine ⟨i, hi, ?_⟩
  rw [getD_insert_before ha.1 hi, getD_insert_after ha.1 le_rfl hcut, getD_insert_max ha.1]
  omega

theorem occurs132_interior {n cut : ℕ} {p : List ℕ} (hp : p ∈ Family n)
    (hpos : 0 < cut) (hcut : cut < p.length) (ha : Active p cut) :
    occurs [1, 3, 2] (p.insertIdx cut (n + 1)) := by
  obtain ⟨i, hi, hval⟩ := interior_creates132 hp hpos hcut ha
  exact (occurs132_iff _).mpr ⟨i, cut, cut + 1, hi, by omega,
    by rw [length_insert_max ha.1]; omega, hval⟩

/-- The only possible cut in a child produced by an interior insertion is just
    after its maximum. That cut is active exactly when the old maximum was
    in the prefix. -/
theorem active_interior_child_iff {n cut next : ℕ} {p : List ℕ}
    (hp : p ∈ Family n) (hpos : 0 < cut) (hcut : cut < p.length) (ha : Active p cut) :
    Active (p.insertIdx cut (n + 1)) next ↔ next = cut + 1 ∧ p.idxOf n < cut := by
  let child := p.insertIdx cut (n + 1)
  have hlen : child.length = p.length + 1 := length_insert_max ha.1
  have hperm := (family_iff.mp hp).1
  have hn : 1 ≤ n := by have := length_perm hperm; omega
  obtain ⟨hidx, hval⟩ := getD_idxOf_mem ((mem_perm_iff hperm).mpr ⟨hn, le_rfl⟩)
  have htop : child.getD cut 0 = n + 1 := getD_insert_max ha.1
  have hmax : ∀ a ∈ p, a < n + 1 := fun a ha =>
    Nat.lt_succ_of_le ((mem_perm_iff hperm).mp ha).2
  obtain ⟨one, hone, hpattern⟩ := interior_creates132 hp hpos hcut ha
  have hafter : cut + 1 < child.length := by omega
  change Active child next ↔ _
  constructor
  · intro hnext
    have hnxt : next = cut + 1 := by
      have hlt : cut < next := by
        by_contra! hc
        exact hnext.2.2.1 cut (cut + 1) hc (by omega) hafter hpattern.2
      have hle : next ≤ cut + 1 := by
        by_contra! hc
        exact hnext.2.2.2 one cut (cut + 1) hone (by omega) hc hpattern
      omega
    refine ⟨hnxt, ?_⟩
    by_contra! hbefore
    have hv : child.getD (p.idxOf n + 1) 0 = n := by
      exact (getD_insert_after ha.1 hbefore hidx).trans hval
    exact hnext.2.1 cut (p.idxOf n + 1) hnxt.symm (by omega) (by omega)
      (by rw [htop, hv])
  · rintro ⟨rfl, hbefore⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro before later hbef hlate hbound hbad
      have hb : before = cut := by omega
      obtain ⟨l, hl, rfl⟩ := exists_shift (m := n + 1) ha.1 hbound (by omega : later ≠ cut)
      have hlc : cut ≤ l := (cut_lt_shift_iff cut l).mp (by omega)
      rw [hb, htop, getD_insert_shift ha.1 hl] at hbad
      have hlval : p.getD l 0 = n := by omega
      have heq := (getD_inj_perm hperm hl hidx).mp (hlval.trans hval.symm)
      omega
    · intro j k hj hjk hk hbad
      obtain ⟨a, ha', rfl⟩ := exists_shift (m := n + 1) ha.1 (by omega : j < child.length)
        (by omega : j ≠ cut)
      obtain ⟨b, hb', rfl⟩ := exists_shift (m := n + 1) ha.1 hk (by omega : k ≠ cut)
      rw [getD_insert_shift ha.1 ha', getD_insert_shift ha.1 hb'] at hbad
      exact ha.2.2.1 a b ((cut_lt_shift_iff cut a).mp (by omega))
        ((shift_mono cut).lt_iff_lt.mp hjk) hb' hbad
    · intro i j k hij hjk hk hbad
      by_cases hkc : k = cut
      · subst k
        have hj := getD_insert_le_max ha.1 hmax (by omega : j < child.length)
        rw [htop] at hbad
        exact (not_lt_of_ge hj) hbad.2
      · rw [getD_insert_before ha.1 (by omega : i < cut),
          getD_insert_before ha.1 (by omega : j < cut),
          getD_insert_before ha.1 (by omega : k < cut)] at hbad
        exact ha.2.2.2 i j k hij hjk (by omega) hbad

end EggeFishburn3211324
