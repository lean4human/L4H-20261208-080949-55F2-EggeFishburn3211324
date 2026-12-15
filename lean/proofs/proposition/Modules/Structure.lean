import Maximum


namespace EggeFishburn3211324

abbrev Family (n : ℕ) : Set (List ℕ) := avoiders n [[3, 2, 1], [1, 3, 2, 4]]

theorem family_iff {n : ℕ} {p : List ℕ} :
    p ∈ Family n ↔ p.Perm (List.range' 1 n) ∧ isFishburn p ∧
      ¬ occurs [3, 2, 1] p ∧ ¬ occurs [1, 3, 2, 4] p := by
  change (_ ∧ _ ∧ ∀ pattern ∈ [[3, 2, 1], [1, 3, 2, 4]], _) ↔ _
  simp

theorem length_perm {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) :
    p.length = n := by
  simpa using hp.length_eq

theorem mem_perm_iff {n a : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) :
    a ∈ p ↔ 1 ≤ a ∧ a ≤ n := by
  rw [hp.mem_iff, List.mem_range'_1]
  omega

theorem nodup_perm {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) : p.Nodup :=
  hp.nodup_iff.mpr (List.nodup_range' 1)

theorem getD_bounds {n i : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n))
    (hi : i < p.length) : 1 ≤ p.getD i 0 ∧ p.getD i 0 ≤ n := by
  rw [List.getD_eq_getElem _ _ hi]
  exact (mem_perm_iff hp).mp (List.getElem_mem hi)

theorem getD_inj_perm {n i j : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n))
    (hi : i < p.length) (hj : j < p.length) :
    p.getD i 0 = p.getD j 0 ↔ i = j :=
  (nodup_perm hp).getD_inj hi hj

theorem exists_getD_of_mem {p : List ℕ} {a : ℕ} (ha : a ∈ p) :
    ∃ i < p.length, p.getD i 0 = a := by
  obtain ⟨i, hi, hv⟩ := List.mem_iff_getElem.mp ha
  exact ⟨i, hi, List.getD_eq_getElem p 0 hi |>.trans hv⟩

theorem getD_idxOf_mem {p : List ℕ} {a : ℕ} (ha : a ∈ p) :
    p.idxOf a < p.length ∧ p.getD (p.idxOf a) 0 = a := by
  have hi := List.idxOf_lt_length_iff.mpr ha
  exact ⟨hi, List.getD_eq_getElem p 0 hi |>.trans (List.getElem_idxOf hi)⟩

/-- In a Fishburn permutation avoiding 321, 1 lies at one of the first two positions.
    This is Du–Zhang, Lemma 1.1 (arXiv:2302.13767v3). -/
theorem one_at_start {n : ℕ} {p : List ℕ} (hn : 1 ≤ n) (hp : p ∈ Family n) :
    p.getD 0 0 = 1 ∨ p.getD 1 0 = 1 := by
  obtain ⟨hperm, hfishburn, h321, _⟩ := family_iff.mp hp
  obtain ⟨i, hi, hone⟩ := exists_getD_of_mem ((mem_perm_iff hperm).mpr ⟨by omega, hn⟩)
  by_cases hi0 : i = 0
  · exact Or.inl (hi0 ▸ hone)
  by_cases hi1 : i = 1
  · exact Or.inr (hi1 ▸ hone)
  have hzero := getD_bounds hperm (by omega : 0 < p.length)
  have hfirst := getD_bounds hperm (by omega : 1 < p.length)
  have hne0 : p.getD 0 0 ≠ 1 := by
    intro h
    exact hi0 (((getD_inj_perm hperm hi (by omega)).mp (hone.trans h.symm)))
  have hne1 : p.getD 1 0 ≠ 1 := by
    intro h
    exact hi1 (((getD_inj_perm hperm hi (by omega)).mp (hone.trans h.symm)))
  have hne01 : p.getD 0 0 ≠ p.getD 1 0 := by
    intro h
    have := (getD_inj_perm hperm (i := 0) (j := 1) (by omega) (by omega)).mp h
    omega
  exfalso
  by_cases hlt : p.getD 0 0 < p.getD 1 0
  · have hmem : p.getD 0 0 - 1 ∈ p := (mem_perm_iff hperm).mpr (by omega)
    obtain ⟨j, hj, hjval⟩ := exists_getD_of_mem hmem
    have hj0 : j ≠ 0 := by
      intro h
      subst j
      omega
    have hj1 : j ≠ 1 := by
      intro h
      subst j
      omega
    apply hfishburn 0 j (by omega) hj
    change _ ∧ _ < p.getD 1 0
    omega
  · exact h321 ((occurs321_iff p).mpr ⟨0, 1, i, by omega, by omega, hi, by omega, by omega⟩)

/-- The three conditions for inserting a new maximum into an existing avoider. -/
def Active (p : List ℕ) (cut : ℕ) : Prop :=
  cut ≤ p.length ∧
  (∀ before later, before + 1 = cut → cut ≤ later → later < p.length →
    p.getD before 0 ≠ p.getD later 0 + 1) ∧
  (∀ j k, cut ≤ j → j < k → k < p.length → ¬ p.getD k 0 < p.getD j 0) ∧
  (∀ i j k, i < j → j < k → k < cut →
    ¬ (p.getD i 0 < p.getD k 0 ∧ p.getD k 0 < p.getD j 0))

theorem perm_insert_max {n cut : ℕ} {p : List ℕ} (hcut : cut ≤ p.length) :
    (p.insertIdx cut (n + 1)).Perm (List.range' 1 (n + 1)) ↔
      p.Perm (List.range' 1 n) := by
  have h := List.perm_insertIdx (n + 1) p hcut
  have hr : (List.range' 1 (n + 1)).Perm ((n + 1) :: List.range' 1 n) := by
    rw [List.range'_concat]
    simpa only [Nat.add_comm, Nat.one_mul, List.singleton_append] using
      (List.perm_append_comm (l₁ := List.range' 1 n) (l₂ := [n + 1]))
  constructor
  · intro hf
    exact (h.symm.trans (hf.trans hr)).cons_inv
  · intro hp
    exact h.trans ((hp.cons _).trans hr.symm)

theorem insert_max_family_iff {n cut : ℕ} {p : List ℕ} (hcut : cut ≤ p.length) :
    p.insertIdx cut (n + 1) ∈ Family (n + 1) ↔ p ∈ Family n ∧ Active p cut := by
  constructor
  · intro hp
    obtain ⟨hperm, hfish, h321, h1324⟩ := family_iff.mp hp
    have hparent := (perm_insert_max hcut).mp hperm
    have hmax : ∀ a ∈ p, a < n + 1 := fun a ha => Nat.lt_succ_of_le ((mem_perm_iff hparent).mp ha).2
    obtain ⟨hfish', hf⟩ := (isFishburn_insertIdx_max_iff p (n + 1) cut hcut hmax).mp hfish
    obtain ⟨h321', hs⟩ := (avoids321_insert_max hcut hmax).mp h321
    obtain ⟨h1324', hpfx⟩ := (avoids1324_insert_max hcut hmax).mp h1324
    exact ⟨family_iff.mpr ⟨hparent, hfish', h321', h1324'⟩, hcut, hf, hs, hpfx⟩
  · rintro ⟨hp, _, hf, hs, hpfx⟩
    obtain ⟨hperm, hfish, h321, h1324⟩ := family_iff.mp hp
    have hmax : ∀ a ∈ p, a < n + 1 := fun a ha => Nat.lt_succ_of_le ((mem_perm_iff hperm).mp ha).2
    exact family_iff.mpr ⟨(perm_insert_max hcut).mpr hperm,
      (isFishburn_insertIdx_max_iff p (n + 1) cut hcut hmax).mpr ⟨hfish, hf⟩,
      (avoids321_insert_max hcut hmax).mpr ⟨h321, hs⟩,
      (avoids1324_insert_max hcut hmax).mpr ⟨h1324, hpfx⟩⟩

end EggeFishburn3211324
