import Target


namespace EggeFishburn3211324

/-- Values at a strictly increasing sequence of valid positions form a sublist. -/
theorem sublist_of_positions (word positions : List ℕ)
    (horder : positions.Pairwise (· < ·))
    (hb : ∀ index ∈ positions, index < word.length) :
    (positions.map (fun index => word.getD index 0)).Sublist word := by
  apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
  let select : Fin (positions.map (fun index => word.getD index 0)).length →
      Fin word.length := fun index =>
    ⟨positions[index.val]'(by simpa using index.is_lt),
      hb _ (List.getElem_mem (by simpa using index.is_lt))⟩
  have hmono : StrictMono select := by
    intro first second hlt
    exact List.pairwise_iff_getElem.mp horder first.val second.val
      (by simpa using first.is_lt) (by simpa using second.is_lt) hlt
  refine ⟨OrderEmbedding.ofStrictMono select hmono, ?_⟩
  intro index
  simp only [List.get_eq_getElem, List.getElem_map, OrderEmbedding.coe_ofStrictMono]
  exact List.getD_eq_getElem word 0 _

theorem sublist_three (p : List ℕ) (a b c : ℕ) :
    [a, b, c].Sublist p ↔
      ∃ i j k, i < j ∧ j < k ∧ k < p.length ∧
        p.getD i 0 = a ∧ p.getD j 0 = b ∧ p.getD k 0 = c := by
  constructor
  · intro hs
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
    let i := f ⟨0, by simp⟩
    let j := f ⟨1, by simp⟩
    let k := f ⟨2, by simp⟩
    refine ⟨i, j, k, f.strictMono (by change 0 < (1 : ℕ); omega),
      f.strictMono (by change 1 < (2 : ℕ); omega), k.is_lt, ?_, ?_, ?_⟩
    · rw [List.getD_eq_get]
      simpa [i] using (hf ⟨0, by simp⟩).symm
    · rw [List.getD_eq_get]
      simpa [j] using (hf ⟨1, by simp⟩).symm
    · rw [List.getD_eq_get]
      simpa [k] using (hf ⟨2, by simp⟩).symm
  · rintro ⟨i, j, k, hij, hjk, hk, ha, hb, hc⟩
    simpa only [List.map_cons, List.map_nil, ha, hb, hc] using sublist_of_positions p [i, j, k]
      (by simp; omega) (by simp; omega)

theorem sublist_four (p : List ℕ) (a b c d : ℕ) :
    [a, b, c, d].Sublist p ↔
      ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < p.length ∧
        p.getD i 0 = a ∧ p.getD j 0 = b ∧ p.getD k 0 = c ∧ p.getD l 0 = d := by
  constructor
  · intro hs
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
    let i := f ⟨0, by simp⟩
    let j := f ⟨1, by simp⟩
    let k := f ⟨2, by simp⟩
    let l := f ⟨3, by simp⟩
    refine ⟨i, j, k, l, f.strictMono (by change 0 < (1 : ℕ); omega),
      f.strictMono (by change 1 < (2 : ℕ); omega),
      f.strictMono (by change 2 < (3 : ℕ); omega), l.is_lt, ?_, ?_, ?_, ?_⟩
    · rw [List.getD_eq_get]
      simpa [i] using (hf ⟨0, by simp⟩).symm
    · rw [List.getD_eq_get]
      simpa [j] using (hf ⟨1, by simp⟩).symm
    · rw [List.getD_eq_get]
      simpa [k] using (hf ⟨2, by simp⟩).symm
    · rw [List.getD_eq_get]
      simpa [l] using (hf ⟨3, by simp⟩).symm
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hl, ha, hb, hc, hd⟩
    simpa only [List.map_cons, List.map_nil, ha, hb, hc, hd] using sublist_of_positions p [i, j, k, l]
      (by simp; omega) (by simp; omega)

theorem occurs321_iff (p : List ℕ) :
    occurs [3, 2, 1] p ↔
      ∃ i j k, i < j ∧ j < k ∧ k < p.length ∧
        p.getD k 0 < p.getD j 0 ∧ p.getD j 0 < p.getD i 0 := by
  unfold occurs
  change (∃ value : ℕ → ℕ, _ ∧ _ ∧ [value 3, value 2, value 1].Sublist p) ↔ _
  constructor
  · rintro ⟨value, hs, _, hsub⟩
    obtain ⟨i, j, k, hij, hjk, hk, hvali, hvalj, hvalk⟩ := (sublist_three _ _ _ _).mp hsub
    refine ⟨i, j, k, hij, hjk, hk, ?_⟩
    rw [hvali, hvalj, hvalk]
    exact ⟨hs 1 (by decide) (by decide), hs 2 (by decide) (by decide)⟩
  · rintro ⟨i, j, k, hij, hjk, hk, hstep1, hstep2⟩
    let value (r : ℕ) := if r = 1 then p.getD k 0 else
      if r = 2 then p.getD j 0 else
      p.getD i 0
    have hsub : [value 3, value 2, value 1].Sublist p := by
      apply (sublist_three _ _ _ _).mpr
      exact ⟨i, j, k, hij, hjk, hk, by simp [value], by simp [value], by simp [value]⟩
    refine ⟨value, ?_, ?_, hsub⟩
    · intro r hr hs
      change r < 3 at hs
      interval_cases r
      · exact hstep1
      · exact hstep2
    · intro r hr hs
      change r ≤ 3 at hs
      apply hsub.subset
      interval_cases r <;> simp

theorem occurs132_iff (p : List ℕ) :
    occurs [1, 3, 2] p ↔
      ∃ i j k, i < j ∧ j < k ∧ k < p.length ∧
        p.getD i 0 < p.getD k 0 ∧ p.getD k 0 < p.getD j 0 := by
  unfold occurs
  change (∃ value : ℕ → ℕ, _ ∧ _ ∧ [value 1, value 3, value 2].Sublist p) ↔ _
  constructor
  · rintro ⟨value, hs, _, hsub⟩
    obtain ⟨i, j, k, hij, hjk, hk, hvali, hvalj, hvalk⟩ := (sublist_three _ _ _ _).mp hsub
    refine ⟨i, j, k, hij, hjk, hk, ?_⟩
    rw [hvali, hvalj, hvalk]
    exact ⟨hs 1 (by decide) (by decide), hs 2 (by decide) (by decide)⟩
  · rintro ⟨i, j, k, hij, hjk, hk, hstep1, hstep2⟩
    let value (r : ℕ) := if r = 1 then p.getD i 0 else
      if r = 2 then p.getD k 0 else
      p.getD j 0
    have hsub : [value 1, value 3, value 2].Sublist p := by
      apply (sublist_three _ _ _ _).mpr
      exact ⟨i, j, k, hij, hjk, hk, by simp [value], by simp [value], by simp [value]⟩
    refine ⟨value, ?_, ?_, hsub⟩
    · intro r hr hs
      change r < 3 at hs
      interval_cases r
      · exact hstep1
      · exact hstep2
    · intro r hr hs
      change r ≤ 3 at hs
      apply hsub.subset
      interval_cases r <;> simp

theorem occurs1324_iff (p : List ℕ) :
    occurs [1, 3, 2, 4] p ↔
      ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ l < p.length ∧
        p.getD i 0 < p.getD k 0 ∧ p.getD k 0 < p.getD j 0 ∧ p.getD j 0 < p.getD l 0 := by
  unfold occurs
  change (∃ value : ℕ → ℕ, _ ∧ _ ∧ [value 1, value 3, value 2, value 4].Sublist p) ↔ _
  constructor
  · rintro ⟨value, hs, _, hsub⟩
    obtain ⟨i, j, k, l, hij, hjk, hkl, hl, hvali, hvalj, hvalk, hvall⟩ := (sublist_four _ _ _ _ _).mp hsub
    refine ⟨i, j, k, l, hij, hjk, hkl, hl, ?_⟩
    rw [hvali, hvalj, hvalk, hvall]
    exact ⟨hs 1 (by decide) (by decide), hs 2 (by decide) (by decide), hs 3 (by decide) (by decide)⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hl, hstep1, hstep2, hstep3⟩
    let value (r : ℕ) := if r = 1 then p.getD i 0 else
      if r = 2 then p.getD k 0 else
      if r = 3 then p.getD j 0 else
      p.getD l 0
    have hsub : [value 1, value 3, value 2, value 4].Sublist p := by
      apply (sublist_four _ _ _ _ _).mpr
      exact ⟨i, j, k, l, hij, hjk, hkl, hl, by simp [value], by simp [value], by simp [value], by simp [value]⟩
    refine ⟨value, ?_, ?_, hsub⟩
    · intro r hr hs
      change r < 4 at hs
      interval_cases r
      · exact hstep1
      · exact hstep2
      · exact hstep3
    · intro r hr hs
      change r ≤ 4 at hs
      apply hsub.subset
      interval_cases r <;> simp

end EggeFishburn3211324
