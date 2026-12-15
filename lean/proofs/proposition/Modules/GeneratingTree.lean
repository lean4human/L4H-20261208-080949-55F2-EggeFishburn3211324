import Children


namespace EggeFishburn3211324

abbrev Edges (n : ℕ) := {x : List ℕ × ℕ // x.1 ∈ Family n ∧ Active x.1 x.2}

/-- Avoiders that also avoid 132. -/
abbrev Core (n : ℕ) := {p : Family n // ¬ occurs [1, 3, 2] p.val}

/-- Avoiders containing 132 that still have a valid insertion position. -/
abbrev Chain (n : ℕ) :=
  {p : Family n // occurs [1, 3, 2] p.val ∧ ∃ cut, Active p.val cut}

theorem family_finite (n : ℕ) : (Family n).Finite := by
  apply (List.range' 1 n).permutations.toFinset.finite_toSet.subset
  intro p hp
  simpa using (family_iff.mp hp).1

instance (n : ℕ) : Finite (Family n) := (family_finite n).to_subtype

def insertEdge {n : ℕ} (e : Edges n) : Family (n + 1) :=
  ⟨e.val.1.insertIdx e.val.2 (n + 1),
    (insert_max_family_iff e.property.2.1).mpr e.property⟩

theorem insertEdge_bijective (n : ℕ) : Function.Bijective (insertEdge (n := n)) := by
  constructor
  · intro a b heq
    have heq' := congrArg Subtype.val heq
    have ha := a.property.2.1
    have hb := b.property.2.1
    have hlenA := length_insert_max (m := n + 1) ha
    have hlenB := length_insert_max (m := n + 1) hb
    change a.val.1.insertIdx a.val.2 (n + 1) = b.val.1.insertIdx b.val.2 (n + 1) at heq'
    have hVa := getD_insert_max (m := n + 1) ha
    have hVb := getD_insert_max (m := n + 1) hb
    rw [← heq'] at hlenB hVb
    have hcut := (getD_inj_perm (family_iff.mp (insertEdge a).property).1
      (by change a.val.2 < (a.val.1.insertIdx a.val.2 (n + 1)).length; omega)
      (by change b.val.2 < (a.val.1.insertIdx a.val.2 (n + 1)).length; omega)).mp
      (hVa.trans hVb.symm)
    rw [hcut] at heq'
    exact Subtype.ext (Prod.ext (List.insertIdx_injective _ _ heq') hcut)
  · intro p
    have hperm := (family_iff.mp p.property).1
    have hmem : n + 1 ∈ p.val := (mem_perm_iff hperm).mpr ⟨by omega, le_rfl⟩
    obtain ⟨cut, hcut, hval⟩ := List.mem_iff_getElem.mp hmem
    let parent := p.val.eraseIdx cut
    have hinv : parent.insertIdx cut (n + 1) = p.val := by
      simpa only [parent, hval] using List.insertIdx_eraseIdx_getElem hcut
    have hc : cut ≤ parent.length := by
      rw [List.length_eraseIdx_of_lt hcut]
      omega
    have edge : parent ∈ Family n ∧ Active parent cut :=
      (insert_max_family_iff hc).mp (hinv ▸ p.property)
    exact ⟨⟨(parent, cut), edge⟩, Subtype.ext hinv⟩

noncomputable def insertionEquiv (n : ℕ) : Edges n ≃ Family (n + 1) :=
  Equiv.ofBijective insertEdge (insertEdge_bijective n)

instance (n : ℕ) : Finite (Edges n) :=
  Finite.of_injective (insertEdge (n := n)) (insertEdge_bijective n).1

theorem max_position_insertion {n cut : ℕ} {p : List ℕ} (hp : p ∈ Family n)
    (ha : Active p cut) : (p.insertIdx cut (n + 1)).idxOf (n + 1) = cut := by
  have hchild := (insert_max_family_iff ha.1).mpr ⟨hp, ha⟩
  have hpchild := (family_iff.mp hchild).1
  have hlen := length_insert_max (m := n + 1) ha.1
  obtain ⟨hi, hv⟩ := getD_idxOf_mem ((mem_perm_iff hpchild).mpr
    (show 1 ≤ n + 1 ∧ n + 1 ≤ n + 1 by omega))
  exact (getD_inj_perm hpchild hi (by have := ha.1; omega)).mp
    (hv.trans (getD_insert_max ha.1).symm)

theorem interior_of_occurs132_child {n cut : ℕ} {p : List ℕ} (hp : p ∈ Family n)
    (ha : Active p cut) (h132 : occurs [1, 3, 2] (p.insertIdx cut (n + 1))) :
    0 < cut ∧ cut < p.length := by
  have hbound := ha.1
  constructor
  · by_contra! hc
    have heq : cut = 0 := by omega
    subst cut
    exact avoids132_front hp ha h132
  · by_contra! hc
    have heq : cut = p.length := by omega
    subst cut
    exact avoids132_end hp ha h132

theorem active_of_contains132 {n : ℕ} {p : List ℕ} (hp : p ∈ Family n)
    (h132 : occurs [1, 3, 2] p) (has : ∃ cut, Active p cut) :
    ∀ cut, Active p cut ↔ cut = p.idxOf n + 1 := by
  cases n with
  | zero =>
    have := length_perm (family_iff.mp hp).1
    obtain ⟨i, j, k, _, _, _, _, _⟩ := (occurs132_iff p).mp h132
    omega
  | succ n =>
    obtain ⟨⟨⟨parent, cut⟩, hp', ha⟩, heq⟩ :=
      (insertEdge_bijective n).2 ⟨p, hp⟩
    have heq' : parent.insertIdx cut (n + 1) = p := congrArg Subtype.val heq
    subst p
    have hi := interior_of_occurs132_child hp' ha h132
    have hmax := max_position_insertion hp' ha
    obtain ⟨j, hj⟩ := has
    have hbefore := ((active_interior_child_iff hp' hi.1 hi.2 ha).mp hj).2
    intro k
    rw [hmax, active_interior_child_iff hp' hi.1 hi.2 ha, and_iff_left hbefore]

end EggeFishburn3211324
