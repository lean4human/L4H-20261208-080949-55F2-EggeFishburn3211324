import GeneratingTree


namespace EggeFishburn3211324

theorem getD_range_one {n i : ℕ} (hi : i < (List.range' 1 n).length) :
    (List.range' 1 n).getD i 0 = 1 + i := by
  rw [List.getD_eq_getElem _ _ hi]
  simp

def increasingCore (n : ℕ) : Core n := by
  refine ⟨⟨List.range' 1 n, family_iff.mpr ⟨List.Perm.refl _, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro i j hij hj hbad
    rw [getD_range_one (by omega : i < (List.range' 1 n).length),
      getD_range_one hj] at hbad
    omega
  · rw [occurs321_iff]
    rintro ⟨i, j, k, hij, hjk, hk, hv, _⟩
    rw [getD_range_one hk, getD_range_one (by omega : j < (List.range' 1 n).length)] at hv
    omega
  · rw [occurs1324_iff]
    rintro ⟨i, j, k, l, hij, hjk, hkl, hl, _, hv, _⟩
    rw [getD_range_one (by omega : k < (List.range' 1 n).length),
      getD_range_one (by omega : j < (List.range' 1 n).length)] at hv
    omega
  · change ¬ occurs [1, 3, 2] (List.range' 1 n)
    rw [occurs132_iff]
    rintro ⟨i, j, k, hij, hjk, hk, _, hv⟩
    rw [getD_range_one hk, getD_range_one (by omega : j < (List.range' 1 n).length)] at hv
    omega

theorem increasingCore_head {n : ℕ} (hn : 1 ≤ n) :
    (increasingCore n).val.val.getD 0 0 = 1 := by
  change (List.range' 1 n).getD 0 0 = 1
  rw [getD_range_one (by simpa using (show 0 < n by omega))]

theorem core_head_injective (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (fun p : Core n => p.val.val.getD 0 0) := by
  intro p q heq
  apply Subtype.ext
  apply Subtype.ext
  have hp := (family_iff.mp p.val.property).1
  have hq := (family_iff.mp q.val.property).1
  have hplen := length_perm hp
  have hqlen := length_perm hq
  have pTail := ascending_tail_of_avoids132 hn p.val.property p.property
  have qTail := ascending_tail_of_avoids132 hn q.val.property q.property
  change p.val.val.getD 0 0 = q.val.val.getD 0 0 at heq
  revert heq hp hq hplen hqlen pTail qTail
  generalize p.val.val = ps
  generalize q.val.val = qs
  cases ps with
  | nil => simp; omega
  | cons a ps =>
    cases qs with
    | nil => simp; omega
    | cons b qs =>
      simp only [List.getD_cons_zero, List.length_cons]
      intro hp hq hplen hqlen hps hqs hab
      subst b
      congr 1
      apply List.Perm.eq_of_pairwise (le := (· < ·)) (fun p q _ _ hpq hqp => by omega)
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have h := hps (i + 1) (j + 1) (by omega) (by omega)
          (by simpa using hj)
        simpa only [List.getD_cons_succ, List.getD_eq_getElem _ _ hi,
          List.getD_eq_getElem _ _ hj] using h
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have h := hqs (i + 1) (j + 1) (by omega) (by omega)
          (by simpa using hj)
        simpa only [List.getD_cons_succ, List.getD_eq_getElem _ _ hi,
          List.getD_eq_getElem _ _ hj] using h
      · exact (hp.trans hq.symm).cons_inv

theorem core_head_exists (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ p : Core n, p.val.val.getD 0 0 = k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨increasingCore 1, by rw [increasingCore_head (by omega)]; omega⟩
    by_cases hkn' : k ≤ n
    · obtain ⟨p, hp⟩ := ih hkn'
      have hlen := length_perm (family_iff.mp p.val.property).1
      have ha : Active p.val.val p.val.val.length :=
        (active_iff_of_avoids132 (by omega) p.val.property p.property).mpr
          ⟨le_rfl, by
            by_cases h : p.val.val.length < 2
            · left
              have := getD_bounds (family_iff.mp p.val.property).1 (by omega : 0 < p.val.val.length)
              omega
            · exact Or.inr (by omega)⟩
      let edge : Edges n := ⟨(p.val.val, p.val.val.length), p.val.property, ha⟩
      refine ⟨⟨insertEdge edge, avoids132_end p.val.property ha⟩, ?_⟩
      change (p.val.val.insertIdx p.val.val.length (n + 1)).getD 0 0 = k
      rw [getD_insert_before le_rfl (by omega : 0 < p.val.val.length), hp]
    · have heq : k = n + 1 := by omega
      subst k
      let p := increasingCore n
      have ha : Active p.val.val 0 :=
        (active_iff_of_avoids132 (by omega) p.val.property p.property).mpr
          ⟨Nat.zero_le _, Or.inl (increasingCore_head (by omega))⟩
      let e : Edges n := ⟨(p.val.val, 0), p.val.property, ha⟩
      exact ⟨⟨insertEdge e, avoids132_front p.val.property ha⟩, getD_insert_max ha.1⟩

theorem card_core (n : ℕ) (hn : 1 ≤ n) : Nat.card (Core n) = n := by
  let toFin (p : Core n) : Fin n := by
    have hperm := (family_iff.mp p.val.property).1
    have hlen := length_perm hperm
    have h := getD_bounds hperm (by omega : 0 < p.val.val.length)
    exact ⟨p.val.val.getD 0 0 - 1, by omega⟩
  have hb : Function.Bijective toFin := by
    constructor
    · intro p q hpq
      have hpp := (family_iff.mp p.val.property).1
      have hqp := (family_iff.mp q.val.property).1
      have hplen := length_perm hpp
      have hqlen := length_perm hqp
      have hp := getD_bounds hpp (by omega : 0 < p.val.val.length)
      have hq := getD_bounds hqp (by omega : 0 < q.val.val.length)
      have heq := congrArg Fin.val hpq
      change p.val.val.getD 0 0 - 1 = q.val.val.getD 0 0 - 1 at heq
      apply core_head_injective n hn
      change p.val.val.getD 0 0 = q.val.val.getD 0 0
      omega
    · intro i
      obtain ⟨p, hp⟩ := core_head_exists n (i.val + 1) (by omega) i.is_lt
      exact ⟨p, Fin.ext (by change p.val.val.getD 0 0 - 1 = i.val; omega)⟩
  simpa using Nat.card_congr (Equiv.ofBijective toFin hb)

theorem old_max_before_iff {n cut : ℕ} (hn : 1 ≤ n) (p : Core n)
    (hpos : 0 < cut) (hcut : cut < p.val.val.length) :
    p.val.val.idxOf n < cut ↔ p.val.val.getD 0 0 = n := by
  have hperm := (family_iff.mp p.val.property).1
  obtain ⟨hidx, hmax⟩ := getD_idxOf_mem ((mem_perm_iff hperm).mpr ⟨hn, le_rfl⟩)
  constructor
  · intro hbefore
    have hz : p.val.val.idxOf n = 0 := by
      by_contra! hz
      have hj := getD_bounds hperm hcut
      have := ascending_tail_of_avoids132 hn p.val.property p.property
        (p.val.val.idxOf n) cut (by omega) hbefore hcut
      omega
    exact hz ▸ hmax
  · intro h0
    have heq := (getD_inj_perm hperm hidx (by omega)).mp (hmax.trans h0.symm)
    omega

end EggeFishburn3211324
