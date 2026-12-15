import Counts


namespace EggeFishburn3211324

abbrev LeadsToChain {n : ℕ} (e : Edges n) : Prop :=
  occurs [1, 3, 2] (insertEdge e).val ∧ ∃ cut, Active (insertEdge e).val cut

abbrev EdgesToChain (n : ℕ) := {e : Edges n // LeadsToChain e}

theorem leads_to_chain_iff {n : ℕ} (e : Edges n) :
    LeadsToChain e ↔
      0 < e.val.2 ∧ e.val.2 < e.val.1.length ∧ e.val.1.idxOf n < e.val.2 := by
  let p := e.val.1
  let cut := e.val.2
  have hp := e.property.1
  have ha := e.property.2
  change (occurs [1, 3, 2] (p.insertIdx cut (n + 1)) ∧
    ∃ next, Active (p.insertIdx cut (n + 1)) next) ↔ _
  constructor
  · rintro ⟨h132, next, hnext⟩
    obtain ⟨hpos, hcut⟩ := interior_of_occurs132_child hp ha h132
    exact ⟨hpos, hcut, ((active_interior_child_iff hp hpos hcut ha).mp hnext).2⟩
  · rintro ⟨hpos, hcut, hmax⟩
    exact ⟨occurs132_interior hp hpos hcut ha, cut + 1,
      (active_interior_child_iff hp hpos hcut ha).mpr ⟨rfl, hmax⟩⟩

theorem chain_keeps_insertion {n : ℕ} (e : Edges n) (h132 : occurs [1, 3, 2] e.val.1) :
    LeadsToChain e := by
  have ha := e.property.2
  have hc := ha.1
  have hbefore := (active_of_contains132 e.property.1 h132 ⟨e.val.2, ha⟩ e.val.2).mp ha
  have hlast : e.val.2 ≠ e.val.1.length := by
    intro heq
    exact no132_of_active_end (heq ▸ ha) h132
  exact (leads_to_chain_iff e).mpr ⟨by omega, by omega, by omega⟩

noncomputable def continuingChainEquiv (n : ℕ) :
    {e : EdgesToChain n // ¬ InCore e.val} ≃ {e : Edges n // ¬ InCore e} where
  toFun e := ⟨e.val.val, e.property⟩
  invFun e := by
    classical
    exact ⟨⟨e.val, chain_keeps_insertion e.val (not_not.mp e.property)⟩, e.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

noncomputable def newChainEquiv (n : ℕ) (hn : 2 ≤ n) :
    {e : EdgesToChain n // InCore e.val} ≃ Fin (n - 2) := by
  let p : Core n := (core_head_exists n n (by omega) le_rfl).choose
  have hhead : p.val.val.getD 0 0 = n := (core_head_exists n n (by omega) le_rfl).choose_spec
  let f (e : {e : EdgesToChain n // InCore e.val}) : Fin (n - 2) := by
    have hlen := length_perm (family_iff.mp e.val.val.property.1).1
    obtain ⟨hpos, hcut, _⟩ := (leads_to_chain_iff e.val.val).mp e.val.property
    have hactive := (active_iff_of_avoids132 (by omega) e.val.val.property.1 e.property).mp
      e.val.val.property.2
    let q : Core n := ⟨⟨e.val.val.val.1, e.val.val.property.1⟩, e.property⟩
    have hq := (old_max_before_iff (by omega) q hpos hcut).mp
      ((leads_to_chain_iff e.val.val).mp e.val.property).2.2
    change e.val.val.val.1.getD 0 0 = n at hq
    exact ⟨e.val.val.val.2 - 2, by omega⟩
  apply Equiv.ofBijective f
  constructor
  · intro e e' he
    have hi := congrArg Fin.val he
    change e.val.val.val.2 - 2 = e'.val.val.val.2 - 2 at hi
    obtain ⟨hpos, hcut, hmax⟩ := (leads_to_chain_iff e.val.val).mp e.val.property
    obtain ⟨hpos', hcut', hmax'⟩ := (leads_to_chain_iff e'.val.val).mp e'.val.property
    let q : Core n := ⟨⟨e.val.val.val.1, e.val.val.property.1⟩, e.property⟩
    let q' : Core n := ⟨⟨e'.val.val.val.1, e'.val.val.property.1⟩, e'.property⟩
    have hq := (old_max_before_iff (by omega) q hpos hcut).mp hmax
    have hq' := (old_max_before_iff (by omega) q' hpos' hcut').mp hmax'
    have hsame : q = q' := core_head_injective n (by omega) (hq.trans hq'.symm)
    have ha := (active_iff_of_avoids132 (by omega) q.val.property q.property).mp
      e.val.val.property.2
    have ha' := (active_iff_of_avoids132 (by omega) q'.val.property q'.property).mp
      e'.val.val.property.2
    change e.val.val.val.1.getD 0 0 = n at hq
    change e'.val.val.val.1.getD 0 0 = n at hq'
    change _ ∧ (e.val.val.val.1.getD 0 0 = 1 ∨ 2 ≤ e.val.val.val.2) at ha
    change _ ∧ (e'.val.val.val.1.getD 0 0 = 1 ∨ 2 ≤ e'.val.val.val.2) at ha'
    have hlarge : 2 ≤ e.val.val.val.2 := ha.2.resolve_left (by omega)
    have hlarge' : 2 ≤ e'.val.val.val.2 := ha'.2.resolve_left (by omega)
    exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext
      (congrArg (fun p : Core n => p.val.val) hsame) (by omega))))
  · intro i
    have hlen := length_perm (family_iff.mp p.val.property).1
    have hipos : 0 < i.val + 2 := by omega
    have hicut : i.val + 2 < p.val.val.length := by have := i.is_lt; omega
    have ha := (active_iff_of_avoids132 (cut := i.val + 2) (by omega) p.val.property
      p.property).mpr ⟨hicut.le, Or.inr (by omega)⟩
    let e : Edges n := ⟨(p.val.val, i.val + 2), p.val.property, ha⟩
    have hmax := (old_max_before_iff (by omega) p hipos hicut).mpr hhead
    refine ⟨⟨⟨e, (leads_to_chain_iff e).mpr ⟨hipos, hicut, hmax⟩⟩, p.property⟩, ?_⟩
    apply Fin.ext
    change i.val + 2 - 2 = i.val
    omega

theorem card_chain_succ (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Chain (n + 1)) = Nat.card (Chain n) + (n - 2) := by
  let e : EdgesToChain n ≃ Chain (n + 1) :=
    (insertionEquiv n).subtypeEquivOfSubtype
      (p := fun p : Family (n + 1) => occurs [1, 3, 2] p.val ∧ ∃ cut, Active p.val cut)
  rw [← Nat.card_congr e, card_partition (fun e : EdgesToChain n => InCore e.val),
    Nat.card_congr (newChainEquiv n hn), Nat.card_congr (continuingChainEquiv n),
    Nat.card_congr (chainEdgeEquiv n), Nat.card_fin, Nat.add_comm]

theorem card_chain_two : Nat.card (Chain 2) = 0 := by
  have : IsEmpty (Chain 2) := ⟨by
    intro p
    have hlen := length_perm (family_iff.mp p.val.property).1
    obtain ⟨i, j, k, _, _, _, _, _⟩ := (occurs132_iff p.val.val).mp p.property.1
    omega⟩
  exact Nat.card_of_isEmpty

theorem twice_card_chain (n : ℕ) (hn : 2 ≤ n) :
    (2 : ℤ) * (Nat.card (Chain n) : ℤ) = ((n : ℤ) - 2) * ((n : ℤ) - 3) := by
  induction n, hn using Nat.le_induction with
  | base => rw [card_chain_two]; norm_num
  | succ n hn ih =>
    rw [card_chain_succ n hn]
    push_cast [Nat.cast_sub hn]
    nlinarith

end EggeFishburn3211324
