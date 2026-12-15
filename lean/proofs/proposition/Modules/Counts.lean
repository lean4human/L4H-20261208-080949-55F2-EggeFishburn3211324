import Core


namespace EggeFishburn3211324

theorem card_partition {α : Type*} [Finite α] (predicate : α → Prop) :
    Nat.card α = Nat.card {x // predicate x} + Nat.card {x // ¬ predicate x} := by
  classical
  rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl predicate)]

abbrev InCore {n : ℕ} (e : Edges n) : Prop := ¬ occurs [1, 3, 2] e.val.1
abbrev CoreEdges (n : ℕ) := {e : Edges n // InCore e}

def parentCore {n : ℕ} (e : CoreEdges n) : Core n :=
  ⟨⟨e.val.val.1, e.val.property.1⟩, e.property⟩

def coreEdge {n cut : ℕ} (p : Core n) (ha : Active p.val.val cut) : CoreEdges n :=
  ⟨⟨(p.val.val, cut), p.val.property, ha⟩, p.property⟩

theorem coreEdges_ext {n : ℕ} {e f : CoreEdges n}
    (hp : parentCore e = parentCore f) (hc : e.val.val.2 = f.val.val.2) : e = f :=
  Subtype.ext (Subtype.ext (Prod.ext (congrArg (fun p : Core n => p.val.val) hp) hc))

def shortCoreEdgeEquiv (n : ℕ) (hn : 1 ≤ n) :
    {e : CoreEdges n // e.val.val.2 < 2} ≃ Fin 2 where
  toFun e := ⟨e.val.val.val.2, e.property⟩
  invFun i := by
    let p := increasingCore n
    have hlen := length_perm (family_iff.mp p.val.property).1
    have hi := i.is_lt
    have ha := (active_iff_of_avoids132 (cut := i.val) hn p.val.property p.property).mpr
      ⟨by omega, Or.inl (increasingCore_head hn)⟩
    exact ⟨coreEdge p ha, i.is_lt⟩
  left_inv := by
    intro e
    apply Subtype.ext
    apply coreEdges_ext
    · apply core_head_injective n hn
      change (increasingCore n).val.val.getD 0 0 = e.val.val.val.1.getD 0 0
      rw [increasingCore_head hn]
      exact (head_one_of_active_small hn e.val.val.property.1 e.property e.val.val.property.2).symm
    · rfl
  right_inv := fun _ => rfl

def longCoreEdgeEquiv (n : ℕ) (hn : 1 ≤ n) :
    {e : CoreEdges n // ¬ e.val.val.2 < 2} ≃ Core n × Fin (n - 1) where
  toFun e := by
    have hl := length_perm (family_iff.mp e.val.val.property.1).1
    have hc := e.val.val.property.2.1
    have he := e.property
    exact (parentCore e.val, ⟨e.val.val.val.2 - 2, by omega⟩)
  invFun pair := by
    let p := pair.1
    let i := pair.2
    have hlen := length_perm (family_iff.mp p.val.property).1
    have hi := i.is_lt
    have ha := (active_iff_of_avoids132 (cut := i.val + 2) hn p.val.property p.property).mpr
      ⟨by omega, Or.inr (by omega)⟩
    exact ⟨coreEdge p ha, by change ¬ i.val + 2 < 2; omega⟩
  left_inv := by
    intro e
    apply Subtype.ext
    refine coreEdges_ext ?_ ?_
    · rfl
    · have he := e.property
      change e.val.val.val.2 - 2 + 2 = e.val.val.val.2
      omega
  right_inv := by
    rintro ⟨p, i⟩
    apply Prod.ext rfl
    apply Fin.ext
    change i.val + 2 - 2 = i.val
    omega

theorem card_coreEdges (n : ℕ) (hn : 1 ≤ n) : Nat.card (CoreEdges n) = n * (n - 1) + 2 := by
  rw [card_partition (fun e : CoreEdges n => e.val.val.2 < 2),
    Nat.card_congr (shortCoreEdgeEquiv n hn), Nat.card_congr (longCoreEdgeEquiv n hn)]
  simp [card_core n hn, Nat.add_comm]

def chainOfEdge {n : ℕ} (e : Edges n) (h132 : occurs [1, 3, 2] e.val.1) : Chain n :=
  ⟨⟨e.val.1, e.property.1⟩, h132, ⟨e.val.2, e.property.2⟩⟩

noncomputable def chainEdgeEquiv (n : ℕ) :
    {e : Edges n // ¬ InCore e} ≃ Chain n := by
  classical
  let f (e : {e : Edges n // ¬ InCore e}) := chainOfEdge e.val (not_not.mp e.property)
  apply Equiv.ofBijective f
  constructor
  · intro e e' heq
    have hp : e.val.val.1 = e'.val.val.1 := congrArg (fun p : Chain n => p.val.val) heq
    have hactive := active_of_contains132 e.val.property.1 (not_not.mp e.property)
      ⟨e.val.val.2, e.val.property.2⟩
    have hc := (hactive e.val.val.2).mp e.val.property.2
    have hc' := (hactive e'.val.val.2).mp (hp.symm ▸ e'.val.property.2)
    exact Subtype.ext (Subtype.ext (Prod.ext hp (hc.trans hc'.symm)))
  · intro p
    obtain ⟨cut, hcut⟩ := p.property.2
    exact ⟨⟨⟨(p.val.val, cut), p.val.property, hcut⟩, not_not.mpr p.property.1⟩, rfl⟩

theorem card_family_succ (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Family (n + 1)) = n * (n - 1) + 2 + Nat.card (Chain n) := by
  rw [← Nat.card_congr (insertionEquiv n), card_partition (@InCore n),
    card_coreEdges n hn, Nat.card_congr (chainEdgeEquiv n)]

end EggeFishburn3211324
