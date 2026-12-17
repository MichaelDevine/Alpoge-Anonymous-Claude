import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val.ValuationNnrealNs

open scoped NNReal Classical

variable {k : Type} [Field k] (β : Valuation k ℝ≥0) {s : ℕ} (b : Fin s → k)

theorem aux_le_lem_8858 (a c e : k) : β (a - e) ≤ max (β (a - c)) (β (c - e)) := by
  have h := β.map_add (a - c) (c - e)
  rwa [sub_add_sub_cancel] at h

theorem aux_eq_lem_11622 {a c e : k} (h : β (a - c) < β (c - e)) : β (a - e) = β (c - e) := by
  have h' := β.map_add_eq_of_lt_right h
  rwa [sub_add_sub_cancel] at h'

theorem aux_eq_lem_2626 {a c e : k} (h : β (c - e) < β (a - c)) : β (a - e) = β (a - c) := by
  have h' := β.map_add_eq_of_lt_left h
  rwa [sub_add_sub_cancel] at h'

theorem aux_lt_lem_730 (hb : Function.Injective b) {i j : Fin s} (h : j ≠ i) : 0 < β (b i - b j) := by
  rw [pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
  exact fun e => h (hb e).symm

theorem aux_le_lem_7062 (i : Fin s) : ∃ q : Fin s, (q < i ∨ (q = i ∧ ∀ j, ¬ j < i)) ∧
    (∀ j < i, β (b i - b q) ≤ β (b i - b j)) ∧
    (∀ j < i, β (b i - b j) = β (b i - b q) → q ≤ j) := by
  classical
  by_cases h : ∃ j, j < i
  · set S := Finset.univ.filter (· < i) with hS
    have aux_sym_8036 : S.Nonempty := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by simp [hS, hj]⟩
    obtain ⟨aux_sym_3336, h_step_45700, hj0⟩ := S.exists_min_image (fun j => β (b i - b j)) aux_sym_8036
    set T := S.filter (fun j => ∀ j' ∈ S, β (b i - b j) ≤ β (b i - b j')) with hT
    have h_step_9666 : T.Nonempty := ⟨aux_sym_3336, Finset.mem_filter.2 ⟨h_step_45700, hj0⟩⟩
    have hmem := Finset.mem_filter.1 (T.min'_mem h_step_9666)
    refine ⟨T.min' h_step_9666, ?_, ?_, ?_⟩
    · left
      simpa [hS] using hmem.1
    · intro j hj
      exact hmem.2 j (by simp [hS, hj])
    · intro j hj heq
      apply T.min'_le
      refine Finset.mem_filter.2 ⟨by simp [hS, hj], fun j' hj' => ?_⟩
      rw [heq]
      exact hmem.2 j' hj'
  · exact ⟨i, Or.inr ⟨rfl, fun j hj => h ⟨j, hj⟩⟩, fun j hj => (h ⟨j, hj⟩).elim,
      fun j hj _ => (h ⟨j, hj⟩).elim⟩

structure AuxNs2260 (p : Fin s → Fin s) : Prop where
  aux_sym_8332 : ∀ i, p i < i ∨ (p i = i ∧ ∀ j, ¬ j < i)
  aux_sym_3679 : ∀ i, ∀ j < i, β (b i - b (p i)) ≤ β (b i - b j)
  aux_sym_6453 : ∀ i, ∀ j < i, β (b i - b j) = β (b i - b (p i)) → p i ≤ j

variable {β b} {p : Fin s → Fin s}

theorem AuxNs2260.aux_sym_5804 (hp : AuxNs2260 β b p) (i : Fin s) : p i ≤ i := by
  rcases hp.aux_sym_8332 i with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem AuxNs2260.aux_lt_lem_135 (hp : AuxNs2260 β b p) {i : Fin s} (h : p i ≠ i) : p i < i :=
  lt_of_le_of_ne (hp.aux_sym_5804 i) h

theorem AuxNs2260.aux_sym_218 (hp : AuxNs2260 β b p) {i l : Fin s} (h : β (b l - b i) < β (b i - b (p i))) :
    i ≤ l := by
  by_contra h_step_21558
  have hli := not_le.1 h_step_21558
  have h1 := hp.aux_sym_3679 i l hli
  rw [β.map_sub_swap (b l) (b i)] at h
  exact absurd h1 (not_le.2 h)

theorem AuxNs2260.aux_le_lem_1249 (hp : AuxNs2260 β b p) {i q : Fin s}
    (h : β (b i - b q) ≤ β (b i - b (p i))) : p i ≤ q := by
  rcases lt_or_ge q i with hq | hq
  · exact hp.aux_sym_6453 i q hq (le_antisymm h (hp.aux_sym_3679 i q hq))
  · exact (hp.aux_sym_5804 i).trans hq

theorem AuxNs2260.aux_iff_lem_47 (hp : AuxNs2260 β b p) {i l : Fin s} (aux_sym_5033 : i ≠ l) (hl : p l < l) :
    β (b l - b i) < β (b i - b (p i)) ↔ β (b (p l) - b i) < β (b i - b (p i)) := by
  constructor
  · intro h
    have hi : i < l := lt_of_le_of_ne (hp.aux_sym_218 h) aux_sym_5033
    have h1 : β (b (p l) - b l) < β (b i - b (p i)) := by
      rw [β.map_sub_swap]
      exact (hp.aux_sym_3679 l i hi).trans_lt h
    exact (aux_le_lem_8858 β _ (b l) _).trans_lt (max_lt h1 h)
  · intro h
    by_contra hn'
    have hn := not_lt.1 hn'
    have hi : i < l := (hp.aux_sym_218 h).trans_lt hl
    have he : β (b l - b (p l)) = β (b l - b i) := by
      refine aux_eq_lem_2626 β ?_
      rw [β.map_sub_swap]
      exact h.trans_le hn
    have h_step_12015 : i = p l := le_antisymm (hp.aux_sym_218 h) (hp.aux_sym_6453 l i hi he.symm)
    subst h_step_12015
    have hpp : p (p l) ≠ p l := by
      intro e
      rw [e, sub_self, Valuation.map_zero] at h
      exact lt_irrefl _ h
    have hq : p (p l) < p l := hp.aux_lt_lem_135 hpp
    have h_step_18431 : p (p l) < l := hq.trans hl
    have hle : β (b l - b (p (p l))) ≤ β (b l - b (p l)) :=
      (aux_le_lem_8858 β _ (b (p l)) _).trans (max_le le_rfl hn)
    have h3 := hp.aux_sym_6453 l _ h_step_18431 (le_antisymm hle (hp.aux_sym_3679 l _ h_step_18431))
    exact absurd h3 (not_le.2 hq)

theorem AuxNs2260.sum_lt_lem_28 (hp : AuxNs2260 β b p) (hb : Function.Injective b) (u : Fin s → k)
    (z : Fin s) (hz : ∀ j, z ≤ j) (l : Fin s) :
    ∑ i with β (b l - b i) < β (b i - b (p i)), (u i - u (p i)) = u l - u z := by
  induction l using WellFoundedLT.induction with
  | _ l ih =>
  rcases hp.aux_sym_8332 l with hl | ⟨hl, aux_sym_2099⟩
  · have h_step_10179 : (Finset.univ.filter fun i => β (b l - b i) < β (b i - b (p i))) =
        insert l (Finset.univ.filter fun i => β (b (p l) - b i) < β (b i - b (p i))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases aux_sym_5033 : i = l
      · subst aux_sym_5033
        refine iff_of_true ?_ (Or.inl rfl)
        rw [sub_self, Valuation.map_zero]
        exact aux_lt_lem_730 β b hb hl.ne
      · rw [hp.aux_iff_lem_47 aux_sym_5033 hl]
        simp [aux_sym_5033]
    have hnot : l ∉ (Finset.univ.filter fun i => β (b (p l) - b i) < β (b i - b (p i))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => absurd (hp.aux_sym_218 h) (not_le.2 hl)
    rw [h_step_10179, Finset.sum_insert hnot, ih (p l) hl]
    ring
  · have hz' : z = l := le_antisymm (hz l) (not_lt.1 (aux_sym_2099 z))
    have h0 : (Finset.univ.filter fun i => β (b l - b i) < β (b i - b (p i))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ h
      rcases (hp.aux_sym_218 h).lt_or_eq with h' | h'
      · exact aux_sym_2099 i h'
      · subst h'
        rw [hl, sub_self, Valuation.map_zero] at h
        exact lt_irrefl _ h
    rw [h0, Finset.sum_empty, hz', sub_self]

theorem AuxNs2260.sum_lem_2 (hp : AuxNs2260 β b p) (hb : Function.Injective b) (u r : Fin s → k)
    (hr : ∑ i, r i = 0) :
    ∑ i, u i * r i = ∑ i, (u i - u (p i)) * ∑ l with β (b l - b i) < β (b i - b (p i)), r l := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    simp
  have hz : ∀ j : Fin s, (⟨0, hs⟩ : Fin s) ≤ j := fun j => Fin.mk_le_of_le_val (Nat.zero_le _)
  calc ∑ i, u i * r i = ∑ l, r l * (u l - u ⟨0, hs⟩) := by
        have h1 : (∑ l, r l * (u l - u ⟨0, hs⟩)) = ∑ l, u l * r l - u ⟨0, hs⟩ * ∑ l, r l := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [h1, hr, mul_zero, sub_zero]
    _ = ∑ l, r l * ∑ i with β (b l - b i) < β (b i - b (p i)), (u i - u (p i)) := by
        exact Finset.sum_congr rfl fun l _ => by rw [hp.sum_lt_lem_28 hb u _ hz l]
    _ = _ := by
        simp only [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> ring

theorem AuxNs2260.aux_lt_lem_27 (hp : AuxNs2260 β b p) (hb : Function.Injective b) {i l : Fin s} (hi : p i ≠ i)
    (hl : β (b l - b (p i)) = β (b i - b (p i))) :
    ∃ j, p j = p i ∧ β (b j - b (p i)) = β (b i - b (p i)) ∧ β (b l - b j) < β (b i - b (p i)) ∧
      ∀ j', p j' = p i → β (b l - b j') < β (b i - b (p i)) → j' = j := by
  have aux_sym_6653 : 0 < β (b i - b (p i)) := aux_lt_lem_730 β b hb hi
  have h_step_34078 : l ∈ Finset.univ.filter fun j => β (b l - b j) < β (b i - b (p i)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_self, Valuation.map_zero]
    exact aux_sym_6653
  obtain ⟨j, h_step_39584, h_step_11753⟩ : ∃ j ∈ Finset.univ.filter (fun j => β (b l - b j) < β (b i - b (p i))),
      ∀ j' ∈ Finset.univ.filter (fun j => β (b l - b j) < β (b i - b (p i))), j ≤ j' :=
    ⟨_, Finset.min'_mem _ ⟨l, h_step_34078⟩, fun j' h => Finset.min'_le _ j' h⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h_step_39584 h_step_11753
  have hjl : β (b j - b l) < β (b i - b (p i)) := by rwa [β.map_sub_swap]
  have hjm : β (b j - b (p i)) = β (b i - b (p i)) :=
    (aux_eq_lem_11622 β (hjl.trans_eq hl.symm)).trans hl
  have aux_sym_8526 : β (b i - b j) ≤ β (b i - b (p i)) :=
    (aux_le_lem_8858 β _ (b (p i)) _).trans (max_le le_rfl (by rw [β.map_sub_swap, hjm]))
  have h_step_40439 : j ≠ p i := by
    intro e
    rw [e, hl] at h_step_39584
    exact lt_irrefl _ h_step_39584
  have h_step_13601 : p i < j := lt_of_le_of_ne (hp.aux_le_lem_1249 aux_sym_8526) (Ne.symm h_step_40439)
  have h_step_54295 : ∀ j' < j, β (b i - b (p i)) ≤ β (b j - b j') := by
    intro j' hj'
    have h1 : β (b i - b (p i)) ≤ β (b l - b j') :=
      not_lt.1 fun h => absurd (h_step_11753 j' h) (not_le.2 hj')
    rw [aux_eq_lem_11622 β (hjl.trans_le h1)]
    exact h1
  have hpj : p j < j := by
    rcases hp.aux_sym_8332 j with h | ⟨_, h⟩
    · exact h
    · exact absurd h_step_13601 (h _)
  have hdj : β (b j - b (p j)) = β (b i - b (p i)) :=
    le_antisymm (hjm ▸ hp.aux_sym_3679 j _ h_step_13601) (h_step_54295 _ hpj)
  have h_step_25266 : p j = p i := by
    refine le_antisymm (hp.aux_sym_6453 j _ h_step_13601 (hjm.trans hdj.symm)) (hp.aux_le_lem_1249 ?_)
    exact (aux_le_lem_8858 β _ (b j) _).trans (max_le aux_sym_8526 hdj.le)
  refine ⟨j, h_step_25266, hjm, h_step_39584, fun j' h_step_39117 hj' => ?_⟩
  have h_step_30110 : β (b j' - b l) < β (b i - b (p i)) := by rwa [β.map_sub_swap]
  have h_step_39201 : β (b j' - b (p i)) = β (b i - b (p i)) :=
    (aux_eq_lem_11622 β (h_step_30110.trans_eq hl.symm)).trans hl
  rcases lt_trichotomy j j' with h | h | h
  · exfalso
    have h1 := hp.aux_sym_3679 j' j h
    rw [h_step_39117, h_step_39201] at h1
    have h2 : β (b j' - b j) < β (b i - b (p i)) :=
      (aux_le_lem_8858 β _ (b l) _).trans_lt (max_lt h_step_30110 h_step_39584)
    exact absurd h1 (not_le.2 h2)
  · exact h.symm
  · exact absurd (h_step_11753 j' hj') (not_le.2 h)

end aux_sym_5167.AuxNs6225.Val.ValuationNnrealNs

namespace aux_sym_5167.AuxNs6225.Val

theorem aux_lem_2869 : auxDef_6858 := by
  unfold auxDef_6858 valuationNnrealSumDef_4
  intro k _ β s b hb
  choose p hA hB hC using ValuationNnrealNs.aux_le_lem_7062 β b
  have hp : ValuationNnrealNs.AuxNs2260 β b p := ⟨hA, hB, hC⟩
  exact ⟨p, fun u r hr => hp.sum_lem_2 hb u r hr, fun i hi l hl => hp.aux_lt_lem_27 hb hi hl⟩

end aux_sym_5167.AuxNs6225.Val
