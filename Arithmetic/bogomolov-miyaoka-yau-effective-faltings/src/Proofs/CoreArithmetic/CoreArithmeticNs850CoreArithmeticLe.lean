import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val.CoreArithmeticNs850

open scoped NNReal Classical

variable {k : Type} [Field k] (β : Valuation k ℝ≥0) {s : ℕ} (b : Fin s → k)

theorem core_arithmetic_le_lem_5624 (a c e : k) : β (a - e) ≤ max (β (a - c)) (β (c - e)) := by
  have h := β.map_add (a - c) (c - e)
  rwa [sub_add_sub_cancel] at h

theorem core_arithmetic_eq_lem_17982 {a c e : k} (h : β (a - c) < β (c - e)) : β (a - e) = β (c - e) := by
  have h' := β.map_add_eq_of_lt_right h
  rwa [sub_add_sub_cancel] at h'

theorem core_arithmetic_eq_lem_3854 {a c e : k} (h : β (c - e) < β (a - c)) : β (a - e) = β (a - c) := by
  have h' := β.map_add_eq_of_lt_left h
  rwa [sub_add_sub_cancel] at h'

theorem core_arithmetic_exists_of_inj_lem_10 (hb : Function.Injective b) {i j : Fin s} (h : j ≠ i) : 0 < β (b i - b j) := by
  rw [pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
  exact fun e => h (hb e).symm

theorem core_arithmetic_le_lem_4554 (i : Fin s) : ∃ q : Fin s, (q < i ∨ (q = i ∧ ∀ j, ¬ j < i)) ∧
    (∀ j < i, β (b i - b q) ≤ β (b i - b j)) ∧
    (∀ j < i, β (b i - b j) = β (b i - b q) → q ≤ j) := by
  classical
  by_cases h : ∃ j, j < i
  · set S := Finset.univ.filter (· < i) with hS
    have coeff_ne_zero_of_val_lem : S.Nonempty := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by simp [hS, hj]⟩
    obtain ⟨ideal_zmod_eventually_lem, h_mem_hyp_3534, hj0⟩ := S.exists_min_image (fun j => β (b i - b j)) coeff_ne_zero_of_val_lem
    set T := S.filter (fun j => ∀ j' ∈ S, β (b i - b j) ≤ β (b i - b j')) with hT
    have h_ne_zero_hyp_318 : T.Nonempty := ⟨ideal_zmod_eventually_lem, Finset.mem_filter.2 ⟨h_mem_hyp_3534, hj0⟩⟩
    have hmem := Finset.mem_filter.1 (T.min'_mem h_ne_zero_hyp_318)
    refine ⟨T.min' h_ne_zero_hyp_318, ?_, ?_, ?_⟩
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

structure CoreArithmeticNs1278 (p : Fin s → Fin s) : Prop where
  prop_fld_1778 : ∀ i, p i < i ∨ (p i = i ∧ ∀ j, ¬ j < i)
  sum_ne_zero_of_abs_lem : ∀ i, ∀ j < i, β (b i - b (p i)) ≤ β (b i - b j)
  core_arithmetic_eq_lem_14846 : ∀ i, ∀ j < i, β (b i - b j) = β (b i - b (p i)) → p i ≤ j

variable {β b} {p : Fin s → Fin s}

theorem CoreArithmeticNs1278.tac_step_18 (hp : CoreArithmeticNs1278 β b p) (i : Fin s) : p i ≤ i := by
  rcases hp.prop_fld_1778 i with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem CoreArithmeticNs1278.core_arithmetic_le_lem_712 (hp : CoreArithmeticNs1278 β b p) {i : Fin s} (h : p i ≠ i) : p i < i :=
  lt_of_le_of_ne (hp.tac_step_18 i) h

theorem CoreArithmeticNs1278.submodule_lt_lem (hp : CoreArithmeticNs1278 β b p) {i l : Fin s} (h : β (b l - b i) < β (b i - b (p i))) :
    i ≤ l := by
  by_contra h_lin_indep_hyp_58
  have hli := not_le.1 h_lin_indep_hyp_58
  have h1 := hp.sum_ne_zero_of_abs_lem i l hli
  rw [β.map_sub_swap (b l) (b i)] at h
  exact absurd h1 (not_le.2 h)

theorem CoreArithmeticNs1278.core_arithmetic_le_lem_884 (hp : CoreArithmeticNs1278 β b p) {i q : Fin s}
    (h : β (b i - b q) ≤ β (b i - b (p i))) : p i ≤ q := by
  rcases lt_or_ge q i with hq | hq
  · exact hp.core_arithmetic_eq_lem_14846 i q hq (le_antisymm h (hp.sum_ne_zero_of_abs_lem i q hq))
  · exact (hp.tac_step_18 i).trans hq

theorem CoreArithmeticNs1278.mvpoly_poly_weighted_homog_iff_lem (hp : CoreArithmeticNs1278 β b p) {i l : Fin s} (artin_galois_eq_lem_4524 : i ≠ l) (hl : p l < l) :
    β (b l - b i) < β (b i - b (p i)) ↔ β (b (p l) - b i) < β (b i - b (p i)) := by
  constructor
  · intro h
    have hi : i < l := lt_of_le_of_ne (hp.submodule_lt_lem h) artin_galois_eq_lem_4524
    have h1 : β (b (p l) - b l) < β (b i - b (p i)) := by
      rw [β.map_sub_swap]
      exact (hp.sum_ne_zero_of_abs_lem l i hi).trans_lt h
    exact (core_arithmetic_le_lem_5624 β _ (b l) _).trans_lt (max_lt h1 h)
  · intro h
    by_contra hn'
    have hn := not_lt.1 hn'
    have hi : i < l := (hp.submodule_lt_lem h).trans_lt hl
    have he : β (b l - b (p l)) = β (b l - b i) := by
      refine core_arithmetic_eq_lem_3854 β ?_
      rw [β.map_sub_swap]
      exact h.trans_le hn
    have h_zmod_eq_hyp_14 : i = p l := le_antisymm (hp.submodule_lt_lem h) (hp.core_arithmetic_eq_lem_14846 l i hi he.symm)
    subst h_zmod_eq_hyp_14
    have hpp : p (p l) ≠ p l := by
      intro e
      rw [e, sub_self, Valuation.map_zero] at h
      exact lt_irrefl _ h
    have hq : p (p l) < p l := hp.core_arithmetic_le_lem_712 hpp
    have h_step_hyp_20832 : p (p l) < l := hq.trans hl
    have hle : β (b l - b (p (p l))) ≤ β (b l - b (p l)) :=
      (core_arithmetic_le_lem_5624 β _ (b (p l)) _).trans (max_le le_rfl hn)
    have h3 := hp.core_arithmetic_eq_lem_14846 l _ h_step_hyp_20832 (le_antisymm hle (hp.sum_ne_zero_of_abs_lem l _ h_step_hyp_20832))
    exact absurd h3 (not_le.2 hq)

theorem CoreArithmeticNs1278.sum_lt_of_inj_lem (hp : CoreArithmeticNs1278 β b p) (hb : Function.Injective b) (u : Fin s → k)
    (z : Fin s) (hz : ∀ j, z ≤ j) (l : Fin s) :
    ∑ i with β (b l - b i) < β (b i - b (p i)), (u i - u (p i)) = u l - u z := by
  induction l using WellFoundedLT.induction with
  | _ l ih =>
  rcases hp.prop_fld_1778 l with hl | ⟨hl, artin_galois_exists_of_submodule_matrix_lem⟩
  · have h_closed_hyp_32 : (Finset.univ.filter fun i => β (b l - b i) < β (b i - b (p i))) =
        insert l (Finset.univ.filter fun i => β (b (p l) - b i) < β (b i - b (p i))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases artin_galois_eq_lem_4524 : i = l
      · subst artin_galois_eq_lem_4524
        refine iff_of_true ?_ (Or.inl rfl)
        rw [sub_self, Valuation.map_zero]
        exact core_arithmetic_exists_of_inj_lem_10 β b hb hl.ne
      · rw [hp.mvpoly_poly_weighted_homog_iff_lem artin_galois_eq_lem_4524 hl]
        simp [artin_galois_eq_lem_4524]
    have hnot : l ∉ (Finset.univ.filter fun i => β (b (p l) - b i) < β (b i - b (p i))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => absurd (hp.submodule_lt_lem h) (not_le.2 hl)
    rw [h_closed_hyp_32, Finset.sum_insert hnot, ih (p l) hl]
    ring
  · have hz' : z = l := le_antisymm (hz l) (not_lt.1 (artin_galois_exists_of_submodule_matrix_lem z))
    have h0 : (Finset.univ.filter fun i => β (b l - b i) < β (b i - b (p i))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ h
      rcases (hp.submodule_lt_lem h).lt_or_eq with h' | h'
      · exact artin_galois_exists_of_submodule_matrix_lem i h'
      · subst h'
        rw [hl, sub_self, Valuation.map_zero] at h
        exact lt_irrefl _ h
    rw [h0, Finset.sum_empty, hz', sub_self]

theorem CoreArithmeticNs1278.sum_mem_lem_2 (hp : CoreArithmeticNs1278 β b p) (hb : Function.Injective b) (u r : Fin s → k)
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
        exact Finset.sum_congr rfl fun l _ => by rw [hp.sum_lt_of_inj_lem hb u _ hz l]
    _ = _ := by
        simp only [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> ring

theorem CoreArithmeticNs1278.core_arithmetic_exists_of_inj_lem (hp : CoreArithmeticNs1278 β b p) (hb : Function.Injective b) {i l : Fin s} (hi : p i ≠ i)
    (hl : β (b l - b (p i)) = β (b i - b (p i))) :
    ∃ j, p j = p i ∧ β (b j - b (p i)) = β (b i - b (p i)) ∧ β (b l - b j) < β (b i - b (p i)) ∧
      ∀ j', p j' = p i → β (b l - b j') < β (b i - b (p i)) → j' = j := by
  have core_arithmetic_exists_lem_828 : 0 < β (b i - b (p i)) := core_arithmetic_exists_of_inj_lem_10 β b hb hi
  have h_mem_hyp_2646 : l ∈ Finset.univ.filter fun j => β (b l - b j) < β (b i - b (p i)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_self, Valuation.map_zero]
    exact core_arithmetic_exists_lem_828
  obtain ⟨j, h_mem_hyp_3070, h_step_hyp_13330⟩ : ∃ j ∈ Finset.univ.filter (fun j => β (b l - b j) < β (b i - b (p i))),
      ∀ j' ∈ Finset.univ.filter (fun j => β (b l - b j) < β (b i - b (p i))), j ≤ j' :=
    ⟨_, Finset.min'_mem _ ⟨l, h_mem_hyp_2646⟩, fun j' h => Finset.min'_le _ j' h⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h_mem_hyp_3070 h_step_hyp_13330
  have hjl : β (b j - b l) < β (b i - b (p i)) := by rwa [β.map_sub_swap]
  have hjm : β (b j - b (p i)) = β (b i - b (p i)) :=
    (core_arithmetic_eq_lem_17982 β (hjl.trans_eq hl.symm)).trans hl
  have coreArithmeticDef_2274 : β (b i - b j) ≤ β (b i - b (p i)) :=
    (core_arithmetic_le_lem_5624 β _ (b (p i)) _).trans (max_le le_rfl (by rw [β.map_sub_swap, hjm]))
  have h_eq_hyp_7040 : j ≠ p i := by
    intro e
    rw [e, hl] at h_mem_hyp_3070
    exact lt_irrefl _ h_mem_hyp_3070
  have h_le_hyp_3750 : p i < j := lt_of_le_of_ne (hp.core_arithmetic_le_lem_884 coreArithmeticDef_2274) (Ne.symm h_eq_hyp_7040)
  have h_norm_le_hyp_172 : ∀ j' < j, β (b i - b (p i)) ≤ β (b j - b j') := by
    intro j' hj'
    have h1 : β (b i - b (p i)) ≤ β (b l - b j') :=
      not_lt.1 fun h => absurd (h_step_hyp_13330 j' h) (not_le.2 hj')
    rw [core_arithmetic_eq_lem_17982 β (hjl.trans_le h1)]
    exact h1
  have hpj : p j < j := by
    rcases hp.prop_fld_1778 j with h | ⟨_, h⟩
    · exact h
    · exact absurd h_le_hyp_3750 (h _)
  have hdj : β (b j - b (p j)) = β (b i - b (p i)) :=
    le_antisymm (hjm ▸ hp.sum_ne_zero_of_abs_lem j _ h_le_hyp_3750) (h_norm_le_hyp_172 _ hpj)
  have h_step_hyp_28586 : p j = p i := by
    refine le_antisymm (hp.core_arithmetic_eq_lem_14846 j _ h_le_hyp_3750 (hjm.trans hdj.symm)) (hp.core_arithmetic_le_lem_884 ?_)
    exact (core_arithmetic_le_lem_5624 β _ (b j) _).trans (max_le coreArithmeticDef_2274 hdj.le)
  refine ⟨j, h_step_hyp_28586, hjm, h_mem_hyp_3070, fun j' h_prime_le_hyp hj' => ?_⟩
  have h_step_hyp_34150 : β (b j' - b l) < β (b i - b (p i)) := by rwa [β.map_sub_swap]
  have h_step_hyp_44376 : β (b j' - b (p i)) = β (b i - b (p i)) :=
    (core_arithmetic_eq_lem_17982 β (h_step_hyp_34150.trans_eq hl.symm)).trans hl
  rcases lt_trichotomy j j' with h | h | h
  · exfalso
    have h1 := hp.sum_ne_zero_of_abs_lem j' j h
    rw [h_prime_le_hyp, h_step_hyp_44376] at h1
    have h2 : β (b j' - b j) < β (b i - b (p i)) :=
      (core_arithmetic_le_lem_5624 β _ (b l) _).trans_lt (max_lt h_step_hyp_34150 h_mem_hyp_3070)
    exact absurd h1 (not_le.2 h2)
  · exact h.symm
  · exact absurd (h_step_hyp_13330 j' hj') (not_le.2 h)

end Arithmetic2.Parshin.Val.CoreArithmeticNs850

namespace Arithmetic2.Parshin.Val

theorem core_arithmetic_eq_lem_2100 : IsArtinGaloisEqPred1074 := by
  unfold IsArtinGaloisEqPred1074 InjSumStruct2
  intro k _ β s b hb
  choose p hA hB hC using CoreArithmeticNs850.core_arithmetic_le_lem_4554 β b
  have hp : CoreArithmeticNs850.CoreArithmeticNs1278 β b p := ⟨hA, hB, hC⟩
  exact ⟨p, fun u r hr => hp.sum_mem_lem_2 hb u r hr, fun i hi l hl => hp.core_arithmetic_exists_of_inj_lem hb hi hl⟩

end Arithmetic2.Parshin.Val
