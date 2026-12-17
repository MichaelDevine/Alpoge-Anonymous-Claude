import Proofs.General.AuxLemmas912
import Proofs.MvPolynomial.MvpolyRingHomComplexEq5
import Proofs.Derivation.DerivationMvpolyIdeal
import Proofs.MvPolynomial.MvpolyIdealRingHomEq14

noncomputable section

open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs1513

open MvpolyRingHomNs3 DerivationMvpolyNs3 AuxNs1732

theorem AuxNs1973 : AuxNs3808 := by
  intro δ Δ hδ hΔ R _ G x i I hG hx h_step_31858
  obtain ⟨a, b, hD, hb⟩ := mvpoly_finset_eq_lem_8 hδ hΔ i
  have aux_sym_5060 : map (specialize G x) (finsetSumDef_131 δ) = G := aux_eq_lem_10625 x hG
  have aux_sym_1515 : aux_sym_42 Δ G = (specialize G x) (aux_sym_42 Δ (finsetSumDef_131 δ)) := by rw [← aux_eq_lem_5541, aux_sym_5060]
  have h_step_18726 : (specialize G x) (eval (auxDef_11781 i) (finsetSumDef_131 δ)) = eval x G := by
    rw [eval_eq_lem_41 G hx, aux_sym_5060]
  have hz : ∀ j, (specialize G x) (eval (auxDef_11781 i) (pderiv j (finsetSumDef_131 δ))) = aux_sym_5438 G x j := by
    intro j
    rw [eval_eq_lem_41 G hx, ← pderiv_map, aux_sym_5060]
    simp [aux_sym_5438]
  have hh : ∀ m j, (specialize G x) (eval (auxDef_11781 i) (pderiv m (pderiv j (finsetSumDef_131 δ)))) =
      eval x (pderiv m (pderiv j G)) := by
    intro m j
    rw [eval_eq_lem_41 G hx, ← pderiv_map, ← pderiv_map, aux_sym_5060]
  have hI : eval x G ∈ I → ∀ p ∈ mvpolyIdealDef_35 i δ, (specialize G x) p ∈ I := by
    intro h0 p hp
    have hle : mvpolyIdealDef_35 i δ ≤ I.comap (specialize G x) := by
      refine Ideal.span_le.2 ?_
      rintro _ (rfl | ⟨j, rfl⟩)
      · simpa [h_step_18726] using h0
      · simpa [hz j] using h_step_31858 j
    exact hle hp
  have hsq : eval x G * (specialize G x) a ∈ I ^ 2 → aux_sym_42 Δ G ∈ I ^ 2 := by
    intro h0
    rw [aux_sym_1515, hD, map_add, map_mul, h_step_18726, map_sum]
    refine Ideal.add_mem _ h0 (Ideal.sum_mem _ fun j _ => ?_)
    rw [map_sum]
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [map_mul, map_mul, hz j, hz k, pow_two]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (h_step_31858 j) (h_step_31858 k))
  refine ⟨fun h0 => hsq (by rw [h0, zero_mul]; exact Ideal.zero_mem _), ?_⟩
  intro y k h0 hyi hyk h_step_35776
  by_cases hki : k = i
  · subst hki
    have h_step_42554 : (1 : R) = 0 := hyk.symm.trans hyi
    have aux_sym_3246 : ∀ r : R, r ∈ I ^ 2 := fun r => by
      rw [← mul_one r, h_step_42554, mul_zero]; exact Ideal.zero_mem _
    exact aux_sym_3246 _
  have h_step_19345 : k ∈ ({i}ᶜ : Finset (Fin 3)) := by simpa using hki
  set c : Fin 3 → R := fun j => (specialize G x) (b k j + b j k) with hc
  set e : Fin 3 → Fin 3 → R := fun m j => eval x (pderiv m (pderiv j G)) with he
  have hT : ∀ m ∈ ({i}ᶜ : Finset (Fin 3)),
      (if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j ∈ I := by
    intro m hm
    have h1 := hI h0 _ (hb k h_step_19345 m hm)
    rw [map_add, map_sum, apply_ite (specialize G x), map_zero] at h1
    simpa only [map_mul, hh, hc, he] using h1
  have hsum : ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), y m *
      ((if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j) ∈ I :=
    Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _ (hT m hm)
  have h_step_12352 : ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * ∑ m, e m j * y m ∈ I :=
    Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ (h_step_35776 j (by simpa using hj))
  have aux_sym_5187 : ∀ j, ∑ m, e m j * y m = ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), e m j * y m := by
    intro j
    rw [← Finset.sum_add_sum_compl {i}, Finset.sum_singleton, hyi, mul_zero, zero_add]
  have he1 : ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), y m *
      ((if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j) =
      (specialize G x) a + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * ∑ m, e m j * y m := by
    simp only [aux_sym_5187, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mul_sum]
    simp only [h_step_19345, ↓reduceIte]
    rw [hyk, one_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have ha : (specialize G x) a ∈ I := by
    have := I.sub_mem hsum h_step_12352
    rwa [he1, add_sub_cancel_right] at this
  exact hsq (by rw [pow_two]; exact Ideal.mul_mem_mul h0 ha)

end aux_sym_5167.aux_sym_7962.AuxNs1513
