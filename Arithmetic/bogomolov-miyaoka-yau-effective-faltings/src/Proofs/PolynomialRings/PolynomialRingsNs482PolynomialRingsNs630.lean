import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.PolynomialRings.PolynomialRingsNs1290ArtinGaloisEq
import Proofs.PolynomialRings.PolynomialRingsNs482PolynomialRingsStruct396
import Proofs.PolynomialRings.PolynomialRingsNs482SumMem1142

noncomputable section

open MvPolynomial

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482

open PolynomialRingsNs1290 PolynomialRingsNs164 PolynomialRingsNs544

theorem PolynomialRingsNs630 : PolynomialRingsNs1300 := by
  intro δ Δ hδ hΔ R _ G x i I hG hx h_log_height_hyp_54
  obtain ⟨a, b, hD, hb⟩ := deriv_sum_exists_of_mvpoly_poly_lem hδ hΔ i
  have mvpoly_poly_coeff_eq_lem_106 : map (specialize G x) (idealSumDef_2 δ) = G := polynomial_rings_eq_lem_4718 x hG
  have zmodDef_48 : value_2 Δ G = (specialize G x) (value_2 Δ (idealSumDef_2 δ)) := by rw [← artin_galois_eq_of_mvpoly_poly_lem_134, mvpoly_poly_coeff_eq_lem_106]
  have h_step_hyp_21172 : (specialize G x) (eval (wittSubspaceDef_876 i) (idealSumDef_2 δ)) = eval x G := by
    rw [polynomial_rings_eq_lem_2300 G hx, mvpoly_poly_coeff_eq_lem_106]
  have hz : ∀ j, (specialize G x) (eval (wittSubspaceDef_876 i) (pderiv j (idealSumDef_2 δ))) = deriv_sum_eq_lem_42 G x j := by
    intro j
    rw [polynomial_rings_eq_lem_2300 G hx, ← pderiv_map, mvpoly_poly_coeff_eq_lem_106]
    simp [deriv_sum_eq_lem_42]
  have hh : ∀ m j, (specialize G x) (eval (wittSubspaceDef_876 i) (pderiv m (pderiv j (idealSumDef_2 δ)))) =
      eval x (pderiv m (pderiv j G)) := by
    intro m j
    rw [polynomial_rings_eq_lem_2300 G hx, ← pderiv_map, ← pderiv_map, mvpoly_poly_coeff_eq_lem_106]
  have hI : eval x G ∈ I → ∀ p ∈ idealDerivDef i δ, (specialize G x) p ∈ I := by
    intro h0 p hp
    have hle : idealDerivDef i δ ≤ I.comap (specialize G x) := by
      refine Ideal.span_le.2 ?_
      rintro _ (rfl | ⟨j, rfl⟩)
      · simpa [h_step_hyp_21172] using h0
      · simpa [hz j] using h_log_height_hyp_54 j
    exact hle hp
  have hsq : eval x G * (specialize G x) a ∈ I ^ 2 → value_2 Δ G ∈ I ^ 2 := by
    intro h0
    rw [zmodDef_48, hD, map_add, map_mul, h_step_hyp_21172, map_sum]
    refine Ideal.add_mem _ h0 (Ideal.sum_mem _ fun j _ => ?_)
    rw [map_sum]
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [map_mul, map_mul, hz j, hz k, pow_two]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (h_log_height_hyp_54 j) (h_log_height_hyp_54 k))
  refine ⟨fun h0 => hsq (by rw [h0, zero_mul]; exact Ideal.zero_mem _), ?_⟩
  intro y k h0 hyi hyk h_step_hyp_40516
  by_cases hki : k = i
  · subst hki
    have h_step_hyp_48100 : (1 : R) = 0 := hyk.symm.trans hyi
    have core_arithmetic_eq_lem_7230 : ∀ r : R, r ∈ I ^ 2 := fun r => by
      rw [← mul_one r, h_step_hyp_48100, mul_zero]; exact Ideal.zero_mem _
    exact core_arithmetic_eq_lem_7230 _
  have h_mem_hyp_1552 : k ∈ ({i}ᶜ : Finset (Fin 3)) := by simpa using hki
  set c : Fin 3 → R := fun j => (specialize G x) (b k j + b j k) with hc
  set e : Fin 3 → Fin 3 → R := fun m j => eval x (pderiv m (pderiv j G)) with he
  have hT : ∀ m ∈ ({i}ᶜ : Finset (Fin 3)),
      (if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j ∈ I := by
    intro m hm
    have h1 := hI h0 _ (hb k h_mem_hyp_1552 m hm)
    rw [map_add, map_sum, apply_ite (specialize G x), map_zero] at h1
    simpa only [map_mul, hh, hc, he] using h1
  have hsum : ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), y m *
      ((if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j) ∈ I :=
    Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _ (hT m hm)
  have h_prod_mem_hyp_4 : ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * ∑ m, e m j * y m ∈ I :=
    Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ (h_step_hyp_40516 j (by simpa using hj))
  have matrix_linear_eq_lem_6442 : ∀ j, ∑ m, e m j * y m = ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), e m j * y m := by
    intro j
    rw [← Finset.sum_add_sum_compl {i}, Finset.sum_singleton, hyi, mul_zero, zero_add]
  have he1 : ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), y m *
      ((if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j) =
      (specialize G x) a + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * ∑ m, e m j * y m := by
    simp only [matrix_linear_eq_lem_6442, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mul_sum]
    simp only [h_mem_hyp_1552, ↓reduceIte]
    rw [hyk, one_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have ha : (specialize G x) a ∈ I := by
    have := I.sub_mem hsum h_prod_mem_hyp_4
    rwa [he1, add_sub_cancel_right] at this
  exact hsq (by rw [pow_two]; exact Ideal.mul_mem_mul h0 ha)

end Arithmetic2.MilnorWood.PolynomialRingsNs482
