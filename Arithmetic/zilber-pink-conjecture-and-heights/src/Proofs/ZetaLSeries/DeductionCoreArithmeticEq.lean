import Mathlib
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart3
import Proofs.ZetaLSeries.DeductionZetaLseriesDedekind
import Proofs.ZetaLSeries.DeductionFinPlaceAbs
import Proofs.WittSubspace.DeductionWittSubspaceEqPart12

namespace Deduction

namespace SchemeSetting

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem core_arithmetic_eq_lem_3440 (h : Statement2) : IsZetaLseriesEqZeroPred := by
  intro N _ χ s hs0 hs1 witt_subspace_eq_zero_lem_174
  let K := CyclotomicField N ℚ
  have : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {N} ℚ K
  have hN : N ≠ 0 := NeZero.ne N
  obtain ⟨Z, h_diff_on_diff_hyp_30, h_step_hyp_1654, h_step_hyp_54688⟩ := h K
  have hs : s ≠ 1 := by
    intro h1
    rw [h1] at hs1
    simp at hs1
  have hF : DifferentiableOn ℂ (fun t ↦ Z t * primeSpectrumIdealNormIdealDef_12 N K t) {(1 : ℂ)}ᶜ :=
    (h_diff_on_diff_hyp_30.mul (diff_prod_mem_lem_16 (K := K) hN)).differentiableOn
  have hG : DifferentiableOn ℂ
      (fun t ↦ (t - 1) * ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction t) {(1 : ℂ)}ᶜ := by
    intro t ht
    have ht' : t ≠ 1 := ht
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul (differentiableAt_id.sub_const 1)
    have := DifferentiableAt.fun_finsetProd (u := Finset.univ)
      (f := fun (χ' : DirichletCharacter ℂ N) t ↦ χ'.LFunction t) (x := t)
      (fun χ' _ ↦ DirichletCharacter.differentiableAt_LFunction χ' t (Or.inl ht'))
    simpa using this
  have h_zmod_eq_hyp_14 : ∀ t : ℂ, 1 < t.re →
      Z t * primeSpectrumIdealNormIdealDef_12 N K t = (t - 1) * ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction t := by
    intro t ht
    rw [h_step_hyp_1654 t ht, mul_assoc, zeta_lseries_prop_of_dedekind_zeta_prod_lem (N := N) (K := K) ht]
  have key := witt_subspace_eq_of_diff_on_diff_lem_2 hF hG h_zmod_eq_hyp_14 (s := s) hs
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction s = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ χ) witt_subspace_eq_zero_lem_174
  simp only [mvpoly_poly_tot_deg_le_lem_206, mul_zero] at key
  rcases mul_eq_zero.mp key with IsConvexMeasureExistsPred82 | hB
  · exact h_step_hyp_54688 s hs0 IsConvexMeasureExistsPred82
  · exact absurd hB (zeta_lseries_ne_zero_lem_2 (K := K) hN hs0)

end SchemeSetting

end Deduction
