import Proofs.WittSubspace.WittSubspaceNs82MvpolyPolyFinrank

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField Arithmetic2.WittSubspaceNs70 Arithmetic2.F

namespace PolynomialRingsNs418

theorem polynomial_rings_eq_of_mvpoly_poly_lem_840 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : coeffSumDef_4 (map f G) 0 1 = f (coeffSumDef_4 G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [coeffSumDef_4, coeffSumDef_4, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]

theorem inj_coeff_sum_eq_zero_lem {F : Type} [Field F] [NumberField F] : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  simp [logHeightFinrankDef_2, house]

end PolynomialRingsNs418

open PolynomialRingsNs418 in
theorem polynomial_rings_eq_lem_2824 : PolynomialRingsNs418 := by
  intro hAC h_step_hyp_146 h_step_hyp_34740 F _ _ q G B' hq hG hsq matrix_linear_le_lem_662 hB' h_step_hyp_40776
  obtain ⟨h_step_hyp_15770, h_step_hyp_40124⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have h_step_hyp_50438 : coeffSumDef_4 (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_840]
    exact fun h => matrix_linear_le_lem_662 (hinj (h.trans (map_zero _).symm))
  obtain ⟨IsPolyCoeffNatDegLePred6, hsep⟩ := h_step_hyp_146 F q _ (hG.map _) hsq h_step_hyp_50438
  rw [h_step_hyp_40124] at IsPolyCoeffNatDegLePred6 hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at IsPolyCoeffNatDegLePred6
  refine h_step_hyp_34740 F q (polyMvpolyPolyDef_2 G) B' hq IsPolyCoeffNatDegLePred6 hsep hB' fun i => ?_
  rw [h_step_hyp_15770 i]
  split_ifs
  · exact h_step_hyp_40776 _
  · rw [inj_coeff_sum_eq_zero_lem]; exact hB'

end Arithmetic2.WittSubspaceNs82
