import Proofs.PolynomialRings.AllDegreesFormPolynomialRingsLePart2
import Proofs.MatrixLinear.AllDegreesFormMatrixLinearMvpoly

namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial PlacedTensorLiouville Arithmetic2.D WittSubspaceNs70

private theorem polynomial_rings_le_lem_316 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) : logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := by
  unfold logHeightFinrankDef_2
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · show house ((x : F) * (y : F)) ≤ _
    exact (house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_80 {F : Type} [Field F] [NumberField F] {a N p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittSubspaceNs46 p) {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : PolynomialRingsBoxNs2 a N G) :
    PolynomialRingsNs232 a N (wittMvpolyDef_10 σ G) where
  monic := (hG.monic.map _).map _
  deg := by rw [wittMvpolyDef_10, (hG.monic.map _).natDegree_map, hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [wittMvpolyDef_10, Polynomial.coeff_map, Polynomial.coeff_map]
    exact ((hG.hom i hi).map σ).map wittPrimeDef_28

theorem polynomial_rings_eq_lem_5116 : IsPolynomialRingsEqPred826 := by
  intro ci cg hi hg a N F _ _ G α β lam Λ hD
  obtain ⟨E₁, h_step_hyp_23638, hl₁, h₁⟩ := hi a N F G α β lam Λ hD
  obtain ⟨E₂, h_step_hyp_29610, hl₂, h₂⟩ := hg a N F G α β lam Λ hD
  refine ⟨E₁ * E₂, mul_ne_zero h_step_hyp_23638 h_step_hyp_29610, ?_, fun p _ σ hu hp => ?_⟩
  · have := polynomial_rings_le_lem_316 E₁ E₂
    push_cast
    linarith [add_mul (ci a N : ℝ) (cg a N) (1 + Λ)]
  · rw [map_mul, IsUnit.mul_iff] at hu
    have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
    exact ⟨hD.data.a1, hD.data.N2, polynomial_rings_prop_of_mvpoly_poly_lem_80 σ hD.form, (hD.data.val_fld_4140.of_map hinj).map _,
      h₁ p σ hu.1 hp, h₂ p σ hu.2 hp⟩

theorem polynomial_rings_eq_lem_6522 : IsPolynomialRingsEqPred554 mvpolyPolyInjDef_10 :=
  polynomial_rings_eq_lem_5116 _ _ polynomial_rings_eq_lem_5260 matrix_linear_le_lem_1828

end Arithmetic2.AllDegreesForm
