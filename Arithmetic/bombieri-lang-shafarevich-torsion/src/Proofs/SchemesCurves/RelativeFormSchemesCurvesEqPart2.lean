import Proofs.AbelianHeights.RelativeFormConvexMeasureNs1172
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixIff8
import Proofs.WittSubspace.CoreArithmeticNs2522AbelianHeightsNs520
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearIffPart2

namespace CoreArithmeticNs2522.RelativeForm

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height Module PolynomialRingsNs1366 AbelianHeightsNs4 Arithmetic2.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

namespace SchemesCurvesNs766

variable {G : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem schemes_curves_eq_of_matrix_lem_34 {Ω : Matrix (Fin G) (Fin G) ℂ} (h : MatrixLinearNs1282 Ω) (a : V (Fin G)) :
    matrixDef_636 Ω a = ex ((4 : ℕ) ^ 2 * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)) • abelianHeightsDef_556 4 Ω (convex_measure_exists_lem_240 Ω a) := by
  rw [← h.complex_analytic_eq_lem_190]
  funext i
  exact witt_subspace_ne_zero_lem_248 h _ i

theorem polynomial_rings_mem_lem_206 (W : PolynomialRingsNs1366 G 1 Γ) {a a' : V (Fin G)} {κ : ℂ}
    (e : matrixDef_636 W.Ω a = κ • matrixDef_636 W.Ω a') : a - a' ∈ W.matrixMatrixDef_12 := by
  have E := core_arithmetic_eq_lem_1250 W.absDef_314 (by decide : Even 4) four_ne_zero
  rw [schemes_curves_eq_of_matrix_lem_34 W.absDef_314, schemes_curves_eq_of_matrix_lem_34 W.absDef_314, smul_smul] at e
  obtain ⟨l, hl⟩ := matrix_linear_iff_of_matrix_lem_18.1 ((E.fibre (convex_measure_exists_lem_240 W.Ω a) (convex_measure_exists_lem_240 W.Ω a')).1
    ⟨_, by rw [mul_smul, ← e, inv_smul_smul₀ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _)]⟩)
  obtain ⟨P, hP⟩ := W.absDef_314.polynomial_rings_prop_lem_1754
  rw [← hP, ← map_sub, P.injective.eq_iff] at hl
  refine PolynomialRingsNs1366.matrix_iff_lem_8.2 ⟨coreArithmeticDef_1954 l, ?_, by rw [core_arithmetic_iff_lem_200, hl]⟩
  simpa using W.exponent _ (inj_mem_lem_12 l)

end SchemesCurvesNs766

open SchemesCurvesNs766 in
theorem schemes_curves_eq_lem_510 : IsAbelianHeightsIffPred18 := by
  intro G Γ W σ b b' hk
  obtain ⟨d, -, hd⟩ := hk
  have form (i) : MatrixLinearNs1424 W.Ω W.lattice (4 ^ 2) (matrixDef_834 4 W.Ω i) :=
    CoreArithmeticNs3852.core_arithmetic_prop_lem_1830 four_ne_zero (by decide) i
  have fwd (c) (hs : W.IsArtinGaloisExistsPred326 σ b c) : Arithmetic2.AbelianHeights.RelativeForm.IsArtinGaloisExistsPred326 (matrixDef_636 W.Ω) σ.1 b c := by
    obtain ⟨κ, -, hκ⟩ := hs 4 four_ne_zero (by decide)
    refine ⟨κ * d, funext fun i => ?_⟩
    have sum_eq_lem_1672 : MatrixLinearNs1424 W.Ω W.lattice (4 ^ 2) (d • matrixDef_834 4 W.Ω i) :=
      (submoduleMatrixDef_4 W.Ω W.lattice (4 ^ 2)).smul_mem d (form i)
    have k := hκ _ _ (form i) sum_eq_lem_1672 (hd i)
    simp only [Pi.smul_apply, smul_eq_mul] at k ⊢
    rw [k]
    ring
  refine ⟨fwd b', fun ⟨inf_place_fld_8, h₀⟩ => ?_⟩
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_1464 matrix_linear_eq_lem_5830 G 1 Γ W σ b
  obtain ⟨κ₁, h₁⟩ := fwd c hc
  obtain ⟨i, hi⟩ := (artinGaloisDef_914 G 1 Γ W 4 four_ne_zero (by decide)).2.1 b
  have h_ne_zero_hyp_1242 : inf_place_fld_8 ≠ 0 := by
    rintro rfl
    have k := congrFun h₀ i
    simp only [zero_smul, Pi.zero_apply, map_eq_zero] at k
    exact hi k
  have e : matrixDef_636 W.Ω b' = (inf_place_fld_8⁻¹ * κ₁) • matrixDef_636 W.Ω c := by
    rw [mul_smul, ← h₁, h₀, inv_smul_smul₀ h_ne_zero_hyp_1242]
  refine ((matrix_linear_eq_lem_13430 matrix_linear_eq_lem_5830 G 1 Γ W σ).1 b c b b' hc (by rw [sub_self]; exact zero_mem _)).2 ?_
  exact polynomial_rings_mem_lem_206 W e

end CoreArithmeticNs2522.RelativeForm
