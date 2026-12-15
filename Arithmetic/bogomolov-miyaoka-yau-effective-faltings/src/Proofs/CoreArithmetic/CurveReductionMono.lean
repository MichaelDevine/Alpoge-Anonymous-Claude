module
public import Proofs.CoreArithmetic.CurveReductionMatrixLinearLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3170CoreArithmeticLe
public import Proofs.PolynomialRings.CurveReductionMvpolyPolyCoeff

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField Polynomial ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

private theorem HasPlaneModel.mono' {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : HasPlaneModel F K n B) (hB : B ≤ B') : HasPlaneModel F K n B' := by
  obtain ⟨z, P, h1, h2, h3, h4, h5⟩ := h
  exact ⟨z, P, h1, h2, h3, h4, h5.trans hB⟩

theorem SchemesCurvesNs262.CoreArithmeticNs10.core_arithmetic_prop_lem_762 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g d b : ℕ} (hg : 2 ≤ g) (hgb : g ≤ b) (hd : d ≤ b)
    {X : SchemesCurvesNs262 g d} {J : ℝ} {e : Fin (abelianHeightsDef_646 g d) → X.K} (he : X.CoreArithmeticNs10 J e) :
    HasPlaneModel X.F X.K (8 * g - 8) ((jump^[4] G b : ℕ) * max 1 J) := by
  obtain ⟨la, -, E, -, hE, -⟩ := SchemesCurvesNs262.artin_galois_exists_lem_578 (c := 8 * (8 * g - 8) ^ 4) hg le_rfl he.span_eq
  have h_dvd_hyp_98 : 8 ≤ G^[2] b := hG.combinatorics_graph_le_lem_30 (i := 0) (by norm_num)
  have h_le_hyp_4064 : 8 * g ≤ G^[3] b := hG.tensor_liouville_le_lem_8 h_dvd_hyp_98 (hG.core_arithmetic_le_lem_78 2 hgb)
  have hn : 8 * g - 8 ≤ G^[3] b := hG.combinatorics_graph_le_lem_32 h_le_hyp_4064
  have h4 : 4 ≤ G^[3] b := hG.combinatorics_graph_le_lem_30 (i := 1) (by norm_num)
  have h_le_hyp_8176 : (8 * g - 8) ^ 4 ≤ G^[4] b := hG.artin_galois_le_of_nat_deg_lem hn h4
  have hc : 8 * (8 * g - 8) ^ 4 ≤ G^[5] b := hG.tensor_liouville_le_lem_8 (hG.up h_dvd_hyp_98 (by omega)) h_le_hyp_8176
  have val_fld_2826 := SchemesCurvesNs262.PolynomialRingsNs2092.matrix_linear_le_lem_862 hG hg (hG.core_arithmetic_le_lem_78 5 hgb) (hG.core_arithmetic_le_lem_78 5 hd) hc he hE
  have matrix_linear_eq_lem_10524 : ∀ i j, AbcStatement.ht ((E.coeff j).coeff i) ≤ ((G^[37] b : ℕ) : ℝ) * max 1 J := fun i j =>
    core_arithmetic_iff_lem_228.1 ((coreArithmeticDef_1356 X.F J).coeff_abs_le_of_finrank_lem hG ((coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG val_fld_2826 j) i)
  have matrix_linear_eq_lem_7668 := polynomial_rings_prop_of_coeff_lem hE.artin_galois_eq_lem_3658 (hE.coeff_nat_deg_le_lem_88 hg) matrix_linear_eq_lem_10524
  have hs : 8 * g - 8 + 1 ≤ G^[4] b := hG.combinatorics_graph_le_lem_26 hn
  have det_eq_lem_132 : (8 * g - 8 + 1) ^ 2 ≤ G^[5] b := hG.artin_galois_le_of_nat_deg_lem hs (hG.combinatorics_graph_le_lem_30 (i := 2) (by norm_num))
  have hN : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ G^[38] b := hG.tensor_liouville_le_lem_8 (hG.up det_eq_lem_132 (by omega)) le_rfl
  have matrix_eq_zero_lem_168 : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ jump^[4] G b := by
    have h1 : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ jump^[1] G b := hG.core_arithmetic_le_lem_386 (by norm_num) hN
    exact hG.core_arithmetic_le_lem_5392 h1 (by norm_num)
  refine matrix_linear_eq_lem_7668.mono' ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (le_max_left _ _))
  exact_mod_cast matrix_eq_zero_lem_168

end Arithmetic2.CurveReduction
