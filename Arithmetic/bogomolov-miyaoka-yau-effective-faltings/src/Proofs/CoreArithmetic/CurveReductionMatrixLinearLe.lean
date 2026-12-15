module
public import Proofs.CombinatoricsGraph.CurveReductionCombinatoricsGraph794

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField Polynomial ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace SchemesCurvesNs262

variable {g d c : ℕ} {X : SchemesCurvesNs262 g d} {J : ℝ} {e : Fin (abelianHeightsDef_646 g d) → X.K}
  {la : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}
variable (hG : CoreArithmeticNs3170 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.CoreArithmeticNs10 J e)
  (hE : X.PolynomialRingsNs2092 e la E)
include hG hg hgb hd hc he hE

theorem PolynomialRingsNs2092.matrix_linear_le_lem_862 : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size E ≤ G^[i + 30] b := by
  have hP := hE.artin_galois_eq_lem_3658
  have hs0 : artinGaloisDef_1340 e la 0 ≠ 0 := hE.matrix_linear_ne_zero_lem_18.1
  have log_height_abs_le_lem : E.natDegree = 8 * g - 8 := hE.coeff_nat_deg_eq_lem hg
  have h_le_hyp_7034 : ArtinGaloisNs2758 (8 * g - 8) E := hE.coeff_nat_deg_le_lem_88 hg
  have h_dvd_hyp_98 : 8 * g ≤ G^[i + 3] b := hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (by norm_num)) (hG.up hgb (by omega))
  have hn : 8 * g - 8 ≤ G^[i + 3] b := hG.up ((Nat.sub_le _ _).trans h_dvd_hyp_98) le_rfl
  have h_step_hyp_9328 : (E - Y ^ (8 * g - 8)).degree < ((8 * g - 8 : ℕ) : WithBot ℕ) := by
    have IsPolyCoeffNatDegLePred6 : E.degree = ((8 * g - 8 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hP.monic.ne_zero, log_height_abs_le_lem]
    rw [← IsPolyCoeffNatDegLePred6]
    refine degree_sub_lt_left (by rw [IsPolyCoeffNatDegLePred6, degree_X_pow]) hP.monic.ne_zero ?_
    rw [hP.monic.leadingCoeff, leadingCoeff_X_pow]
  have h_le_hyp_12776 : ArtinGaloisNs2758 (8 * g - 8) (E - Y ^ (8 * g - 8)) := h_le_hyp_7034.core_arithmetic_prop_lem_12 (((deriv_coeff_eq_lem_78 (R := X.F)).pow _).mono (by simp))
  have heq : coeffNatDegSumDef_20 (8 * g - 8) (E - Y ^ (8 * g - 8)) (artinGaloisDef_1340 e la 0) (artinGaloisDef_1340 e la 1) (artinGaloisDef_1340 e la 2) =
      (-1 : X.F) • artinGaloisDef_1340 e la 2 ^ (8 * g - 8) := by
    have h0 := hP.aeval_eq_zero
    simp only [artinGaloisDef_278, artinGaloisDef_1564] at h0
    rw [h_le_hyp_12776.coeff_nat_deg_mem_of_poly_lem_4 hs0, map_sub, h0, map_pow, aevalAeval_Y, div_pow, zero_sub, mul_neg,
      mul_div_cancel₀ _ (pow_ne_zero _ hs0), neg_one_smul]
  have matrixLinearDef_1242 : CoreArithmeticNs2940 X.F J e 1 (G^[i] b) (artinGaloisDef_1340 e la 2) := by
    have := CoreArithmeticNs2940.polynomialRingsDef_18 (F := X.F) (J := J) (e := e) (l := fun a => (la 2 a : ℕ))
      (n := G^[i] b) fun a => (Nat.lt_succ_iff.mp (la 2 a).isLt).trans hc
    simpa only [artinGaloisDef_1340, submoduleSumDef] using this
  have deriv_coeff_nat_deg_le_lem_6 : (8 * g - 8) * G^[i] b ≤ G^[i + 4] b := hG.tensor_liouville_le_lem_8 hn (hG.up le_rfl (by omega))
  have matrix_linear_le_lem_796 : (coreArithmeticDef_1356 X.F J).size (-1 : X.F) ≤ G^[i + 4] b :=
    (coreArithmeticDef_1356 X.F J).combinatorics_graph_le_lem_14 hG ((coreArithmeticDef_1356 X.F J).matrix_linear_le_lem_14 hG)
  have sumDef_264 : CoreArithmeticNs2940 X.F J e (8 * g - 8) (G^[i + 5] b)
      (coeffNatDegSumDef_20 (8 * g - 8) (E - Y ^ (8 * g - 8)) (artinGaloisDef_1340 e la 0) (artinGaloisDef_1340 e la 1) (artinGaloisDef_1340 e la 2)) := by
    rw [heq]
    exact ((matrixLinearDef_1242.pow _).smul matrix_linear_le_lem_796).mono (hG.log_le_lem_14 le_rfl deriv_coeff_nat_deg_le_lem_6)
  have hq : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size (E - Y ^ (8 * g - 8)) ≤ G^[i + 5 + 20] b :=
    PolynomialRingsNs2092.combinatorics_graph_le_of_deg_lem (i := i + 5) hG hg (hG.up hgb (by omega)) (hG.up hd (by omega))
      (hG.up hc (by omega)) he hE h_step_hyp_9328 h_le_hyp_12776 sumDef_264
  have hY : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size ((Y : X.F[X][Y]) ^ (8 * g - 8)) ≤ G^[i + 5] b :=
    (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG ((coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4300 hG (i := i + 3) (b := b))
      (hG.up hn (by omega))
  have hsum := (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.log_le_lem_14 hG hq (hG.up hY (show i + 5 ≤ i + 5 + 20 by omega))
  rw [sub_add_cancel] at hsum
  exact hG.up hsum (by omega)

end SchemesCurvesNs262

end Arithmetic2.CurveReduction
