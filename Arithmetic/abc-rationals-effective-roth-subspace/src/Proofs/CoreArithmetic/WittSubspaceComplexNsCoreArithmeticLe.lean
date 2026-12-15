import Proofs.PolynomialRings.WittSubspaceComplexNsPolynomialRingsNs1704
import Proofs.WittSubspace.WittSubspaceComplexNsPolynomialRingsLe
import Proofs.CombinatoricsGraph.ExplicitBoundsMono

section

noncomputable section

namespace ExplicitBounds.WittSubspaceComplexNs

open _root_.NumberField Module
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

private theorem core_arithmetic_le_of_log_abs_lem {n : ℤ} (hn : n ≠ 0) {B : ℝ} (h : Real.log |(n : ℝ)| ≤ B) :
    Arithmetic2.artinGaloisDef n ≤ B :=
  (log_abs_le_lem_58 n hn).trans_le h

private theorem core_arithmetic_le_lem_6594 (a b c e f : ℤ) :
    Arithmetic2.artinGaloisDef (a * b * c * e * f) ≤ Arithmetic2.artinGaloisDef a + Arithmetic2.artinGaloisDef b + Arithmetic2.artinGaloisDef c + Arithmetic2.artinGaloisDef e + Arithmetic2.artinGaloisDef f := by
  linarith [log_abs_le_lem_188 (a * b * c * e) f, log_abs_le_lem_188 (a * b * c) e, log_abs_le_lem_188 (a * b)
      c,
    log_abs_le_lem_188 a b]

private theorem prod_ne_zero_lem_68 {F : Type} [Field F] [NumberField F] {r : ℕ}
    {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) : ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  simp only [ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, pow_eq_zero_iff',
    not_exists, not_and_or, not_not] at h ⊢
  exact fun j => (h j).imp id fun hj => by omega

theorem finrank_ne_zero_lem_14 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (δ : ℝ)
    (X : F) (R : PolynomialRingsNs1704 F r) (hR : R.CoreArithmeticNs190 X)
    (val_fld_2332 : δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X)
    (h_eq_hyp_6070 : (wittSubspaceDef_410 (finrank ℚ F) r : ℝ) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ AbcStatement.ht X) :
    mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c ≠ 0 ∧ mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.m ≠ 0 ∧
      finrank ℚ F * (AbcStatement.ht X - wittSubspaceDef_410 (finrank ℚ F) r * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) ≤
        Arithmetic2.artinGaloisDef (Algebra.norm ℤ (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c)) ∧
      finrank ℚ F * (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20) + Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R
          Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) + AbcStatement.ht X * (δ - 6 / r) -
          wittSubspaceDef_410 (finrank ℚ F) r * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) ≤ Arithmetic2.artinGaloisDef (Algebra.norm ℤ (mvpolyPolyDef_268 R
              Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred)) ∧
      Arithmetic2.artinGaloisDef (Algebra.norm ℤ (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred)) ≤ 10 * finrank ℚ F * AbcStatement.ht
          X := by
  obtain ⟨hna, hnb, hnc, hsa, finrank_le_lem_260, h_step_hyp_8892⟩ := R.hn
  have hL : 1 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := combinatorics_graph_le_lem_1950 F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h_step_hyp_56624 : 2 * (r : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hr'
  have h_le_hyp_5898 : 0 ≤ (r : ℝ)⁻¹ := by positivity
  have h_step_hyp_51420 : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have h_poly_hyp_102 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hE : (abelianHeightsDef_740 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp [abelianHeightsDef_740]
  have hC : (wittSubspaceDef_410 (finrank ℚ F) r : ℝ) =
      100 * ((abelianHeightsDef_740 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp [wittSubspaceDef_410]
  have h_finrank_le_hyp_148 : (r : ℝ) * (finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) ≤ (r : ℝ) ^ 4 * (finrank ℚ F *
      Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) :=
    mul_le_mul_of_nonneg_right h_step_hyp_51420 (by positivity)
  have h_le_hyp_10188 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := le_mul_of_one_le_right
      (by positivity) hL
  have h_finrank_le_hyp_120 : (finrank ℚ F : ℝ) ≤ finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := le_mul_of_one_le_right
      (by positivity) hL
  have h_le_hyp_12448 : 0 ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) := by positivity
  have h_finrank_lt_hyp_32 : (r : ℝ) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ (r : ℝ) ^ 4 * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F :=
      mul_le_mul_of_nonneg_right h_step_hyp_51420 (by positivity)
  have h_step_hyp_53838 : 100 * ((finrank ℚ F : ℝ) + 1) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ abelianHeightsDef_740 (finrank ℚ F) *
      Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F :=
    mul_le_mul_of_nonneg_right (by rw [hE]; linarith) (by linarith)
  have val_fld_4704 : (wittSubspaceDef_410 (finrank ℚ F) r : ℝ) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F = 100 * (abelianHeightsDef_740 (finrank ℚ
      F) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) +
      100 * (finrank ℚ F * ((r : ℝ) ^ 4 * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F)) + 100 * ((r : ℝ) ^ 4 *
          Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) := by
    rw [hC]; ring
  have hM₁ : R.polynomialRingsDef_472 ≠ 0 := by
    simp only [PolynomialRingsNs1704.polynomialRingsDef_472]; positivity
  have hμ : (R.tensorLiouvilleDef_6 : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero h_step_hyp_8892 hM₁)
  have h_ne_zero_hyp_1484 : (R.tensorLiouvilleDef_6 : 𝓞 F) * R.polynomialRingsDef_472 ≠ 0 := mul_ne_zero hμ (Int.cast_ne_zero.mpr hM₁)
  have zc : mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c = (R.tensorLiouvilleDef_6 : 𝓞 F) * R.polynomialRingsDef_472 * R.c := rfl
  have norm_abs_le_lem_50 : mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 =
      ((R.tensorLiouvilleDef_6 * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224 : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have matrix_linear_eq_lem_13958 : (R.sum_le_lem_288 : 𝓞 F) * R.a = R.prodDef_84 * R.a₂ := R.matrix_linear_eq_lem_13958
    change (R.tensorLiouvilleDef_6 : 𝓞 F) * R.prodDef_84 * R.polynomialRingsDef_1006 = _
    simp only [PolynomialRingsNs1704.polynomialRingsDef_1006]; push_cast
    linear_combination (-((R.tensorLiouvilleDef_6 : 𝓞 F) * R.ζ ^ r * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.nb * R.core_arithmetic_le_lem_4224)) * matrix_linear_eq_lem_13958
  have surjDef_24 : mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 =
      ((R.tensorLiouvilleDef_6 * R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224 : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have artin_galois_le_lem_2990 : (R.nb : 𝓞 F) * (R.c - R.a) = R.artin_galois_prop_lem_472 * R.b₂ := R.artin_galois_le_lem_2990
    change (R.tensorLiouvilleDef_6 : 𝓞 F) * R.artin_galois_prop_lem_472 * R.polynomialRingsDef_1100 = _
    simp only [PolynomialRingsNs1704.polynomialRingsDef_1100]; push_cast
    linear_combination (-((R.tensorLiouvilleDef_6 : 𝓞 F) * R.ξ ^ r * (R.polynomialRingsDef_692 : 𝓞 F) ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224)) * artin_galois_le_lem_2990
  have h_le_hyp_13190 : Arithmetic2.artinGaloisDef R.M₀ ≤ ((finrank ℚ F : ℝ) + abelianHeightsDef_740 (finrank ℚ F)) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6
      F :=
    core_arithmetic_le_of_log_abs_lem h_step_hyp_8892 (by linarith [hR.ideal_norm_ideal_le_fld_2, hR.gcd])
  have h_finrank_le_hyp_38 := core_arithmetic_le_of_log_abs_lem hsa hR.val_fld_3494.1
  have lsb := core_arithmetic_le_of_log_abs_lem finrank_le_lem_260 hR.val_fld_3656.1
  have h_le_hyp_516 := core_arithmetic_le_of_log_abs_lem hna hR.polynomialRingsDef_692.1
  have h_le_hyp_5312 := core_arithmetic_le_of_log_abs_lem hnb hR.artin_galois_le_lem_2234.1
  have h_le_hyp_1690 := core_arithmetic_le_of_log_abs_lem hnc hR.sc.1
  have val_mem_lem_48 := mul_le_mul_of_nonneg_left h_finrank_le_hyp_38 (Nat.cast_nonneg r)
  have h_finrank_le_hyp_60 := mul_le_mul_of_nonneg_left lsb (Nat.cast_nonneg r)
  have h_le_hyp_3918 : Arithmetic2.artinGaloisDef R.tensorLiouvilleDef_6 ≤
      Arithmetic2.artinGaloisDef R.M₀ + Arithmetic2.artinGaloisDef (R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224) :=
    log_abs_le_lem_188 _ _
  have h_eq_hyp_5088 := core_arithmetic_le_lem_6594 (R.polynomialRingsDef_692 ^ r) (R.artin_galois_le_lem_2234 ^ r) R.sum_le_lem_288 R.nb R.core_arithmetic_le_lem_4224
  have h_eq_hyp_5944 := abs_le_lem_678 R.polynomialRingsDef_692 r
  have h_eq_hyp_2694 := abs_le_lem_678 R.artin_galois_le_lem_2234 r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + abelianHeightsDef_740 (finrank ℚ F)) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6
      F +
      3 * r * finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + 6 * (r : ℝ) ^ 4 * finrank ℚ F *
          Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := ⟨_, rfl⟩
  have matrixDef_514 : Arithmetic2.artinGaloisDef (R.tensorLiouvilleDef_6 * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224) ≤ K := by
    have := core_arithmetic_le_lem_6594 R.tensorLiouvilleDef_6 (R.artin_galois_le_lem_2234 ^ r) R.sum_le_lem_288 R.nb R.core_arithmetic_le_lem_4224
    linarith
  have AlgClosureLoc6 : Arithmetic2.artinGaloisDef (R.tensorLiouvilleDef_6 * R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224) ≤ K := by
    have := core_arithmetic_le_lem_6594 R.tensorLiouvilleDef_6 (R.polynomialRingsDef_692 ^ r) R.sum_le_lem_288 R.nb R.core_arithmetic_le_lem_4224
    linarith
  have ha₀ : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20) ≤ K + Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (R.a * R.ζ ^ r) := by
    rw [norm_abs_le_lem_50]; linarith [polynomial_rings_le_lem_316 ((R.tensorLiouvilleDef_6 * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224 : ℤ) : 𝓞 F)
      (R.a * R.ζ ^ r), combinatorics_graph_eq_lem_2140 (F := F) (R.tensorLiouvilleDef_6 * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224)]
  have hb₀ : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) ≤ K + Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((R.c - R.a) * R.ξ ^ r) :=
      by
    rw [surjDef_24]; linarith [polynomial_rings_le_lem_316 ((R.tensorLiouvilleDef_6 * R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224 : ℤ) : 𝓞 F)
      ((R.c - R.a) * R.ξ ^ r), combinatorics_graph_eq_lem_2140 (F := F) (R.tensorLiouvilleDef_6 * R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224)]
  have core_arithmetic_exists_lem_828 : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have norm_le_lem : (finrank ℚ F : ℝ) * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (R.a * R.ζ ^ r) ≤ logNorm R.a + finrank ℚ F * (r *
      Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) := by
    have := mul_le_mul_of_nonneg_left hR.val_fld_3494.2.1 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    rwa [mul_add, mul_div_cancel₀ _ core_arithmetic_exists_lem_828] at this
  have matrix_linear_le_lem_1332 : (finrank ℚ F : ℝ) * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((R.c - R.a) * R.ξ ^ r) ≤
      logNorm (R.c - R.a) + finrank ℚ F * (r * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) := by
    have := mul_le_mul_of_nonneg_left hR.val_fld_3656.2.1 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    rwa [mul_add, mul_div_cancel₀ _ core_arithmetic_exists_lem_828] at this
  have matrixLinearDef_96 : logNorm R.a ≤ finrank ℚ F * (AbcStatement.ht X + Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + (3 * finrank ℚ F +
      1)) :=
    (finrank_le_lem_138 _ hR.ha).2.trans (by gcongr; exact hR.poly_prop_of_coeff_lem_4)
  have ub : logNorm (R.c - R.a) ≤
      finrank ℚ F * (AbcStatement.ht X + Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + (3 * finrank ℚ F + 1) + 1) :=
    (finrank_le_lem_138 _ hR.hb).2.trans (by gcongr; exact hR.matrix_det_ne_zero_of_lin_indep_lem_4)
  have IsSubmoduleAbsExistsPred82 : logNorm R.c ≤ finrank ℚ F * (AbcStatement.ht X + Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) :=
    (finrank_le_lem_138 _ R.hc).2.trans (by gcongr; exact hR.complexAnalyticDef_134)
  have hU : R.prodDef_84 ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.a₂) ?_
    rw [PolynomialRingsNs1704.prodDef_84, ← R.matrix_linear_eq_lem_13958]; exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hR.ha
  have hV : R.artin_galois_prop_lem_472 ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.b₂) ?_
    rw [PolynomialRingsNs1704.artin_galois_prop_lem_472, ← R.artin_galois_le_lem_2990]; exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hR.hb
  have hW : R.prodDef ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.c₂) ?_
    rw [PolynomialRingsNs1704.prodDef, ← R.mvpoly_poly_eq_lem_1066]; exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc
  have hga := prod_ne_zero_lem_68 hU
  have hgb := prod_ne_zero_lem_68 hV
  have matrix_linear_mem_lem_2216 := prod_ne_zero_lem_68 hW
  have hφ : logNorm R.prodDef_128 = logNorm (∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) +
      logNorm (∏ j, R.ub j ^ (ex r j - 1)) + logNorm (∏ j, R.IsSubmoduleAbsExistsPred82 j ^ (ex r j - 1)) := by
    rw [PolynomialRingsNs1704.prodDef_128, witt_subspace_eq_lem_1854 _ _ (mul_ne_zero hga hgb) matrix_linear_mem_lem_2216,
      witt_subspace_eq_lem_1854 _ _ hga hgb]
  have hψ : mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred = R.prodDef_128 := rfl
  refine ⟨by rw [zc]; exact mul_ne_zero h_ne_zero_hyp_1484 R.hc, pow_ne_zero _ hμ, ?_, ?_, ?_⟩
  ·
    have h1 := log_abs_ne_zero_lem_10 (Algebra.norm ℤ (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c))
    change logNorm _ ≤ _ at h1
    rw [zc, witt_subspace_eq_lem_1854 _ _ h_ne_zero_hyp_1484 R.hc] at h1
    rw [zc]
    have h2 : 3 * (finrank ℚ F : ℝ) + 1 ≤ wittSubspaceDef_410 (finrank ℚ F) r * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F :=
        by linarith
    linarith [(finrank_le_lem_138 _ h_ne_zero_hyp_1484).1, hR.core_arithmetic_le_lem_4224, mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ finrank ℚ F)]
  ·
    have h1 := log_abs_ne_zero_lem_10 (Algebra.norm ℤ (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred))
    change logNorm _ ≤ _ at h1
    rw [hψ] at h1 ⊢
    have coreArithmeticDef_2880 := hR.polynomialRingsDef_692.2.2
    have artin_galois_le_lem_508 := hR.artin_galois_le_lem_2234.2.2
    have IsCoreArithmeticEqPred2394 := hR.sc.2.2
    rw [div_eq_mul_inv] at coreArithmeticDef_2880 artin_galois_le_lem_508 IsCoreArithmeticEqPred2394 ⊢
    generalize (r : ℝ)⁻¹ = t at coreArithmeticDef_2880 artin_galois_le_lem_508 IsCoreArithmeticEqPred2394 h_step_hyp_56624 h_le_hyp_5898 ⊢
    have h_integral_hyp_2 := hR.sum_mem_of_ideal_lem_10
    have h_eq_hyp_1794 := hR.core_arithmetic_le_lem_4224
    have h_finrank_le_hyp_68 := mul_le_mul_of_nonneg_left val_fld_2332 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have CombinatoricsGraphNs884 := mul_le_mul_of_nonneg_left ha₀ (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have CombinatoricsGraphNs460 := mul_le_mul_of_nonneg_left hb₀ (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have ta := mul_le_mul_of_nonneg_left matrixLinearDef_96 h_le_hyp_5898
    have tb := mul_le_mul_of_nonneg_left ub h_le_hyp_5898
    have prod_eq_of_matrix_sum_lem := mul_le_mul_of_nonneg_left IsSubmoduleAbsExistsPred82 h_le_hyp_5898
    obtain ⟨PolynomialRingsNs308, h_step_hyp_43784⟩ : ∃ PolynomialRingsNs308 : ℝ, PolynomialRingsNs308 = 2 * K + 2 * r * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + 10 * finrank ℚ F +
        6 +
        t * (6 * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + 12 * finrank ℚ F + 6) + 3 * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := ⟨_, rfl⟩
    have main : (finrank ℚ F : ℝ) * (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20) + Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2
        (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104)) +
        finrank ℚ F * (δ * AbcStatement.ht X) - 6 * t * (finrank ℚ F * AbcStatement.ht X) -
        finrank ℚ F * PolynomialRingsNs308 ≤ logNorm R.prodDef_128 := by
      rw [h_step_hyp_43784]; linarith
    have tX : 0 ≤ (1 - 2 * t) * (6 * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + 12 * finrank ℚ F + 6) :=
      mul_nonneg (sub_nonneg.2 h_step_hyp_56624) (by positivity)
    have h_step_hyp_32754 : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F :=
      le_mul_of_one_le_right (by positivity) hL
    have h_finrank_eq_hyp_22 : PolynomialRingsNs308 ≤ wittSubspaceDef_410 (finrank ℚ F) r * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
      rw [h_step_hyp_43784, hK]; linarith
    linarith [mul_le_mul_of_nonneg_left h_finrank_eq_hyp_22 (by positivity : (0 : ℝ) ≤ finrank ℚ F)]
  ·
    have h1 : Arithmetic2.artinGaloisDef (Algebra.norm ℤ (mvpolyPolyDef_268 R Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.IsSuppAbsLePred)) ≤ finrank ℚ F * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2
        R.prodDef_128 :=
      finrank_le_lem_196 _
    have h2 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.prodDef_128 ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) +
        Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (∏ j, R.ub j ^ (ex r j - 1)) + Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (∏ j, R.IsSubmoduleAbsExistsPred82 j ^ (ex r j - 1)) := by
      rw [PolynomialRingsNs1704.prodDef_128]
      linarith [polynomial_rings_le_lem_316 ((∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.IsSubmoduleAbsExistsPred82 j ^ (ex r j - 1)), polynomial_rings_le_lem_316 (∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1))
        (∏ j, R.ub j ^ (ex r j - 1))]
    have cont_mem_lem_4 := hR.polynomialRingsDef_692.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have matrix_linear_eq_of_cont_lem_18 := hR.artin_galois_le_lem_2234.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have polynomialRingsDef_228 := hR.sc.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have Q : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.prodDef_128 ≤ 10 * AbcStatement.ht X := by
      linarith [hR.poly_prop_of_coeff_lem_4, hR.matrix_det_ne_zero_of_lin_indep_lem_4, hR.complexAnalyticDef_134]
    calc _ ≤ finrank ℚ F * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.prodDef_128 := h1
      _ ≤ finrank ℚ F * (10 * AbcStatement.ht X) := by gcongr
      _ = _ := by ring

end ExplicitBounds.WittSubspaceComplexNs
