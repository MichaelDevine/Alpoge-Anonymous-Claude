import Proofs.WittSubspace.FPolynomialRingsNs1980
import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPoly

noncomputable section
namespace Arithmetic2.F
open NumberField Module Arithmetic2.WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

namespace CoreArithmeticNs688
variable {F : Type} [Field F] [NumberField F]

theorem log_abs_ne_zero_lem_10 (n : ℤ) : Real.log |(n : ℝ)| ≤ artinGaloisDef n := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [artinGaloisDef]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)

theorem log_abs_le_lem_10 (n : ℤ) (h : n ≠ 0) : artinGaloisDef n = Real.log |(n : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  unfold artinGaloisDef; rw [max_eq_right h1]

theorem core_arithmetic_le_of_log_abs_lem_2 (n : ℤ) (h : n ≠ 0) {B : ℝ} (hB : Real.log |(n : ℝ)| ≤ B) : artinGaloisDef n ≤ B := by
  rw [log_abs_le_lem_10 n h]; exact hB

theorem abs_le_lem_678 (x : ℤ) (k : ℕ) : artinGaloisDef (x ^ k) ≤ k * artinGaloisDef x := by
  induction k with
  | zero => simp [artinGaloisDef]
  | succ k ih =>
    rw [pow_succ]
    have := log_abs_le_lem_66 (x ^ k) x
    push_cast
    linarith

theorem core_arithmetic_le_lem_910 (a b c e f : ℤ) : artinGaloisDef (a * b * c * e * f) ≤ artinGaloisDef a + artinGaloisDef b + artinGaloisDef c + artinGaloisDef e + artinGaloisDef f := by
  have := log_abs_le_lem_66 (a * b * c * e) f
  have := log_abs_le_lem_66 (a * b * c) e
  have := log_abs_le_lem_66 (a * b) c
  have := log_abs_le_lem_66 a b
  linarith

theorem prod_ne_zero_lem_48 {r : ℕ} {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) :
    ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff] at h ⊢
  intro j hj
  have hj' := h j hj
  rcases Nat.eq_zero_or_pos (ex r j) with he | he
  · rw [he]; simp
  · exact pow_ne_zero _ (fun h0 => hj' (by rw [h0]; exact zero_pow he.ne'))

end CoreArithmeticNs688

open CoreArithmeticNs688 in
theorem core_arithmetic_le_lem_2498 : IsWittSubspaceEqPred1582 := by
  intro hL F _ _ r hr δ X R hB hδ hh
  have Lmul : ∀ x y : 𝓞 F, logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := fun x y => (hL F x y).1
  have h_step_hyp_38080 : ∀ x : 𝓞 F, x ≠ 0 → 0 ≤ logNorm x ∧ logNorm x ≤ finrank ℚ F * logHeightFinrankDef_2 x :=
    fun x hx => (hL F x x).2.2.2.2.2.1 hx
  have h_step_hyp_46624 : ∀ x y : 𝓞 F, x ≠ 0 → y ≠ 0 → logNorm (x * y) = logNorm x + logNorm y :=
    fun x y => (hL F x y).2.2.2.2.2.2.1
  have Lint : ∀ n : ℤ, logHeightFinrankDef_2 (n : 𝓞 F) = artinGaloisDef n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have val_fld_5668 : (1 : ℝ) ≤ discrLogAbsDef_6 F := discr_abs_le_lem_18 F
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have norm_le_lem_480 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h_eq_hyp_4180 : (r : ℝ) ≠ 0 := by positivity
  have matrix_linear_mem_lem_1702 : (r : ℝ)⁻¹ * r = 1 := inv_mul_cancel₀ h_eq_hyp_4180
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have polynomial_rings_eq_lem_2624 : (r : ℝ)⁻¹ ≤ 1 / 2 := by nlinarith [mul_nonneg matrix_linear_exists_lem_1318 (sub_nonneg.mpr norm_le_lem_480)]
  have e2 : (2 : ℝ) / r = 2 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have core_arithmetic_eq_lem_18972 : (6 : ℝ) / r = 6 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have hE : (abelianHeightsDef_740 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp only [abelianHeightsDef_740]; push_cast; ring
  have hcF : (wittSubspaceDef_370 (finrank ℚ F) r : ℝ) =
      100 * ((abelianHeightsDef_740 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp only [wittSubspaceDef_370]; push_cast; ring
  have val_fld_3162 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have := pow_nonneg hD.le 2
    have := pow_nonneg hD.le 3
    nlinarith
  have h_step_hyp_1750 : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (abelianHeightsDef_740 (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have h_step_hyp_51420 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ r := by linarith
    calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (r : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have h_step_hyp_14068 : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have h_finrank_le_hyp_168 : (abelianHeightsDef_740 (finrank ℚ F) : ℝ) ≤ (abelianHeightsDef_740 (finrank ℚ F) : ℝ) * discrLogAbsDef_6 F :=
    le_mul_of_one_le_right (by positivity) val_fld_5668
  have h_finrank_le_hyp_88 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * discrLogAbsDef_6 F) := by positivity
  have h_le_hyp_14918 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * discrLogAbsDef_6 F := le_mul_of_one_le_right h_step_hyp_14068 val_fld_5668
  have h_finrank_le_hyp_54 : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right h_step_hyp_51420 hD.le
  have h_finrank_le_hyp_98 : (wittSubspaceDef_370 (finrank ℚ F) r : ℝ) ≤ (wittSubspaceDef_370 (finrank ℚ F) r : ℝ) * discrLogAbsDef_6 F := by
    exact le_mul_of_one_le_right (by positivity) val_fld_5668
  have h_le_hyp_1424 : (0 : ℝ) ≤ AbcStatement.ht X := le_trans (by positivity) hh

  have h_finrank_ne_zero_hyp_2 : (finrank ℚ F : ℝ) ≠ 0 := hD.ne'
  have h_le_hyp_4022 : (0 : ℝ) ≤ discrLogAbsDef_6 F := by linarith
  have val_fld_2826 : (1 : ℝ) ≤ (abelianHeightsDef_740 (finrank ℚ F) : ℝ) := by linarith
  obtain ⟨hna, hnb, hnc, hsa, finrank_le_lem_260, prop_fld_1538⟩ := R.hn
  have hM1 : R.M₁ ≠ 0 := by
    unfold PolynomialRingsNs1980.M₁
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hsa) (pow_ne_zero _ finrank_le_lem_260))
      hna) hnb) hnc
  have hμ : R.μ ≠ 0 := mul_ne_zero prop_fld_1538 hM1
  have h_ne_zero_hyp_366 : (R.μ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hμ
  have h_ne_zero_hyp_110 : (R.M₁ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hM1
  have zc : mvpolyPolyDef_268 R ArtinGaloisFramesNs.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
  have matrixMatrixDef_208 : mvpolyPolyDef_268 R ArtinGaloisFramesNs.m = (R.μ : 𝓞 F) ^ 2 := rfl
  have h_step_hyp_5598 : mvpolyPolyDef_268 R ArtinGaloisFramesNs.IsSuppAbsLePred = R.φ := rfl
  have norm_abs_le_lem_50 : mvpolyPolyDef_268 R ArtinGaloisFramesNs.absDef_20 = ((R.μ * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224 : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have matrix_linear_eq_lem_13958 : (R.sum_le_lem_288 : 𝓞 F) * R.a = R.U * R.a₂ := R.matrix_linear_eq_lem_13958
    show (R.μ : 𝓞 F) * R.U * R.a₁ = _
    simp only [PolynomialRingsNs1980.a₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.nb * R.core_arithmetic_le_lem_4224)) * matrix_linear_eq_lem_13958
  have surjDef_24 : mvpolyPolyDef_268 R ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 =
      ((R.μ * R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224 : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have artin_galois_le_lem_2990 : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.artin_galois_le_lem_2990
    show (R.μ : 𝓞 F) * R.V * R.b₁ = _
    simp only [PolynomialRingsNs1980.b₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.polynomialRingsDef_692 : 𝓞 F) ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224)) * artin_galois_le_lem_2990
  have h_le_hyp_5868 : artinGaloisDef R.M₀ ≤ ((finrank ℚ F : ℝ) + abelianHeightsDef_740 (finrank ℚ F)) * discrLogAbsDef_6 F :=
    core_arithmetic_le_of_log_abs_lem_2 _ prop_fld_1538 (by have := hB.ideal_norm_ideal_le_fld_2; have := hB.gcd; linarith)
  have h_finrank_le_hyp_38 : artinGaloisDef R.polynomialRingsDef_692 ≤ finrank ℚ F * discrLogAbsDef_6 F := core_arithmetic_le_of_log_abs_lem_2 _ hsa hB.val_fld_3494.1
  have lsb : artinGaloisDef R.artin_galois_le_lem_2234 ≤ finrank ℚ F * discrLogAbsDef_6 F := core_arithmetic_le_of_log_abs_lem_2 _ finrank_le_lem_260 hB.val_fld_3656.1
  have h_le_hyp_516 : artinGaloisDef R.sum_le_lem_288 ≤ (r : ℝ) ^ 4 * finrank ℚ F * discrLogAbsDef_6 F := core_arithmetic_le_of_log_abs_lem_2 _ hna hB.polynomialRingsDef_692.1
  have h_le_hyp_5312 : artinGaloisDef R.nb ≤ (r : ℝ) ^ 4 * finrank ℚ F * discrLogAbsDef_6 F := core_arithmetic_le_of_log_abs_lem_2 _ hnb hB.artin_galois_le_lem_2234.1
  have h_le_hyp_1690 : artinGaloisDef R.core_arithmetic_le_lem_4224 ≤ (r : ℝ) ^ 4 * finrank ℚ F * discrLogAbsDef_6 F := core_arithmetic_le_of_log_abs_lem_2 _ hnc hB.sc.1
  have h_le_hyp_6766 : artinGaloisDef R.M₁ ≤ artinGaloisDef (R.polynomialRingsDef_692 ^ r) + artinGaloisDef (R.artin_galois_le_lem_2234 ^ r) + artinGaloisDef R.sum_le_lem_288 + artinGaloisDef R.nb + artinGaloisDef R.core_arithmetic_le_lem_4224 :=
    core_arithmetic_le_lem_910 _ _ _ _ _
  have h_le_hyp_3918 : artinGaloisDef R.μ ≤ artinGaloisDef R.M₀ + artinGaloisDef R.M₁ := log_abs_le_lem_66 _ _
  have h_eq_hyp_5944 := abs_le_lem_678 R.polynomialRingsDef_692 r
  have h_eq_hyp_2694 := abs_le_lem_678 R.artin_galois_le_lem_2234 r
  have val_mem_lem_48 : (r : ℝ) * artinGaloisDef R.polynomialRingsDef_692 ≤ r * (finrank ℚ F * discrLogAbsDef_6 F) := mul_le_mul_of_nonneg_left h_finrank_le_hyp_38 (by positivity)
  have h_finrank_le_hyp_60 : (r : ℝ) * artinGaloisDef R.artin_galois_le_lem_2234 ≤ r * (finrank ℚ F * discrLogAbsDef_6 F) := mul_le_mul_of_nonneg_left lsb (by positivity)
  have lia : artinGaloisDef (R.μ * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224) ≤
      artinGaloisDef R.μ + artinGaloisDef (R.artin_galois_le_lem_2234 ^ r) + artinGaloisDef R.sum_le_lem_288 + artinGaloisDef R.nb + artinGaloisDef R.core_arithmetic_le_lem_4224 := core_arithmetic_le_lem_910 _ _ _ _ _
  have lib : artinGaloisDef (R.μ * R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224) ≤
      artinGaloisDef R.μ + artinGaloisDef (R.polynomialRingsDef_692 ^ r) + artinGaloisDef R.sum_le_lem_288 + artinGaloisDef R.nb + artinGaloisDef R.core_arithmetic_le_lem_4224 := core_arithmetic_le_lem_910 _ _ _ _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + abelianHeightsDef_740 (finrank ℚ F)) * discrLogAbsDef_6 F +
      3 * r * finrank ℚ F * discrLogAbsDef_6 F + 6 * (r : ℝ) ^ 4 * finrank ℚ F * discrLogAbsDef_6 F := ⟨_, rfl⟩
  have h_step_hyp_22170 : artinGaloisDef (R.μ * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224) ≤ K := by rw [hK]; linarith
  have h_step_hyp_34346 : artinGaloisDef (R.μ * R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224) ≤ K := by rw [hK]; linarith
  have ha0 : logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.absDef_20) ≤ artinGaloisDef (R.μ * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224) + logHeightFinrankDef_2 (R.a * R.ζ ^ r) := by
    have := Lmul ((R.μ * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224 : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [Lint] at this; rw [norm_abs_le_lem_50]; exact this
  have polynomial_rings_eq_lem_496 : logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) ≤
      artinGaloisDef (R.μ * R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224) + logHeightFinrankDef_2 ((R.c - R.a) * R.ξ ^ r) := by
    have := Lmul ((R.μ * R.polynomialRingsDef_692 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224 : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [Lint] at this; rw [surjDef_24]; exact this
  have norm_le_lem : (finrank ℚ F : ℝ) * logHeightFinrankDef_2 (R.a * R.ζ ^ r) ≤ logNorm R.a + finrank ℚ F * (r * discrLogAbsDef_6 F) := by
    have := mul_le_mul_of_nonneg_left hB.val_fld_3494.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (logNorm R.a / finrank ℚ F) = logNorm R.a := by field_simp
    rw [mul_add, e] at this; exact this
  have matrix_linear_le_lem_1332 : (finrank ℚ F : ℝ) * logHeightFinrankDef_2 ((R.c - R.a) * R.ξ ^ r) ≤
      logNorm (R.c - R.a) + finrank ℚ F * (r * discrLogAbsDef_6 F) := by
    have := mul_le_mul_of_nonneg_left hB.val_fld_3656.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (logNorm (R.c - R.a) / finrank ℚ F) = logNorm (R.c - R.a) := by field_simp
    rw [mul_add, e] at this; exact this
  have h_eq_hyp_920 := mul_le_mul_of_nonneg_left ha0 hD.le
  have h_eq_hyp_2062 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_496 hD.le
  have h_eq_hyp_3930 := mul_le_mul_of_nonneg_left h_step_hyp_22170 hD.le
  have h_eq_hyp_706 := mul_le_mul_of_nonneg_left h_step_hyp_34346 hD.le
  have cont_eq_lem_28 := h_step_hyp_38080 R.a hB.ha
  have CoreArithmeticNs1070 := h_step_hyp_38080 (R.c - R.a) hB.hb
  have ArtinGaloisNs452 := h_step_hyp_38080 R.c R.hc
  have matrixLinearDef_96 : logNorm R.a ≤ finrank ℚ F * (AbcStatement.ht X + discrLogAbsDef_6 F + (3 * finrank ℚ F + 1)) := by
    have := mul_le_mul_of_nonneg_left hB.poly_prop_of_coeff_lem_4 hD.le; linarith [cont_eq_lem_28.2]
  have ub : logNorm (R.c - R.a) ≤ finrank ℚ F * (AbcStatement.ht X + discrLogAbsDef_6 F + (3 * finrank ℚ F + 1) + 1) := by
    have := mul_le_mul_of_nonneg_left hB.matrix_det_ne_zero_of_lin_indep_lem_4 hD.le; linarith [CoreArithmeticNs1070.2]
  have IsSubmoduleAbsExistsPred82 : logNorm R.c ≤ finrank ℚ F * (AbcStatement.ht X + discrLogAbsDef_6 F) := by
    have := mul_le_mul_of_nonneg_left hB.complexAnalyticDef_134 hD.le; linarith [ArtinGaloisNs452.2]
  have ta := mul_le_mul_of_nonneg_left matrixLinearDef_96 matrix_linear_exists_lem_1318
  have tb := mul_le_mul_of_nonneg_left ub matrix_linear_exists_lem_1318
  have prod_eq_of_matrix_sum_lem := mul_le_mul_of_nonneg_left IsSubmoduleAbsExistsPred82 matrix_linear_exists_lem_1318
  have hU : (∏ j, R.matrixLinearDef_96 j ^ ex r j) ≠ 0 := by
    intro h0
    have matrix_linear_eq_lem_13958 : (R.sum_le_lem_288 : 𝓞 F) * R.a = (∏ j, R.matrixLinearDef_96 j ^ ex r j) * R.a₂ := R.matrix_linear_eq_lem_13958
    rw [h0, zero_mul] at matrix_linear_eq_lem_13958
    exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hB.ha matrix_linear_eq_lem_13958
  have hV : (∏ j, R.ub j ^ ex r j) ≠ 0 := by
    intro h0
    have artin_galois_le_lem_2990 : (R.nb : 𝓞 F) * (R.c - R.a) = (∏ j, R.ub j ^ ex r j) * R.b₂ := R.artin_galois_le_lem_2990
    rw [h0, zero_mul] at artin_galois_le_lem_2990
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hB.hb artin_galois_le_lem_2990
  have hW : (∏ j, R.IsSubmoduleAbsExistsPred82 j ^ ex r j) ≠ 0 := by
    intro h0
    have mvpoly_poly_eq_lem_1066 : (R.core_arithmetic_le_lem_4224 : 𝓞 F) * R.c = (∏ j, R.IsSubmoduleAbsExistsPred82 j ^ ex r j) * R.c₂ := R.mvpoly_poly_eq_lem_1066
    rw [h0, zero_mul] at mvpoly_poly_eq_lem_1066
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc mvpoly_poly_eq_lem_1066
  have hga := prod_ne_zero_lem_48 hU
  have hgb := prod_ne_zero_lem_48 hV
  have matrix_linear_mem_lem_2216 := prod_ne_zero_lem_48 hW
  have h_step_hyp_23462 : logNorm R.φ = logNorm (∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) + logNorm (∏ j, R.ub j ^ (ex r j - 1)) +
      logNorm (∏ j, R.IsSubmoduleAbsExistsPred82 j ^ (ex r j - 1)) := by
    show logNorm ((∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
      (∏ j, R.IsSubmoduleAbsExistsPred82 j ^ (ex r j - 1))) = _
    rw [h_step_hyp_46624 _ _ (mul_ne_zero hga hgb) matrix_linear_mem_lem_2216, h_step_hyp_46624 _ _ hga hgb]
  have coreArithmeticDef_2880 := hB.polynomialRingsDef_692.2.2
  have artin_galois_le_lem_508 := hB.artin_galois_le_lem_2234.2.2
  have IsCoreArithmeticEqPred2394 := hB.sc.2.2
  rw [e2] at coreArithmeticDef_2880 artin_galois_le_lem_508 IsCoreArithmeticEqPred2394
  have sum_mem_of_ideal_lem_10 := hB.sum_mem_of_ideal_lem_10
  have core_arithmetic_le_lem_4224 := hB.core_arithmetic_le_lem_4224
  have h_norm_le_hyp_60 := mul_le_mul_of_nonneg_left hδ hD.le
  obtain ⟨PolynomialRingsNs308, h_step_hyp_43784⟩ : ∃ PolynomialRingsNs308 : ℝ, PolynomialRingsNs308 = 2 * K + 2 * r * discrLogAbsDef_6 F + 10 * finrank ℚ F + 6 +
      (r : ℝ)⁻¹ * (6 * discrLogAbsDef_6 F + 12 * finrank ℚ F + 6) + 3 * discrLogAbsDef_6 F := ⟨_, rfl⟩
  have main : (finrank ℚ F : ℝ) * (logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.absDef_20) + logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.matrix_linear_eq_lem_4104)) +
      finrank ℚ F * (δ * AbcStatement.ht X) - 6 * (r : ℝ)⁻¹ * (finrank ℚ F * AbcStatement.ht X) -
      finrank ℚ F * PolynomialRingsNs308 ≤ logNorm R.φ := by
    rw [h_step_hyp_43784]; linarith
  have tX : (r : ℝ)⁻¹ * (6 * discrLogAbsDef_6 F + 12 * finrank ℚ F + 6) ≤ 1 / 2 * (6 * discrLogAbsDef_6 F + 12 * finrank ℚ F + 6) :=
    mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_2624 (by positivity)
  have h_step_hyp_32754 : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * discrLogAbsDef_6 F :=
    le_mul_of_one_le_right (by positivity) val_fld_5668
  have h_finrank_le_hyp_140 : (0 : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F := by positivity
  have ArtinGaloisNs2926 : 2 * (abelianHeightsDef_740 (finrank ℚ F) : ℝ) + 18 * finrank ℚ F + 6 * r * finrank ℚ F +
      12 * (r : ℝ) ^ 4 * finrank ℚ F + 2 * r + 15 ≤ wittSubspaceDef_370 (finrank ℚ F) r := by
    rw [hcF]; linarith
  have h_eq_hyp_6222 := mul_le_mul_of_nonneg_right ArtinGaloisNs2926 h_le_hyp_4022
  have h_le_hyp_2934 : PolynomialRingsNs308 ≤ (wittSubspaceDef_370 (finrank ℚ F) r : ℝ) * discrLogAbsDef_6 F := by
    rw [h_step_hyp_43784, hK]; linarith
  have h_eq_hyp_3904 := mul_le_mul_of_nonneg_left h_le_hyp_2934 hD.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [zc]; exact mul_ne_zero (mul_ne_zero h_ne_zero_hyp_366 h_ne_zero_hyp_110) R.hc
  · rw [matrixMatrixDef_208]; exact pow_ne_zero _ h_ne_zero_hyp_366
  ·
    have h1 : logNorm (mvpolyPolyDef_268 R ArtinGaloisFramesNs.c) ≤ artinGaloisDef (Algebra.norm ℤ (mvpolyPolyDef_268 R ArtinGaloisFramesNs.c)) := log_abs_ne_zero_lem_10 _
    rw [zc, h_step_hyp_46624 _ _ (mul_ne_zero h_ne_zero_hyp_366 h_ne_zero_hyp_110) R.hc] at h1
    have h2 := (h_step_hyp_38080 _ (mul_ne_zero h_ne_zero_hyp_366 h_ne_zero_hyp_110)).1
    have h3 : 3 * (finrank ℚ F : ℝ) + 1 ≤ (wittSubspaceDef_370 (finrank ℚ F) r : ℝ) * discrLogAbsDef_6 F := by
      have : 3 * (finrank ℚ F : ℝ) + 1 ≤ (wittSubspaceDef_370 (finrank ℚ F) r : ℝ) := by
        rw [hcF]; linarith
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hD.le
    rw [zc]; linarith
  ·
    have h1 : logNorm R.φ ≤ artinGaloisDef (Algebra.norm ℤ (mvpolyPolyDef_268 R ArtinGaloisFramesNs.IsSuppAbsLePred)) := by rw [h_step_hyp_5598]; exact log_abs_ne_zero_lem_10 _
    rw [core_arithmetic_eq_lem_18972]; linarith
  ·
    have h1 : artinGaloisDef (Algebra.norm ℤ (mvpolyPolyDef_268 R ArtinGaloisFramesNs.IsSuppAbsLePred)) ≤ finrank ℚ F * logHeightFinrankDef_2 R.φ := by
      rw [h_step_hyp_5598]; exact finrank_le_lem_26 _
    have h2 : logHeightFinrankDef_2 R.φ ≤ logHeightFinrankDef_2 (∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) + logHeightFinrankDef_2 (∏ j, R.ub j ^ (ex r j - 1)) +
        logHeightFinrankDef_2 (∏ j, R.IsSubmoduleAbsExistsPred82 j ^ (ex r j - 1)) := by
      have := Lmul ((∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.IsSubmoduleAbsExistsPred82 j ^ (ex r j - 1))
      have := Lmul (∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
      show logHeightFinrankDef_2 ((∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
        (∏ j, R.IsSubmoduleAbsExistsPred82 j ^ (ex r j - 1))) ≤ _
      linarith
    have cont_mem_lem_4 : logHeightFinrankDef_2 (∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) ≤ logHeightFinrankDef_2 R.a + (r : ℝ) ^ 4 * discrLogAbsDef_6 F :=
      hB.polynomialRingsDef_692.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have matrix_linear_eq_of_cont_lem_18 : logHeightFinrankDef_2 (∏ j, R.ub j ^ (ex r j - 1)) ≤ logHeightFinrankDef_2 (R.c - R.a) + (r : ℝ) ^ 4 * discrLogAbsDef_6 F :=
      hB.artin_galois_le_lem_2234.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have polynomialRingsDef_228 : logHeightFinrankDef_2 (∏ j, R.IsSubmoduleAbsExistsPred82 j ^ (ex r j - 1)) ≤ logHeightFinrankDef_2 R.c + (r : ℝ) ^ 4 * discrLogAbsDef_6 F :=
      hB.sc.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have h_finrank_eq_hyp_26 : (wittSubspaceDef_370 (finrank ℚ F) r : ℝ) * discrLogAbsDef_6 F =
        100 * ((abelianHeightsDef_740 (finrank ℚ F) : ℝ) * discrLogAbsDef_6 F) + 100 * ((finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * discrLogAbsDef_6 F)) +
        100 * ((r : ℝ) ^ 4 * discrLogAbsDef_6 F) := by rw [hcF]; ring
    have hLE : discrLogAbsDef_6 F ≤ (abelianHeightsDef_740 (finrank ℚ F) : ℝ) * discrLogAbsDef_6 F := le_mul_of_one_le_left h_le_hyp_4022 val_fld_2826
    have Q : logHeightFinrankDef_2 (∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) + logHeightFinrankDef_2 (∏ j, R.ub j ^ (ex r j - 1)) +
        logHeightFinrankDef_2 (∏ j, R.IsSubmoduleAbsExistsPred82 j ^ (ex r j - 1)) ≤ 10 * AbcStatement.ht X := by
      have := hB.poly_prop_of_coeff_lem_4; have := hB.matrix_det_ne_zero_of_lin_indep_lem_4; have := hB.complexAnalyticDef_134
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h2.trans Q) hD.le
    linarith

end Arithmetic2.F
