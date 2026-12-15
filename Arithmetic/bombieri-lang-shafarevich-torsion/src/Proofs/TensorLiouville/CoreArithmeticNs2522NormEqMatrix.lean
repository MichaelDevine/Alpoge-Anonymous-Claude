import Proofs.CoreArithmetic.CoreArithmeticNs2522AbsEq1052
import Proofs.CoreArithmetic.CoreArithmeticNs2522PolynomialRingsNe
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticMatrixPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CardLt10

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem CoreArithmeticNs194.MatrixLinearNs1850.norm_eq_of_matrix_lem_12 {W : Matrix (Fin g) (Fin g) ℂ} {T : CoreArithmeticNs194 (Fin g)} {κ : ℂ}
    (hT : T.MatrixLinearNs1850 Ω W κ) (h : MatrixLinearNs1282 Ω) (hM : M ≠ 0) (h₂ : Even M) (b : MatrixLinearNs1568 (Fin g) M) :
    ∃ a : MatrixLinearNs1568 (Fin g) M, ‖CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 a)‖ = ‖κ‖ * ‖CoreArithmeticNs1748 W (IsConvexMeasureExistsPred2 b)‖ := by
  have h1 : CoreArithmeticNs22 2 (IsConvexMeasureExistsPred2 b - core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (IsConvexMeasureExistsPred2 b) := CoreArithmeticNs22.symm ⟨T.det_eq_lem_278, sub_sub_cancel _ _⟩
  obtain ⟨l, hl⟩ := core_arithmetic_iff_lem_168.1 ((h1.core_arithmetic_prop_lem_3772 h₂ hM).trans (by simpa using core_arithmetic_iff_lem_706 0 b))
  obtain ⟨l', hl'⟩ := T.prop_fld_32 l
  have h2 : CoreArithmeticNs22 M (T.map.symm (IsConvexMeasureExistsPred2 b - core_arithmetic_eq_lem_118 2 T.det_eq_lem_278)) 0 :=
    core_arithmetic_iff_lem_168.2 ⟨l', by rw [hl, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, map_smul, hl']⟩
  obtain ⟨a, ha⟩ := h2.convex_measure_eq_zero_lem_962 hM
  obtain ⟨η, hη, -, e⟩ := ha.norm_eq_lem_52 core_arithmetic_eq_lem_21238
  have e' := congrArg norm (e Ω h none)
  rw [matrix_linear_eq_lem_10374 h.1, matrix_linear_eq_lem_10374 h.1, norm_mul, hη, one_mul, zero_add] at e'
  refine ⟨a, e'.symm.trans ?_⟩
  rw [hT.2.2, mvpoly_poly_eq_lem_4, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one, one_mul,
    card_norm_sum_ne_zero_lem, one_mul]

private theorem tensor_liouville_eq_lem_564 (h : MatrixLinearNs1282 Ω) (i : Fin g) : ((matrixDetAbsDef i Ω).map im).map ofReal =
    matrixMatrixDef_230 i Ω * ((Ω.map im).map ofReal * (matrixMatrixDef_230 i Ω)ᴴ) := by
  have left : ∀ (Z : Matrix (Fin g) (Fin g) ℂ) j k, (matrixMatrixDef_230 i Ω * Z) j k =
      if j = i then Z i k / Ω i i else Z j k - Ω j i * Z i k / Ω i i := fun Z j k =>
    matrix_linear_eq_of_matrix_lem_254 i Ω (fun l => Z l k) j
  have right : ∀ (Z : Matrix (Fin g) (Fin g) ℂ) j k, (Z * (matrixMatrixDef_230 i Ω)ᴴ) j k = if k = i then
      Z j i / starRingEnd ℂ (Ω i i) else Z j k - starRingEnd ℂ (Ω k i) * Z j i / starRingEnd ℂ (Ω i i) :=
    fun Z j k => by
      rw [← conjTranspose_conjTranspose Z, ← conjTranspose_mul, conjTranspose_apply, left]
      split_ifs <;> simp
  have hτ := matrix_det_ne_zero_lem_84 h i
  have hτ' : starRingEnd ℂ (Ω i i) ≠ 0 := (_root_.map_ne_zero _).2 hτ
  ext j k
  rw [left, right, right]
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp only [matrixDetAbsDef, hj, hk, map_apply, of_apply, im_eq_sub_conj, ite_true, ite_false, map_div₀, map_sub,
      map_mul, map_neg, map_one, h.1.apply i] <;> field_simp <;> ring

private theorem det_norm_eq_lem (h : MatrixLinearNs1282 Ω) (i : Fin g) :
    ((matrixDetAbsDef i Ω).map im).det = (Ω.map im).det / ‖Ω i i‖ ^ 2 := by
  have cast : ∀ Y : Matrix (Fin g) (Fin g) ℝ, (Y.map ofReal).det = (Y.det : ℂ) := fun Y =>
    (ofRealHom.map_det Y).symm
  have := congrArg det (tensor_liouville_eq_lem_564 h i)
  rw [det_mul, det_mul, det_conjTranspose, matrix_det_eq_lem_268, cast, cast] at this
  refine ofReal_injective (this.trans ?_)
  rw [ofReal_div, ofReal_pow, ← mul_conj']
  simp only [one_div, star_inv₀, RCLike.star_def]
  ring

private theorem det_eq_of_matrix_lem_144 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    (((U.map ((↑) : ℤ → ℂ))ᵀ * Ω * U.map ((↑) : ℤ → ℂ)).map im).det = (Ω.map im).det := by
  have e : ((U.map ((↑) : ℤ → ℂ))ᵀ * Ω * U.map ((↑) : ℤ → ℂ)).map im = (U.map ((↑) : ℤ → ℝ))ᵀ * Ω.map im * U.map (↑) := by
    ext j k
    simp [mul_apply, im_sum, re_sum]
  have d : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
  rw [e, det_mul, det_mul, det_transpose, d]
  rcases Int.isUnit_iff.1 hU with k | k <;> simp [k]

theorem CoreArithmeticNs24.core_arithmetic_prop_of_computable_lem {W : Matrix (Fin g) (Fin g) ℂ} (s : CoreArithmeticNs24 Ω W) (h : MatrixLinearNs1282 Ω) (hM : M ≠ 0) (h₂ : Even M)
    (b : MatrixLinearNs1568 (Fin g) M) : ∃ a : MatrixLinearNs1568 (Fin g) M,
      ‖CoreArithmeticNs1748 W (IsConvexMeasureExistsPred2 b)‖ ^ 4 * (W.map im).det = ‖CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 a)‖ ^ 4 * (Ω.map im).det := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := matrix_prop_lem_66 hS
    obtain ⟨a, ha⟩ := (hT Ω h).norm_eq_of_matrix_lem_12 h hM h₂ b
    have e : (Ω + S.map ((↑) : ℤ → ℂ)).map im = Ω.map im := by
      ext j k
      simp
    exact ⟨a, by rw [ha, e, norm_one, one_mul]⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := matrix_prop_of_det_lem_6 hU
    obtain ⟨a, ha⟩ := (hT Ω h).norm_eq_of_matrix_lem_12 h hM h₂ b
    exact ⟨a, by rw [ha, det_eq_of_matrix_lem_144 hU, norm_one, one_mul]⟩
  | invert i =>
    obtain ⟨a, ha⟩ := (core_arithmetic_prop_lem_1750 h i).norm_eq_of_matrix_lem_12 h hM h₂ b
    have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 4 = ‖Ω i i‖ ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, ← norm_pow, one_div, cpow_ofNat_inv_pow]
      simp
    exact ⟨a, by rw [ha, det_norm_eq_lem h, mul_pow, norm_div, div_pow, h1, norm_one]; ring⟩

theorem CombinatoricsGraphNs10.det_le_lem_6 (h : CombinatoricsGraphNs10 Ω) : (1 / (2 * (g + 1).factorial) : ℝ) ^ g ≤ (Ω.map im).det := by
  have hY := h.absDef_314.2.isHermitian
  rw [hY.det_eq_prod_eigenvalues]
  have key : ∀ i, (1 / (2 * (g + 1).factorial) : ℝ) ≤ hY.eigenvalues i := fun i => by
    have h1 := h.InjSurjStruct (hY.eigenvectorBasis i).ofLp
    have h2 : ∑ j, (hY.eigenvectorBasis i).ofLp j ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hY.eigenvectorBasis.orthonormal.1 i, one_pow]
    have h3 : matrixMatrixDef_162 Ω (hY.eigenvectorBasis i).ofLp = hY.eigenvalues i := (hY.eigenvalues_eq i).symm
    rw [h2, h3] at h1
    rw [div_le_iff₀' (by positivity)]
    exact_mod_cast h1
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => by positivity) fun i _ => key i

theorem det_norm_le_lem_6 (hM : coreArithmeticDef_1530 g ≤ M) (h₂ : Even M) (h : Siegel Ω) :
    (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g : ℝ) ≤ (⨆ c, ‖matrixDef_668 M Ω c‖) ^ 4 * (Ω.map im).det := by
  have prop_fld_1538 : M ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hM).ne'
  obtain ⟨W, hW, c⟩ := witt_subspace_prop_of_prime_spectrum_ideal_lem (Ω := Ω) h
  have key : MatrixLinearNs1282 Ω → ∃ a : MatrixLinearNs1568 (Fin g) M,
      (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g : ℝ) ≤ ‖CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 a)‖ ^ 4 * (Ω.map im).det := by
    clear h
    induction c using Relation.ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨b, hb⟩ := hW.norm_exists_lem_194 hM
      refine fun _ => ⟨b, mul_le_mul ?_ hW.det_le_lem_6 (by positivity) (by positivity)⟩
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hb 4)
    | head s _ ih =>
      intro k
      obtain ⟨b, hb⟩ := ih (s.absDef_314 k)
      obtain ⟨a, ha⟩ := s.core_arithmetic_prop_of_computable_lem k prop_fld_1538 h₂ b
      exact ⟨a, ha ▸ hb⟩
  obtain ⟨a, ha⟩ := key h
  have h_mem_hyp_634 : ‖coreArithmeticDef_2526 a‖ = 1 :=
    norm_eq_one_of_pow_eq_one (abs_ne_zero_lem_282 a) (mul_ne_zero two_ne_zero (pow_ne_zero _ prop_fld_1538))
  have hle : ‖CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 a)‖ ≤ ⨆ c, ‖matrixDef_668 M Ω c‖ := by
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove a)
    rw [core_arithmetic_eq_lem_9660 h.1, norm_mul, h_mem_hyp_634, one_mul]
  exact ha.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 4) h.2.det_pos.le)

end CoreArithmeticNs2522
