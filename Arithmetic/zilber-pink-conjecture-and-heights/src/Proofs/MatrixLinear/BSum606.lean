import Proofs.CoreArithmetic.BCoreArithmetic42
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixLinear320

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Matrix Complex MatrixLinearNs2372

variable {g r : ℕ}

def sumDef_606 (y : artinGaloisDef_1040 (g + r) → ℚ) (n : Fin g → ℤ) : Fin (g + r) → ℝ :=
  fun j => Fin.addCases (fun i => (n i : ℝ)) (fun _ => 0) j - y (.inr j)
def sumDef {κ : Type} (u : κ → ℝ) : κ → ℂ := fun j => (u j : ℂ)
def matrix_linear_eq_lem_11738 {κ : Type} (u : κ → ℚ) : κ → ℝ := fun j => (u j : ℝ)
def matrixLinearDef_1064 (T : ArtinGaloisNs1088 (g + r)) (y : artinGaloisDef_1040 (g + r) → ℚ) (n : Fin g → ℤ) : ℂ :=
  ex (sumDef (sumDef_606 y n) ⬝ᵥ T *ᵥ sumDef (sumDef_606 y n) / 2 + ((sumDef_606 y n ⬝ᵥ matrix_linear_eq_lem_11738 (y ∘ .inl) + matrix_linear_eq_lem_11738 (y ∘ .inr) ⬝ᵥ matrix_linear_eq_lem_11738 (y ∘ .inl) / 2 : ℝ) : ℂ))
def matrixDef_400 (y : artinGaloisDef_1040 (g + r) → ℚ) : artinGaloisDef_1040 g → ℚ := fun i => y (matrix_linear_eq_lem_9940 g r (.inl i))
def matrix_det_ne_zero_of_lin_indep_lem_4 (y : artinGaloisDef_1040 (g + r) → ℚ) : Fin r → ℚ := fun j => y (.inl (Fin.natAdd g j))
def complexAnalyticDef_6 (y : artinGaloisDef_1040 (g + r) → ℚ) : Fin r → ℚ := fun j => -y (.inr (Fin.natAdd g j))

theorem sum_eq_lem_1046 {κ : Type} [Fintype κ] (u v : κ → ℝ) : ((u ⬝ᵥ v : ℝ) : ℂ) = sumDef u ⬝ᵥ sumDef v := by simp [dotProduct, sumDef]

theorem matrix_eq_lem_2888 {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℝ) (v : κ → ℝ) : sumDef (A *ᵥ v) = matrixMatrixDef_14 A *ᵥ sumDef v := by
  ext i; simp [mulVec, dotProduct, sumDef, matrixMatrixDef_14]

theorem sum_eq_of_matrix_lem_212 {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℚ) (v : κ → ℚ) : matrix_linear_eq_lem_11738 (A *ᵥ v) = submoduleMatrixMatrixDef_2 A *ᵥ matrix_linear_eq_lem_11738 v := by
  ext i; simp [mulVec, dotProduct, matrix_linear_eq_lem_11738, submoduleMatrixMatrixDef_2]

theorem sum_eq_lem_480 (T : ArtinGaloisNs1088 (g + r)) (y : artinGaloisDef_1040 (g + r) → ℚ) : matrix_linear_ne_zero_lem_22 T y = ∑' n, matrixLinearDef_1064 T y n := by
  refine tsum_congr fun n => ?_
  have hu : (fun j => Fin.addCases (motive := fun _ => ℂ) (fun i => (n i : ℂ)) (fun _ => 0) j + -(y (.inr j) : ℂ)) =
      sumDef (sumDef_606 y n) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [sumDef, sumDef_606, sub_eq_add_neg]
  have ha : (fun j => -(y (.inr j) : ℂ)) = -sumDef (matrix_linear_eq_lem_11738 (y ∘ .inr)) := by funext j; simp [sumDef, matrix_linear_eq_lem_11738]
  have hb : (fun j => (y (.inl j) : ℂ)) = sumDef (matrix_linear_eq_lem_11738 (y ∘ .inl)) := by funext j; simp [sumDef, matrix_linear_eq_lem_11738]
  simp only []
  rw [hu, ha, hb, matrixLinearDef_1064, ofReal_add, ofReal_div, sum_eq_lem_1046, sum_eq_lem_1046, neg_dotProduct]
  congr 1
  push_cast; ring

theorem matrix_linear_eq_lem_2326 {R : Type} [CommRing R] (u v : Fin (g + r) → R) :
    u ⬝ᵥ v = (u ∘ Fin.castAdd r) ⬝ᵥ (v ∘ Fin.castAdd r) + (u ∘ Fin.natAdd g) ⬝ᵥ (v ∘ Fin.natAdd g) :=
  Fin.sum_univ_add _

theorem matrix_linear_eq_lem_7240 {T : ArtinGaloisNs1088 (g + r)} (hT : T.IsSymm) (y : artinGaloisDef_1040 (g + r) → ℚ) (n : Fin g → ℤ) :
    matrixLinearDef_1064 T y n = coreArithmeticDef_2226 (tau_2 T) (matrix_linear_eq_lem_11738 (matrixDef_400 y)) (submoduleDef_176 T *ᵥ sumDef (matrix_linear_eq_lem_11738 (complexAnalyticDef_6 y))) n *
      ex (sumDef (matrix_linear_eq_lem_11738 (complexAnalyticDef_6 y)) ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ sumDef (matrix_linear_eq_lem_11738 (complexAnalyticDef_6 y)) + sumDef (matrix_linear_eq_lem_11738 (matrix_det_ne_zero_of_lin_indep_lem_4 y))) / 2) := by
  have e1 : sumDef (sumDef_606 y n) ∘ Fin.castAdd r = torusFourierDef n - IsCoreArithmeticLePred4 (matrix_linear_eq_lem_11738 (matrixDef_400 y)) := by
    funext i; simp only [sumDef, sumDef_606, Function.comp, Fin.addCases_left, ofReal_sub, ofReal_intCast]; rfl
  have e2 : sumDef (sumDef_606 y n) ∘ Fin.natAdd g = sumDef (matrix_linear_eq_lem_11738 (complexAnalyticDef_6 y)) := by funext i; simp [sumDef, sumDef_606, matrix_linear_eq_lem_11738, complexAnalyticDef_6]
  have matrix_linear_eq_lem_9940 : sumDef (matrix_linear_eq_lem_11738 (y ∘ .inr)) ∘ Fin.natAdd g = -sumDef (matrix_linear_eq_lem_11738 (complexAnalyticDef_6 y)) := by funext i; simp [sumDef, matrix_linear_eq_lem_11738, complexAnalyticDef_6]
  have matrix_linear_eq_lem_662 : ∀ u : Fin (g + r) → ℂ, (T *ᵥ u) ∘ Fin.castAdd r =
      tau_2 T *ᵥ (u ∘ Fin.castAdd r) + submoduleDef_176 T *ᵥ (u ∘ Fin.natAdd g) := fun u => funext fun i => matrix_linear_eq_lem_2326 _ _
  have matrix_linear_eq_lem_8308 : ∀ u : Fin (g + r) → ℂ, (T *ᵥ u) ∘ Fin.natAdd g = (submoduleDef_176 T)ᵀ *ᵥ (u ∘ Fin.castAdd r) +
      T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ (u ∘ Fin.natAdd g) := fun u => funext fun i => by
    refine (matrix_linear_eq_lem_2326 _ _).trans (congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_))
    exact congrArg (· * _) (hT.apply _ _)
  rw [matrixLinearDef_1064, coreArithmeticDef_2226, ← artin_galois_eq_lem_10166, ofReal_add, ofReal_div, sum_eq_lem_1046, sum_eq_lem_1046, matrix_linear_eq_lem_2326, matrix_linear_eq_lem_2326 (sumDef (sumDef_606 y n)),
    matrix_linear_eq_lem_2326 (sumDef (matrix_linear_eq_lem_11738 (y ∘ .inr))), matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, e1, e2, matrix_linear_eq_lem_9940,
    show sumDef (matrix_linear_eq_lem_11738 (y ∘ .inl)) ∘ Fin.castAdd r = coreArithmeticDef_42 (matrix_linear_eq_lem_11738 (matrixDef_400 y)) from rfl,
    show sumDef (matrix_linear_eq_lem_11738 (y ∘ .inr)) ∘ Fin.castAdd r = IsCoreArithmeticLePred4 (matrix_linear_eq_lem_11738 (matrixDef_400 y)) from rfl,
    show sumDef (matrix_linear_eq_lem_11738 (y ∘ .inl)) ∘ Fin.natAdd g = sumDef (matrix_linear_eq_lem_11738 (matrix_det_ne_zero_of_lin_indep_lem_4 y)) from rfl]
  generalize torusFourierDef n - IsCoreArithmeticLePred4 (matrix_linear_eq_lem_11738 (matrixDef_400 y)) = u
  generalize sumDef (matrix_linear_eq_lem_11738 (complexAnalyticDef_6 y)) = m
  congr 1
  have h : m ⬝ᵥ (submoduleDef_176 T)ᵀ *ᵥ u = u ⬝ᵥ submoduleDef_176 T *ᵥ m := by rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
  simp only [dotProduct_add, neg_dotProduct, h]
  push_cast; ring

theorem norm_eq_lem_258 {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (y : artinGaloisDef_1040 (g + r) → ℚ) :
    Summable fun n => ‖matrixLinearDef_1064 T y n‖ := by
  have e : ∀ (x : artinGaloisDef_1040 g → ℝ) z n, coreArithmeticDef_2226 (tau_2 T) x z n =
      CoreArithmeticNs4000.term (tau_2 T) (Sum.elim (coreArithmeticDef_42 x + z) (IsCoreArithmeticLePred4 x)) n * ex (-(IsCoreArithmeticLePred4 x ⬝ᵥ z) / 2) := fun x z n => by
    show _ = ex ((torusFourierDef n - IsCoreArithmeticLePred4 x) ⬝ᵥ tau_2 T *ᵥ (torusFourierDef n - IsCoreArithmeticLePred4 x) / 2 + (torusFourierDef n - IsCoreArithmeticLePred4 x) ⬝ᵥ (coreArithmeticDef_42 x + z) +
      IsCoreArithmeticLePred4 x ⬝ᵥ (coreArithmeticDef_42 x + z) / 2) * _
    rw [coreArithmeticDef_2226, ← artin_galois_eq_lem_10166, dotProduct_add (IsCoreArithmeticLePred4 x)]
    congr 1; ring
  simp only [matrix_linear_eq_lem_7240 hT.1, e, norm_mul]
  exact ((CoreArithmeticNs4000.diff_norm_eq_lem_6 hT.2 _).mul_right _).mul_right _

theorem det_eq_lem_350 {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (m : Fin r → ℝ) : mvpolyPolyDef_626 (tau_2 T) (polynomial_rings_eq_lem_2610 T *ᵥ m) = submoduleDef_176 T *ᵥ sumDef m := by
  have hu : IsUnit ((tau_2 T).map im).det := hT.2.2.det_pos.ne'.isUnit
  refine funext fun j => Complex.ext ((congrFun (core_arithmetic_eq_lem_13064 _ _) j).trans ?_) ((congrFun (core_arithmetic_eq_lem_3322 _ _) j).trans ?_)
  · show ((((submoduleDef_176 T).map re - (tau_2 T).map re * (((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im)) *ᵥ m) -
      (tau_2 T).map re *ᵥ ((-(((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im)) *ᵥ m)) j = _
    rw [mulVec_mulVec, ← sub_mulVec, Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel]
    simp [mulVec, dotProduct, re_sum, sumDef]
  · show (-((tau_2 T).map im *ᵥ ((-(((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im)) *ᵥ m))) j = _
    rw [mulVec_mulVec, Matrix.mul_neg, neg_mulVec, neg_neg, mul_nonsing_inv_cancel_left _ _ hu]
    simp [mulVec, dotProduct, im_sum, sumDef]

theorem matrix_linear_eq_lem_13050 {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (y : artinGaloisDef_1040 (g + r) → ℚ) :
    matrix_linear_ne_zero_lem_22 T y = core_arithmetic_le_lem_36 (tau_2 T) (matrix_linear_eq_lem_11738 (matrixDef_400 y)) (polynomial_rings_eq_lem_2610 T *ᵥ matrix_linear_eq_lem_11738 (complexAnalyticDef_6 y)) *
      ex (sumDef (matrix_linear_eq_lem_11738 (complexAnalyticDef_6 y)) ⬝ᵥ (matrixLinearDef_1370 T *ᵥ sumDef (matrix_linear_eq_lem_11738 (complexAnalyticDef_6 y)) + sumDef (matrix_linear_eq_lem_11738 (matrix_det_ne_zero_of_lin_indep_lem_4 y))) / 2) := by
  rw [sum_eq_lem_480, tsum_congr (matrix_linear_eq_lem_7240 hT.1 y), tsum_mul_right, convex_measure_eq_lem_46 (τ := tau_2 T) hT.2.1, det_eq_lem_350 hT, mul_comm (ex _), mul_assoc,
    ← artin_galois_eq_lem_10166, show IsCoreArithmeticLePred4 (polynomial_rings_eq_lem_2610 T *ᵥ matrix_linear_eq_lem_11738 (complexAnalyticDef_6 y)) = sumDef ((polynomial_rings_eq_lem_2610 T).toRows₂ *ᵥ matrix_linear_eq_lem_11738 (complexAnalyticDef_6 y)) from rfl, matrix_eq_lem_2888, matrixLinearDef_1370]
  generalize sumDef (matrix_linear_eq_lem_11738 (complexAnalyticDef_6 y)) = m
  generalize matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T).toRows₂ = V
  have h1 : m ⬝ᵥ (Vᵀ * submoduleDef_176 T) *ᵥ m = V *ᵥ m ⬝ᵥ submoduleDef_176 T *ᵥ m := by rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h2 : m ⬝ᵥ ((submoduleDef_176 T)ᵀ * V) *ᵥ m = V *ᵥ m ⬝ᵥ submoduleDef_176 T *ᵥ m := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  refine congrArg (witt_subspace_prop_lem_328 _ _ _ * ex ·) ?_
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, h1, h2, smul_eq_mul]
  ring

theorem matrix_eq_lem_646 (hA : MatrixLinearNs1428.HasSumDerivExpStruct) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (y : artinGaloisDef_1040 (g + r) → ℚ) :
    AnalyticAt ℂ (fun T' : Fin (g + r) → Fin (g + r) → ℂ => matrix_linear_ne_zero_lem_22 (Matrix.of T') y) T := by
  obtain ⟨lam, hl, hY⟩ := CoreArithmeticNs4000.sum_le_of_matrix_lem_58 hT.2.2
  let ℓ : (Fin g → ℤ) → (Fin (g + r) → Fin (g + r) → ℂ) →L[ℂ] ℂ := fun n => LinearMap.toContinuousLinearMap
    { toFun := fun T' => Real.pi * I * (sumDef (sumDef_606 y n) ⬝ᵥ Matrix.of T' *ᵥ sumDef (sumDef_606 y n))
      map_add' := fun A B => by rw [← Matrix.of_add_of, add_mulVec, dotProduct_add, mul_add]
      map_smul' := fun s A => by rw [← Matrix.smul_of, smul_mulVec, dotProduct_smul]; simp; ring }
  have hℓ : ∀ n T', ℓ n T' = Real.pi * I * (sumDef (sumDef_606 y n) ⬝ᵥ Matrix.of T' *ᵥ sumDef (sumDef_606 y n)) := fun _ _ => rfl
  let c : (Fin g → ℤ) → ℂ := fun n => ex ((sumDef_606 y n ⬝ᵥ matrix_linear_eq_lem_11738 (y ∘ .inl) + matrix_linear_eq_lem_11738 (y ∘ .inr) ⬝ᵥ matrix_linear_eq_lem_11738 (y ∘ .inl) / 2 : ℝ) : ℂ)
  have e : ∀ T' n, matrixLinearDef_1064 (Matrix.of T') y n = c n * exp (ℓ n T') := fun T' n => by
    rw [matrixLinearDef_1064, artin_galois_eq_lem_10166, mul_comm, hℓ]
    congr 1
    rw [ex]; congr 1; ring
  have hn : ∀ n, ‖ℓ n‖ ≤ Real.pi * ((g + r + 1 : ℕ) * (sumDef_606 y n ⬝ᵥ sumDef_606 y n)) := fun n => by
    have h0 : 0 ≤ sumDef_606 y n ⬝ᵥ sumDef_606 y n := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
    rw [hℓ, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    have h1 : ‖sumDef (sumDef_606 y n) ⬝ᵥ Matrix.of A *ᵥ sumDef (sumDef_606 y n)‖ ≤ (∑ a, |sumDef_606 y n a|) ^ 2 * ‖A‖ := by
      rw [sq, mul_assoc, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, sumDef, Complex.norm_real, Real.norm_eq_abs, Finset.sum_mul, mulVec, dotProduct]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (abs_nonneg _)
      rw [norm_mul, sumDef, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (A a) b).trans (norm_le_pi_norm A a)) (abs_nonneg _)
    refine h1.trans (mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq.trans ?_) (norm_nonneg _))
    simp only [sq_abs, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (by exact_mod_cast Nat.le_succ _) (le_of_eq (Finset.sum_congr rfl fun _ _ => sq _))
      (by positivity) (by positivity)
  have hT₁ : T - (I * (lam / 2 : ℝ)) • (1 : ArtinGaloisNs1088 (g + r)) ∈ absDef_574 g r := by
    have hs : (T - (I * (lam / 2 : ℝ)) • (1 : ArtinGaloisNs1088 (g + r))).IsSymm := hT.1.sub (isSymm_one.smul _)
    have e1 : ((T - (I * (lam / 2 : ℝ)) • (1 : ArtinGaloisNs1088 (g + r))).submatrix (Fin.castAdd r) (Fin.castAdd r)).map im =
        (T.submatrix (Fin.castAdd r) (Fin.castAdd r)).map im - (lam / 2) • 1 := by
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.one_apply]
    refine ⟨hs, hs.submatrix _, ?_⟩
    rw [e1]
    refine PosDef.of_dotProduct_mulVec_pos (hT.2.2.isHermitian.sub (isHermitian_one.smul (IsSelfAdjoint.all _)))
      fun x hx => ?_
    have h1 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      fun h => hx (dotProduct_self_eq_zero.1 h.symm)
    have h2 := hY x
    rw [show ∑ i, x i ^ 2 = x ⬝ᵥ x from Finset.sum_congr rfl fun _ _ => sq _] at h2
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    nlinarith
  simp only [sum_eq_lem_480, e]
  refine (hA _ _ c ℓ T (lam / 2 / (g + r + 1 : ℕ)) (by positivity)
    (Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (norm_eq_lem_258 hT₁ y))).1
  rw [show matrixLinearDef_1064 (T - (I * (lam / 2 : ℝ)) • (1 : ArtinGaloisNs1088 (g + r))) y n = _ from e _ n, norm_mul, norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have e2 : ℓ n (T - (I * (lam / 2 : ℝ)) • (1 : ArtinGaloisNs1088 (g + r))) =
      ℓ n T + ((Real.pi * (lam / 2 * (sumDef_606 y n ⬝ᵥ sumDef_606 y n)) : ℝ) : ℂ) := by
    show Real.pi * I * (sumDef (sumDef_606 y n) ⬝ᵥ (T - (I * (lam / 2 : ℝ)) • (1 : ArtinGaloisNs1088 (g + r))) *ᵥ sumDef (sumDef_606 y n)) =
      Real.pi * I * (sumDef (sumDef_606 y n) ⬝ᵥ T *ᵥ sumDef (sumDef_606 y n)) + _
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, ← sum_eq_lem_1046, smul_eq_mul]
    generalize sumDef_606 y n ⬝ᵥ sumDef_606 y n = w
    push_cast
    linear_combination (-(Real.pi : ℂ) * (lam / 2) * w) * I_mul_I
  refine le_trans ?_ (congrArg re e2).ge
  rw [add_re, ofReal_re]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hn n) (by positivity)).trans (le_of_eq ?_))
  field_simp

end OptimalSubvarieties.B
