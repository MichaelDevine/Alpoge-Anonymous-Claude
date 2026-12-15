import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs2568ModuleUnit

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix

section h_step_hyp_28912
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K]

theorem matrix_linear_iff_lem_282 {h y : IsPolynomialRingsEqPred490 n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y :=
  Module.End.mem_eigenspace_iff

theorem matrix_linear_mem_lem_2702 {h y z : IsPolynomialRingsEqPred490 n K} {i j : ℤ} (hy : y ∈ wt L h i) (hz : z ∈ wt L h j) :
    ad L K z *ᵥ y ∈ wt L h (j + i) := by
  rw [matrix_linear_iff_lem_282] at hy hz ⊢
  rw [PureShimura.L.matrix_linear_eq_lem_128, hz, hy, PureShimura.L.matrix_linear_eq_zero_lem_1314, Matrix.smul_mulVec, Matrix.mulVec_smul, Int.cast_add, add_smul]

theorem matrix_linear_eq_zero_lem_1082 {h y : IsPolynomialRingsEqPred490 n K} {c : ℕ} {i : ℤ} (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 L c h) (hi : i ∉ Set.Icc (-c : ℤ) c)
    (hy : y ∈ wt L h i) : y = 0 := by
  have hd : Disjoint (wt L h i) (⨆ j ∈ Set.Icc (-c : ℤ) c, wt L h j) := by
    have hle : (⨆ j ∈ Set.Icc (-c : ℤ) c, wt L h j) ≤
        ⨆ μ ∈ {μ : K | μ ≠ (i : K)}, Module.End.eigenspace (ad L K h).mulVecLin μ := by
      refine iSup₂_le fun j hj => ?_
      have coeff_ne_zero_of_val_lem : (j : K) ≠ (i : K) := fun e => hi ((Int.cast_injective e) ▸ hj)
      exact le_iSup₂_of_le (f := fun μ (_ : μ ∈ {μ : K | μ ≠ (i : K)}) =>
        Module.End.eigenspace (ad L K h).mulVecLin μ) (j : K) coeff_ne_zero_of_val_lem le_rfl
    exact ((Module.End.eigenspaces_iSupIndep _).disjoint_biSup (x := (i : K))
      (y := {μ : K | μ ≠ (i : K)}) (by simp)).mono_right hle
  have hb : wt L h i = ⊥ := by
    have := hd
    unfold MatrixLinearNs2588 at IsConvexMeasureExistsPred82
    rw [IsConvexMeasureExistsPred82, disjoint_top] at this
    exact this
  rw [hb] at hy
  exact (Submodule.mem_bot K).1 hy

theorem matrix_linear_eq_lem_7420 {h : IsPolynomialRingsEqPred490 n K} {c : ℕ} (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 L c h) {A B : CoreArithmeticNs1920 n K}
    (hAB : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B := by
  have hk : ⊤ ≤ LinearMap.ker (A.mulVecLin - B.mulVecLin) := by
    unfold MatrixLinearNs2588 at IsConvexMeasureExistsPred82
    rw [← IsConvexMeasureExistsPred82]
    exact iSup₂_le fun i hi y hy => by simp [sub_eq_zero, hAB i hi y hy]
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  have := hk (Submodule.mem_top (x := v))
  simpa [sub_eq_zero] using this

def matrixLinearDef_230 (A : CoreArithmeticNs1920 n K) (c : K) : CoreArithmeticNs1920 n K := 1 + c • A + (2⁻¹ : K) • (c • A) ^ 2

theorem matrix_linear_eq_lem_10764 (A : CoreArithmeticNs1920 n K) (c : K) (v : IsPolynomialRingsEqPred490 n K) :
    matrixLinearDef_230 A c *ᵥ v = v + c • (A *ᵥ v) + (2⁻¹ * c ^ 2) • (A *ᵥ A *ᵥ v) := by
  rw [matrixLinearDef_230, smul_pow, add_mulVec, add_mulVec, one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, pow_two A, ← mulVec_mulVec, smul_smul]

theorem matrix_linear_eq_zero_lem_864 {A : CoreArithmeticNs1920 n K} (h3 : A ^ 3 = 0) (c : K) : IsNilpotent.exp (c • A) = matrixLinearDef_230 A c := by
  have h_eq_hyp_9622 : (c • A) ^ 3 = 0 := by rw [smul_pow, h3, smul_zero]
  have hq : ∀ M : CoreArithmeticNs1920 n K, (2⁻¹ : ℚ) • M = (2⁻¹ : K) • M := fun M => by
    ext i j; simp [Rat.smul_def]
  rw [IsNilpotent.exp_eq_sum h_eq_hyp_9622, matrixLinearDef_230]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul, hq]

theorem matrix_linear_eq_zero_lem_414 {A : CoreArithmeticNs1920 n K} {u : IsPolynomialRingsEqPred490 n K} (h : A *ᵥ u = 0) (c : K) : matrixLinearDef_230 A c *ᵥ u = u := by
  rw [matrix_linear_eq_lem_10764, h, mulVec_zero, smul_zero, smul_zero, add_zero, add_zero]

theorem matrix_linear_eq_lem_12864 {A Q : CoreArithmeticNs1920 n K} (h : A * Q = 0) (c : K) : matrixLinearDef_230 A c * Q = Q := by
  simp only [matrixLinearDef_230, add_mul, one_mul, smul_mul_assoc, smul_pow, pow_two, mul_assoc, h, mul_zero, smul_zero,
    add_zero]

theorem matrix_linear_eq_zero_lem_1594 {P A : CoreArithmeticNs1920 n K} (h : Commute P A) (c : K) : Commute P (matrixLinearDef_230 A c) := by
  unfold matrixLinearDef_230
  exact ((Commute.one_right _).add_right (h.smul_right c)).add_right (((h.smul_right c).pow_right 2).smul_right _)

section str
variable {X Y : CoreArithmeticNs1920 n K} {u0 u1 core_arithmetic_eq_lem_20322 : IsPolynomialRingsEqPred490 n K}

theorem matrix_linear_eq_lem_13922 (h0 : X *ᵥ u0 = 0) (h1 : X *ᵥ u1 = (2 : K) • u0) (h2 : X *ᵥ core_arithmetic_eq_lem_20322 = (2 : K) • u1) (c a b d : K) :
    matrixLinearDef_230 X c *ᵥ (a • u0 + b • u1 + d • core_arithmetic_eq_lem_20322) = (a + 2 * c * b + 2 * c ^ 2 * d) • u0 + (b + 2 * c * d) • u1 + d • core_arithmetic_eq_lem_20322 := by
  rw [matrix_linear_eq_lem_10764]
  simp only [mulVec_add, mulVec_smul, h0, h1, h2, smul_zero, zero_add, add_zero]
  module

theorem matrix_linear_eq_lem_10330 (h0 : Y *ᵥ u0 = u1) (h1 : Y *ᵥ u1 = core_arithmetic_eq_lem_20322) (h2 : Y *ᵥ core_arithmetic_eq_lem_20322 = 0) (c a b d : K) :
    matrixLinearDef_230 Y c *ᵥ (a • u0 + b • u1 + d • core_arithmetic_eq_lem_20322) = a • u0 + (b + c * a) • u1 + (d + c * b + 2⁻¹ * c ^ 2 * a) • core_arithmetic_eq_lem_20322 := by
  rw [matrix_linear_eq_lem_10764]
  simp only [mulVec_add, mulVec_smul, h0, h1, h2, smul_zero, zero_add, add_zero]
  module

theorem matrix_linear_eq_lem_7746 (h0 : X *ᵥ u0 = 0) (h1 : X *ᵥ u1 = u0) (c a b : K) :
    matrixLinearDef_230 X c *ᵥ (a • u0 + b • u1) = (a + c * b) • u0 + b • u1 := by
  rw [matrix_linear_eq_lem_10764]
  simp only [mulVec_add, mulVec_smul, h0, h1, smul_zero, zero_add, add_zero]
  module

theorem matrix_linear_eq_lem_2938 (h0 : Y *ᵥ u0 = u1) (h1 : Y *ᵥ u1 = 0) (c a b : K) :
    matrixLinearDef_230 Y c *ᵥ (a • u0 + b • u1) = a • u0 + (b + c * a) • u1 := by
  rw [matrix_linear_eq_lem_10764]
  simp only [mulVec_add, mulVec_smul, h0, h1, smul_zero, zero_add, add_zero]
  module

def matrixLinearDef_1096 (X Y : CoreArithmeticNs1920 n K) (μ : K) : CoreArithmeticNs1920 n K :=
  matrixLinearDef_230 X μ * matrixLinearDef_230 Y (-μ⁻¹) * matrixLinearDef_230 X μ * matrixLinearDef_230 X (-1) * matrixLinearDef_230 Y 1 * matrixLinearDef_230 X (-1)

theorem matrix_linear_eq_lem_12116 (h_step_hyp_61424 : X *ᵥ u0 = 0) (hX1 : X *ᵥ u1 = (2 : K) • u0) (hX2 : X *ᵥ core_arithmetic_eq_lem_20322 = (2 : K) • u1)
    (h_mem_hyp_2608 : Y *ᵥ u0 = u1) (h_le_hyp_11368 : Y *ᵥ u1 = core_arithmetic_eq_lem_20322) (h_mem_hyp_2592 : Y *ᵥ core_arithmetic_eq_lem_20322 = 0) {μ : K} (hμ : μ ≠ 0) (a b d : K) :
    matrixLinearDef_1096 X Y μ *ᵥ (a • u0 + b • u1 + d • core_arithmetic_eq_lem_20322) = (μ ^ 2 * a) • u0 + b • u1 + (μ⁻¹ ^ 2 * d) • core_arithmetic_eq_lem_20322 := by
  simp only [matrixLinearDef_1096, ← mulVec_mulVec, matrix_linear_eq_lem_13922 h_step_hyp_61424 hX1 hX2, matrix_linear_eq_lem_10330 h_mem_hyp_2608 h_le_hyp_11368 h_mem_hyp_2592]
  match_scalars <;> field_simp <;> ring

theorem matrix_linear_eq_lem_8082 (h_step_hyp_61424 : X *ᵥ u0 = 0) (hX1 : X *ᵥ u1 = u0) (h_mem_hyp_2608 : Y *ᵥ u0 = u1) (h_le_hyp_11368 : Y *ᵥ u1 = 0)
    {μ : K} (hμ : μ ≠ 0) (a b : K) :
    matrixLinearDef_1096 X Y μ *ᵥ (a • u0 + b • u1) = (μ * a) • u0 + (μ⁻¹ * b) • u1 := by
  simp only [matrixLinearDef_1096, ← mulVec_mulVec, matrix_linear_eq_lem_7746 h_step_hyp_61424 hX1, matrix_linear_eq_lem_2938 h_mem_hyp_2608 h_le_hyp_11368]
  match_scalars <;> field_simp <;> ring

theorem matrix_linear_mem_lem_2794 {u : IsPolynomialRingsEqPred490 n K} (hX : X *ᵥ u = 0) (hY : Y *ᵥ u = 0) (μ : K) : matrixLinearDef_1096 X Y μ *ᵥ u = u := by
  simp only [matrixLinearDef_1096, ← mulVec_mulVec, matrix_linear_eq_zero_lem_414 hX, matrix_linear_eq_zero_lem_414 hY]
end str

section det_eq_lem_342
variable {x E F : IsPolynomialRingsEqPred490 n K} (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 L 2 x) (hE : E ∈ wt L x 2) (hF : F ∈ wt L x (-2))
  (hEF : ad L K E *ᵥ F = x)

include hEF in
theorem matrix_linear_eq_lem_9958 (v : IsPolynomialRingsEqPred490 n K) :
    ad L K E *ᵥ ad L K F *ᵥ v = ad L K F *ᵥ ad L K E *ᵥ v + ad L K x *ᵥ v := by
  rw [PureShimura.L.matrix_linear_eq_lem_128, hEF, add_comm]

include IsConvexMeasureExistsPred82 in
theorem matrix_linear_eq_zero_lem_286 {y : IsPolynomialRingsEqPred490 n K} {i : ℤ} (hi : 2 < i ∨ i < -2) (hy : y ∈ wt L x i) : y = 0 :=
  matrix_linear_eq_zero_lem_1082 IsConvexMeasureExistsPred82 (fun h => by obtain ⟨h1, h2⟩ := h; push_cast at h1 h2; omega) hy

include IsConvexMeasureExistsPred82 hE in
theorem matrix_linear_eq_zero_lem_1092 : ad L K E ^ 3 = 0 := matrix_linear_eq_lem_7420 IsConvexMeasureExistsPred82 fun i hi y hy => by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h1
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
  exact matrix_linear_eq_zero_lem_286 IsConvexMeasureExistsPred82 (i := 2 + (2 + (2 + i))) (by omega) (matrix_linear_mem_lem_2702 (matrix_linear_mem_lem_2702 (matrix_linear_mem_lem_2702 hy hE) hE) hE)

include IsConvexMeasureExistsPred82 hF in
theorem matrix_linear_eq_zero_lem_1460 : ad L K F ^ 3 = 0 := matrix_linear_eq_lem_7420 IsConvexMeasureExistsPred82 fun i hi y hy => by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h2
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
  exact matrix_linear_eq_zero_lem_286 IsConvexMeasureExistsPred82 (i := -2 + (-2 + (-2 + i))) (by omega) (matrix_linear_mem_lem_2702 (matrix_linear_mem_lem_2702 (matrix_linear_mem_lem_2702 hy hF) hF) hF)

include IsConvexMeasureExistsPred82 hE hF hEF in
theorem matrix_linear_eq_zero_lem_290 {u : IsPolynomialRingsEqPred490 n K} (hu : u ∈ wt L x 2) : ad L K E *ᵥ u = 0 ∧ ad L K E *ᵥ ad L K F *ᵥ u = (2 : K) • u ∧
    ad L K E *ᵥ ad L K F *ᵥ ad L K F *ᵥ u = (2 : K) • ad L K F *ᵥ u ∧ ad L K F *ᵥ ad L K F *ᵥ ad L K F *ᵥ u = 0 := by
  have a : ad L K E *ᵥ u = 0 := matrix_linear_eq_zero_lem_286 IsConvexMeasureExistsPred82 (i := 2 + 2) (by norm_num) (matrix_linear_mem_lem_2702 hu hE)
  have b : ad L K E *ᵥ ad L K F *ᵥ u = (2 : K) • u := by
    rw [matrix_linear_eq_lem_9958 hEF, a, mulVec_zero, zero_add, matrix_linear_iff_lem_282.1 hu]; norm_num
  refine ⟨a, b, ?_, matrix_linear_eq_zero_lem_286 IsConvexMeasureExistsPred82 (i := -2 + (-2 + (-2 + 2))) (by norm_num)
    (matrix_linear_mem_lem_2702 (matrix_linear_mem_lem_2702 (matrix_linear_mem_lem_2702 hu hF) hF) hF)⟩
  rw [matrix_linear_eq_lem_9958 hEF, b, mulVec_smul, matrix_linear_iff_lem_282.1 (matrix_linear_mem_lem_2702 hu hF)]; norm_num

include IsConvexMeasureExistsPred82 hE hF hEF in
theorem matrix_linear_eq_zero_lem_76 {u : IsPolynomialRingsEqPred490 n K} (hu : u ∈ wt L x 1) : ad L K E *ᵥ u = 0 ∧ ad L K E *ᵥ ad L K F *ᵥ u = u ∧
    ad L K F *ᵥ ad L K F *ᵥ u = 0 := by
  have a : ad L K E *ᵥ u = 0 := matrix_linear_eq_zero_lem_286 IsConvexMeasureExistsPred82 (i := 2 + 1) (by norm_num) (matrix_linear_mem_lem_2702 hu hE)
  refine ⟨a, ?_, matrix_linear_eq_zero_lem_286 IsConvexMeasureExistsPred82 (i := -2 + (-2 + 1)) (by norm_num) (matrix_linear_mem_lem_2702 (matrix_linear_mem_lem_2702 hu hF) hF)⟩
  rw [matrix_linear_eq_lem_9958 hEF, a, mulVec_zero, zero_add, matrix_linear_iff_lem_282.1 hu, Int.cast_one, one_smul]

include IsConvexMeasureExistsPred82 hF hEF in
theorem matrix_linear_eq_zero_lem_1188 {z : IsPolynomialRingsEqPred490 n K} (hz : z ∈ wt L x (-2)) (h_eq_hyp_8498 : ad L K E *ᵥ z = 0) : z = 0 := by
  have h0 : ad L K F *ᵥ z = 0 := matrix_linear_eq_zero_lem_286 IsConvexMeasureExistsPred82 (i := -2 + -2) (by norm_num) (matrix_linear_mem_lem_2702 hz hF)
  have h := matrix_linear_eq_lem_9958 hEF z
  rw [h0, mulVec_zero, h_eq_hyp_8498, mulVec_zero, zero_add, matrix_linear_iff_lem_282.1 hz] at h
  have h' := h.symm
  rw [smul_eq_zero] at h'
  exact h'.resolve_left (by norm_num)

include IsConvexMeasureExistsPred82 hE hF hEF in
theorem matrix_linear_eq_lem_11416 {μ : K} (hμ : μ ≠ 0) {i : ℤ} (hi : i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ)) {y : IsPolynomialRingsEqPred490 n K}
    (hy : y ∈ wt L x i) : matrixLinearDef_1096 (ad L K E) (ad L K F) μ *ᵥ y = μ ^ i • y := by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h1 h2
  interval_cases i
  ·
    have h_lt_hyp_644 : ad L K F *ᵥ y = 0 := matrix_linear_eq_zero_lem_286 IsConvexMeasureExistsPred82 (i := -2 + -2) (by norm_num) (matrix_linear_mem_lem_2702 hy hF)
    have e1 : ad L K F *ᵥ ad L K E *ᵥ y = (2 : K) • y := by
      have h := matrix_linear_eq_lem_9958 hEF y
      rw [h_lt_hyp_644, mulVec_zero, matrix_linear_iff_lem_282.1 hy] at h
      have h3 := h.symm
      simp only [Int.cast_neg, Int.cast_ofNat, neg_smul, add_neg_eq_zero] at h3
      exact h3
    have hw : ad L K E *ᵥ y ∈ wt L x 0 := by simpa using matrix_linear_mem_lem_2702 hy hE
    have e2 : ad L K F *ᵥ ad L K E *ᵥ ad L K E *ᵥ y = (2 : K) • ad L K E *ᵥ y := by
      have h := matrix_linear_eq_lem_9958 hEF (ad L K E *ᵥ y)
      rw [e1, matrix_linear_iff_lem_282.1 hw, Int.cast_zero, zero_smul, add_zero, mulVec_smul] at h
      exact h.symm
    obtain ⟨u, hu⟩ : ∃ u, u = (4⁻¹ : K) • ad L K E *ᵥ ad L K E *ᵥ y := ⟨_, rfl⟩
    have hu2 : u ∈ wt L x 2 := by
      rw [hu]; exact Submodule.smul_mem _ _ (by simpa using matrix_linear_mem_lem_2702 (matrix_linear_mem_lem_2702 hy hE) hE)
    have h_step_hyp_306 : ad L K F *ᵥ ad L K F *ᵥ u = y := by
      rw [hu, mulVec_smul, mulVec_smul, e2, mulVec_smul, e1, smul_smul, smul_smul]; norm_num
    obtain ⟨a, b, c, d⟩ := matrix_linear_eq_zero_lem_290 IsConvexMeasureExistsPred82 hE hF hEF hu2
    have := matrix_linear_eq_lem_12116 a b c rfl rfl d hμ 0 0 1
    simp only [zero_smul, zero_add, one_smul, mul_one, mul_zero, h_step_hyp_306] at this
    rw [this]; simp [_root_.zpow_neg, _root_.inv_pow]
  ·
    have h_lt_hyp_644 : ad L K F *ᵥ y = 0 := matrix_linear_eq_zero_lem_286 IsConvexMeasureExistsPred82 (i := -2 + -1) (by norm_num) (matrix_linear_mem_lem_2702 hy hF)
    have hu1 : ad L K E *ᵥ y ∈ wt L x 1 := by simpa using matrix_linear_mem_lem_2702 hy hE
    have h_step_hyp_306 : ad L K F *ᵥ ad L K E *ᵥ y = y := by
      have h := matrix_linear_eq_lem_9958 hEF y
      rw [h_lt_hyp_644, mulVec_zero, matrix_linear_iff_lem_282.1 hy] at h
      have h3 := h.symm
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, add_neg_eq_zero] at h3
      exact h3
    obtain ⟨a, b, c⟩ := matrix_linear_eq_zero_lem_76 IsConvexMeasureExistsPred82 hE hF hEF hu1
    have := matrix_linear_eq_lem_8082 a b rfl c hμ 0 1
    simp only [zero_smul, zero_add, one_smul, mul_one, mul_zero, h_step_hyp_306] at this
    rw [this, _root_.zpow_neg_one]
  ·
    have hu2 : (2⁻¹ : K) • ad L K E *ᵥ y ∈ wt L x 2 := Submodule.smul_mem _ _ (by simpa using matrix_linear_mem_lem_2702 hy hE)
    obtain ⟨u, hu⟩ : ∃ u, u = (2⁻¹ : K) • ad L K E *ᵥ y := ⟨_, rfl⟩
    rw [← hu] at hu2
    obtain ⟨a, b, c, d⟩ := matrix_linear_eq_zero_lem_290 IsConvexMeasureExistsPred82 hE hF hEF hu2
    obtain ⟨r, hr⟩ : ∃ r, r = y - ad L K F *ᵥ u := ⟨_, rfl⟩
    have hr0 : r ∈ wt L x 0 := by
      rw [hr]; exact sub_mem hy (by simpa using matrix_linear_mem_lem_2702 hu2 hF)
    have h_step_hyp_62182 : ad L K E *ᵥ r = 0 := by
      rw [hr, mulVec_sub, b, hu, smul_smul]; norm_num
    have h_step_hyp_59806 : ad L K F *ᵥ r = 0 := by
      refine matrix_linear_eq_zero_lem_1188 IsConvexMeasureExistsPred82 hF hEF (by simpa using matrix_linear_mem_lem_2702 hr0 hF) ?_
      rw [matrix_linear_eq_lem_9958 hEF, h_step_hyp_62182, mulVec_zero, matrix_linear_iff_lem_282.1 hr0, Int.cast_zero, zero_smul, add_zero]
    have h_step_hyp_37684 : y = ad L K F *ᵥ u + r := by rw [hr]; abel
    have := matrix_linear_eq_lem_12116 a b c rfl rfl d hμ 0 1 0
    simp only [zero_smul, zero_add, add_zero, one_smul, mul_zero] at this
    rw [h_step_hyp_37684, mulVec_add, this, matrix_linear_mem_lem_2794 h_step_hyp_62182 h_step_hyp_59806, _root_.zpow_zero, one_smul]
  ·
    obtain ⟨a, b, c⟩ := matrix_linear_eq_zero_lem_76 IsConvexMeasureExistsPred82 hE hF hEF hy
    have := matrix_linear_eq_lem_8082 a b rfl c hμ 1 0
    simp only [zero_smul, add_zero, one_smul, mul_one, mul_zero] at this
    rw [this, _root_.zpow_one]
  ·
    obtain ⟨a, b, c, d⟩ := matrix_linear_eq_zero_lem_290 IsConvexMeasureExistsPred82 hE hF hEF hy
    have := matrix_linear_eq_lem_12116 a b c rfl rfl d hμ 1 0 0
    simp only [zero_smul, add_zero, one_smul, mul_one, mul_zero] at this
    rw [this]; norm_num
end det_eq_lem_342

theorem matrix_linear_eq_lem_2266 {E : IsPolynomialRingsEqPred490 n K} {Z : CoreArithmeticNs1920 n K} (hz : Z ∈ cen L K) (h_abs_hyp_52 : Z *ᵥ E = E) :
    ad L K E * Z = ad L K E := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
  have h1 : ad L K E * Z = Z * ad L K E := (hz E).symm
  have h2 : ad L K E *ᵥ v = Z *ᵥ ad L K E *ᵥ v := by
    calc ad L K E *ᵥ v = -(ad L K v *ᵥ E) := PureShimura.L.matrix_eq_lem_1910 E v
      _ = -(ad L K v *ᵥ Z *ᵥ E) := by rw [h_abs_hyp_52]
      _ = -(Z *ᵥ ad L K v *ᵥ E) := by rw [mulVec_mulVec, ← hz v, ← mulVec_mulVec]
      _ = Z *ᵥ ad L K E *ᵥ v := by rw [PureShimura.L.matrix_eq_lem_1910 E v, mulVec_neg]
  rw [mulVec_mulVec, h1, ← mulVec_mulVec, ← h2]
end h_step_hyp_28912

theorem matrix_linear_eq_lem_6338 (core_arithmetic_exists_lem_338 : IsArtinGaloisExistsPred356) : IsArtinGaloisExistsPred396 := by
  intro c
  obtain ⟨C, hC⟩ := core_arithmetic_exists_lem_338 c
  refine ⟨0, fun _ _ => ⟨0, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB
  obtain ⟨h_det_hyp_70, -, hex⟩ := hC n L ℚ_[l] (polynomialRingsDef_1212 l) (l ^ β) d.ok.1
  have ty := d.ty.1
  obtain ⟨-, val_fld_1674, val_fld_2760, hEF, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, h_ideal_hyp_78, h_eq_hyp_198⟩ := ty.sum_prop_of_coeff_lem
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨μ, h_step_hyp_50600⟩ : ∃ μ : ℚ_[l], μ = (l : ℚ_[l]) ^ a := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by rw [h_step_hyp_50600]; exact pow_ne_zero _ hl
  have PolynomialRingsNs606 := matrix_linear_eq_zero_lem_1092 hZ2 val_fld_1674
  have PolynomialRingsNs2176 := matrix_linear_eq_zero_lem_1460 hZ2 val_fld_2760
  have mvpolyPolyDef_420 : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = matrixLinearDef_230 (ad L ℚ_[l] d.E) c ∧ WittSubspaceNs304 L (c • d.E) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.E)) := ⟨3, by rw [PureShimura.L.matrix_linear_eq_zero_lem_1314, smul_pow, PolynomialRingsNs606, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, PureShimura.L.matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_864 PolynomialRingsNs606], hg⟩
  have diffOnDiffProdDef : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = matrixLinearDef_230 (ad L ℚ_[l] d.F) c ∧ WittSubspaceNs304 L (c • d.F) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.F)) := ⟨3, by rw [PureShimura.L.matrix_linear_eq_zero_lem_1314, smul_pow, PolynomialRingsNs2176, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, PureShimura.L.matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_864 PolynomialRingsNs2176], hg⟩
  choose h_step_hyp_31630 h_step_hyp_12802 using mvpolyPolyDef_420
  choose h_step_hyp_27296 h_step_hyp_10740 using diffOnDiffProdDef
  have zmodDef_278 : ∀ c, (h_step_hyp_31630 c).1 = matrixLinearDef_230 (ad L ℚ_[l] d.E) c := fun c => (h_step_hyp_12802 c).1
  have zmodDef_286 : ∀ c, (h_step_hyp_27296 c).1 = matrixLinearDef_230 (ad L ℚ_[l] d.F) c := fun c => (h_step_hyp_10740 c).1
  have core_arithmetic_eq_lem_15772 : ∀ c, h_step_hyp_31630 c ∈ IsSubmoduleAbsExistsPred80 L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (h_step_hyp_12802 c).2⟩
  have mF : ∀ c, h_step_hyp_27296 c ∈ IsSubmoduleAbsExistsPred80 L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (h_step_hyp_10740 c).2⟩
  have hT : d.t₀ = h_step_hyp_31630 μ * h_step_hyp_27296 (-μ⁻¹) * h_step_hyp_31630 μ * h_step_hyp_31630 (-1) * h_step_hyp_27296 1 * h_step_hyp_31630 (-1) := by
    refine Units.ext ?_
    simp only [Units.val_mul, zmodDef_278, zmodDef_286]
    refine matrix_linear_eq_lem_7420 hZ2 fun i hi y hy => ?_
    rw [d.tt.2.2 i y hy]
    change _ = matrixLinearDef_1096 (ad L _ d.E) (ad L _ d.F) μ *ᵥ y
    rw [matrix_linear_eq_lem_11416 hZ2 val_fld_1674 val_fld_2760 hEF hμ hi hy, h_step_hyp_50600, ← _root_.zpow_natCast, ← _root_.zpow_mul]
  have h_mem_hyp_3334 : t ∈ IsSubmoduleAbsExistsPred80 L ℚ_[l] := by
    rw [d.tt.2.1 hB, hT]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (core_arithmetic_eq_lem_15772 _) (mF _)) (core_arithmetic_eq_lem_15772 _)) (core_arithmetic_eq_lem_15772 _)) (mF _)) (core_arithmetic_eq_lem_15772 _)
  obtain ⟨s, hs⟩ : ∃ s, s = h_step_hyp_31630 1 * h_step_hyp_27296 (-1) * h_step_hyp_31630 1 := ⟨_, rfl⟩
  have hsG : s ∈ G L ℚ_[l] := h_det_hyp_70 (by rw [hs]; exact mul_mem (mul_mem (core_arithmetic_eq_lem_15772 _) (mF _)) (core_arithmetic_eq_lem_15772 _))
  have h_step_hyp_12892 : s.1 = matrixLinearDef_230 (ad L ℚ_[l] d.E) 1 * matrixLinearDef_230 (ad L ℚ_[l] d.F) (-1) * matrixLinearDef_230 (ad L ℚ_[l] d.E) 1 := by
    rw [hs]; simp only [Units.val_mul, zmodDef_278, zmodDef_286]
  have h_step_hyp_31624 : ad L ℚ_[l] d.E *ᵥ d.x = -((2 : ℚ_[l]) • d.E) := by
    rw [PureShimura.L.matrix_eq_lem_1910, matrix_linear_iff_lem_282.1 val_fld_1674]; norm_num
  have hXE : ad L ℚ_[l] d.E *ᵥ d.E = 0 := PureShimura.L.matrix_linear_eq_zero_lem_986 _
  have h_step_hyp_6890 : ad L ℚ_[l] d.F *ᵥ d.x = (2 : ℚ_[l]) • d.F := by
    rw [PureShimura.L.matrix_eq_lem_1910, matrix_linear_iff_lem_282.1 val_fld_2760]; norm_num
  have hYE : ad L ℚ_[l] d.F *ᵥ d.E = -d.x := by rw [PureShimura.L.matrix_eq_lem_1910, hEF]
  have h_step_hyp_59144 : ad L ℚ_[l] d.F *ᵥ d.F = 0 := PureShimura.L.matrix_linear_eq_zero_lem_986 _
  have hsx : s.1 *ᵥ d.x = -d.x := by
    have s1 : matrixLinearDef_230 (ad L ℚ_[l] d.E) 1 *ᵥ d.x = d.x - (2 : ℚ_[l]) • d.E := by
      rw [matrix_linear_eq_lem_10764]; simp only [h_step_hyp_31624, hXE, mulVec_neg, mulVec_smul, smul_zero, neg_zero]; module
    have s2 : matrixLinearDef_230 (ad L ℚ_[l] d.F) (-1) *ᵥ (d.x - (2 : ℚ_[l]) • d.E) = -d.x - (2 : ℚ_[l]) • d.E := by
      rw [matrix_linear_eq_lem_10764]; simp only [mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, h_step_hyp_6890, hYE, h_step_hyp_59144, smul_zero]; module
    have witt_subspace_eq_lem_2272 : matrixLinearDef_230 (ad L ℚ_[l] d.E) 1 *ᵥ (-d.x - (2 : ℚ_[l]) • d.E) = -d.x := by
      rw [matrix_linear_eq_lem_10764]; simp only [mulVec_sub, mulVec_neg, mulVec_smul, h_step_hyp_31624, hXE, smul_zero, neg_zero, sub_zero]; module
    rw [h_step_hyp_12892, ← mulVec_mulVec, ← mulVec_mulVec, s1, s2, witt_subspace_eq_lem_2272]
  have hHs : PureShimura.L.MatrixLinearNs2814 L s.1 := hsG.1.1
  have h_step_hyp_14074 : ∀ {i : ℤ} {y : IsPolynomialRingsEqPred490 n ℚ_[l]}, y ∈ wt L d.x i → s.1 *ᵥ y ∈ wt L d.x (-i) := fun {i y} hy => by
    have e := congrArg (· *ᵥ y) (hHs d.x)
    simp only [← mulVec_mulVec, hsx, PureShimura.L.matrix_linear_eq_lem_11984, neg_mulVec, matrix_linear_iff_lem_282.1 hy, mulVec_smul] at e
    rw [matrix_linear_iff_lem_282, Int.cast_neg, neg_smul, e, neg_neg]
  have h_step_hyp_25070 : ad L ℚ_[l] d.E *ᵥ d.h = 0 := by rw [PureShimura.L.matrix_eq_lem_1910, matrix_linear_iff_lem_282.1 h_ideal_hyp_78]; simp
  have h_log_height_hyp_42 : ad L ℚ_[l] d.F *ᵥ d.h = 0 := by rw [PureShimura.L.matrix_eq_lem_1910, matrix_linear_iff_lem_282.1 h_eq_hyp_198]; simp
  have h_coeff_eq_hyp_48 : s.1 *ᵥ d.h = d.h := by
    rw [h_step_hyp_12892, ← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_zero_lem_414 h_step_hyp_25070, matrix_linear_eq_zero_lem_414 h_log_height_hyp_42, matrix_linear_eq_zero_lem_414 h_step_hyp_25070]
  have h_mem_hyp_2604 : s ∈ abs_exists_lem d.h := ⟨h_coeff_eq_hyp_48, by
    change (s⁻¹).1 *ᵥ d.h = d.h
    conv_lhs => rw [← h_coeff_eq_hyp_48]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  have h_step_hyp_56904 : d.e₁ *ᵥ d.E = d.E := by
    rw [← ty.mem.2.1, mulVec_mulVec, d.cut.2.2.1]
  have h_step_hyp_15794 : d.e₁ *ᵥ d.F = d.F := by
    rw [← ty.mem.2.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hXe : ad L ℚ_[l] d.E * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, matrix_linear_eq_lem_2266 d.cut.1 h_step_hyp_56904, sub_self]
  have h_diff_on_diff_hyp_14 : ad L ℚ_[l] d.F * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, matrix_linear_eq_lem_2266 d.cut.1 h_step_hyp_15794, sub_self]
  have h_step_hyp_13346 : s.1 * (1 - d.e₁) = 1 - d.e₁ := by
    rw [h_step_hyp_12892, mul_assoc, mul_assoc, matrix_linear_eq_lem_12864 hXe, matrix_linear_eq_lem_12864 h_diff_on_diff_hyp_14, matrix_linear_eq_lem_12864 hXe]
  have hsδ : s ∈ sum_iff_lem {δ.1} := (d.ww.2.2 s hsG).1 h_step_hyp_13346 h_mem_hyp_2604
  have h_step_hyp_10776 : PureShimura.L.MatrixLinearNs2814 L w.1 := d.ww.1.1.1
  have h_val_hyp_36 : w.1 *ᵥ d.E = d.E := by rw [← ty.mem.2.1, mulVec_mulVec, d.ww.2.1]
  have h_step_hyp_40286 : w.1 *ᵥ d.F = d.F := by rw [← ty.mem.2.2.1, mulVec_mulVec, d.ww.2.1]
  have h_ideal_mem_hyp_12 : Commute w.1 (ad L ℚ_[l] d.E) := by
    show w.1 * ad L ℚ_[l] d.E = ad L ℚ_[l] d.E * w.1
    rw [h_step_hyp_10776 d.E, h_val_hyp_36]
  have h_step_hyp_24250 : Commute w.1 (ad L ℚ_[l] d.F) := by
    show w.1 * ad L ℚ_[l] d.F = ad L ℚ_[l] d.F * w.1
    rw [h_step_hyp_10776 d.F, h_step_hyp_40286]
  have hws : Commute w.1 s.1 := by
    rw [h_step_hyp_12892]; exact ((matrix_linear_eq_zero_lem_1594 h_ideal_mem_hyp_12 1).mul_right (matrix_linear_eq_zero_lem_1594 h_step_hyp_24250 (-1))).mul_right (matrix_linear_eq_zero_lem_1594 h_ideal_mem_hyp_12 1)
  have h_mem_hyp_722 : s ∈ sum_iff_lem {δ.1, w.1} := by
    obtain ⟨h1, h2⟩ := hsδ
    have h_eq_hyp_8490 : (s : CoreArithmeticNs1920 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h1
    have h2' : ((s⁻¹ : GL (Fin n) ℚ_[l]) : CoreArithmeticNs1920 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h2
    refine ⟨show (s : CoreArithmeticNs1920 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_,
      show ((s⁻¹ : GL (Fin n) ℚ_[l]) : CoreArithmeticNs1920 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_⟩
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h_eq_hyp_8490 _ (Set.mem_singleton _)
      · exact hws.eq
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h2' _ (Set.mem_singleton _)
      · exact hws.units_inv_right.eq
  refine ⟨h_mem_hyp_3334, s, ⟨hsG, h_mem_hyp_722⟩, ?_⟩
  rw [d.tt.2.1 hB, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Units.ext ?_
  simp only [Units.val_mul]
  refine matrix_linear_eq_lem_7420 hZ2 fun i _ y hy => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, d.tt.2.2 i y hy, mulVec_smul, mulVec_smul, d.tt.2.2 (-i) _ (h_step_hyp_14074 hy),
    smul_smul, ← _root_.zpow_add₀ hl, show (a : ℤ) * i + a * -i = 0 by ring, _root_.zpow_zero, one_smul]

theorem matrix_linear_eq_lem_6550 (core_arithmetic_exists_lem_338 : IsArtinGaloisExistsPred356) : IsArtinGaloisExistsPred396 := matrix_linear_eq_lem_6338 core_arithmetic_exists_lem_338

end PureShimura.CoreArithmeticNs2568
