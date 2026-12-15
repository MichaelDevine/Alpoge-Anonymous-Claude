import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1676MeasurableSubmoduleStruct
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676
open Matrix Complex
open W hiding IsPolynomialRingsEqPred1054 ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open CoreArithmeticNs3740 hiding IsCoprimeMemPred4 IsMeasurableAbsEqZeroPred IsMatrixLinearExistsPred560 IsLinIndepExistsPred22 IsMatrixLinearEqPred862 IsMatrixLinearExistsPred36

theorem matrix_iff_lem_52 {m : ℕ} : artin_galois_iff_lem_86 (1 : CoreArithmeticNs1920 m ℚ) = 1 := by
  unfold artin_galois_iff_lem_86; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem matrix_linear_iff_lem_34 {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 1) ↔ y ∈ D.X := by
  simp [SchemesCurvesNs450, matrix_iff_lem_52]

theorem matrix_linear_le_lem_1792 {D : PolynomialRingsNs280} {l : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : y ∈ D.X := by
  simp only [SchemesCurvesNs450, Set.mem_setOf_eq] at h; exact h.1

theorem matrix_linear_le_lem_2106 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ matrixMatrixDef_4 D y := by
  unfold CombinatoricsGraphNs1064.matrixMatrixDef_4; exact norm_nonneg _

theorem matrix_linear_eq_zero_lem_1584 (D : PolynomialRingsNs280) (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ norm_integral_eq_of_measurable_lem D k f y := by
  unfold norm_integral_eq_of_measurable_lem; positivity

theorem matrix_linear_eq_zero_lem_1458 (D : PolynomialRingsNs280) (k : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : norm_integral_eq_of_measurable_lem D k 0 y = 0 := by
  unfold norm_integral_eq_of_measurable_lem; simp

theorem matrix_linear_le_lem_1070 (D : PolynomialRingsNs280) (k : ℕ) (f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) :
    norm_integral_eq_of_measurable_lem D k (f - g) y ≤ norm_integral_eq_of_measurable_lem D k f y + norm_integral_eq_of_measurable_lem D k g y := by
  unfold norm_integral_eq_of_measurable_lem; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)

theorem matrix_linear_le_lem_678 (D : PolynomialRingsNs280) (k : ℕ) (f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) :
    norm_integral_eq_of_measurable_lem D k (f + g) y ≤ norm_integral_eq_of_measurable_lem D k f y + norm_integral_eq_of_measurable_lem D k g y := by
  unfold norm_integral_eq_of_measurable_lem; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem norm_eq_lem_70 (D : PolynomialRingsNs280) (k : ℕ) (c : ℂ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) :
    norm_integral_eq_of_measurable_lem D k (c • f) y = ‖c‖ * norm_integral_eq_of_measurable_lem D k f y := by
  unfold norm_integral_eq_of_measurable_lem; rw [Pi.smul_apply, norm_smul]; ring

theorem matrix_linear_eq_lem_1712 (D : PolynomialRingsNs280) (a b : ℕ) (f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) :
    norm_integral_eq_of_measurable_lem D (a + b) (f * g) y = norm_integral_eq_of_measurable_lem D a f y * norm_integral_eq_of_measurable_lem D b g y := by
  unfold norm_integral_eq_of_measurable_lem
  rw [Pi.mul_apply, norm_mul, pow_add, Real.sqrt_mul (pow_nonneg (matrix_linear_le_lem_2106 D y) a)]; ring

theorem matrix_linear_eq_lem_6518 {D : PolynomialRingsNs280} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) (hg : D.ComplexAnalyticNs154 g) : D.ComplexAnalyticNs154 (f + g) := by
  unfold PolynomialRingsNs280.ComplexAnalyticNs154 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp only [Pi.add_apply, e y hy, e' y hy]⟩

theorem matrix_linear_eq_lem_11362 {D : PolynomialRingsNs280} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) (hg : D.ComplexAnalyticNs154 g) : D.ComplexAnalyticNs154 (f - g) := by
  unfold PolynomialRingsNs280.ComplexAnalyticNs154 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ - ψ, hφ.sub hψ, fun y hy => by simp only [Pi.sub_apply, e y hy, e' y hy]⟩

theorem matrix_linear_eq_lem_1602 {D : PolynomialRingsNs280} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) (hg : D.ComplexAnalyticNs154 g) : D.ComplexAnalyticNs154 (f * g) := by
  unfold PolynomialRingsNs280.ComplexAnalyticNs154 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp only [Pi.mul_apply, e y hy, e' y hy]⟩

theorem matrix_linear_eq_lem_4596 {D : PolynomialRingsNs280} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) (c : ℂ) : D.ComplexAnalyticNs154 (c • f) := by
  unfold PolynomialRingsNs280.ComplexAnalyticNs154 at *
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨c • φ, hφ.const_smul c, fun y hy => by simp only [Pi.smul_apply, e y hy]⟩

theorem norm_exists_lem_176 {D : PolynomialRingsNs280} : D.ComplexAnalyticNs154 (0 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) := by
  unfold PolynomialRingsNs280.ComplexAnalyticNs154
  exact ⟨0, differentiableOn_const 0, fun y _ => rfl⟩

theorem norm_exists_lem_198 {m : ℕ} {S : Set (IsPolynomialRingsEqPred490 m ℝ)} {f g : IsPolynomialRingsEqPred490 m ℝ → ℂ}
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j)
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y + g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  obtain ⟨C', j', h'⟩ := hg
  refine ⟨|C| + |C'|, j + j', fun y hy => ?_⟩
  have p1 : (1:ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have a1 : (1 + ‖y‖) ^ j ≤ (1 + ‖y‖) ^ (j + j') := pow_le_pow_right₀ p1 (by omega)
  have a2 : (1 + ‖y‖) ^ j' ≤ (1 + ‖y‖) ^ (j + j') := pow_le_pow_right₀ p1 (by omega)
  have q0 : 0 ≤ (1 + ‖y‖) ^ j := by positivity
  have h_ne_zero_hyp_1076 : 0 ≤ (1 + ‖y‖) ^ j' := by positivity
  have mvpoly_poly_eq_lem_1986 : C * (1 + ‖y‖) ^ j ≤ |C| * (1 + ‖y‖) ^ (j + j') :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) q0) (mul_le_mul_of_nonneg_left a1 (abs_nonneg C))
  have polynomial_rings_eq_lem_4406 : C' * (1 + ‖y‖) ^ j' ≤ |C'| * (1 + ‖y‖) ^ (j + j') :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self C') h_ne_zero_hyp_1076) (mul_le_mul_of_nonneg_left a2 (abs_nonneg C'))
  have := norm_add_le (f y) (g y)
  have := h y hy
  have := h' y hy
  nlinarith

theorem norm_exists_lem_246 {m : ℕ} {S : Set (IsPolynomialRingsEqPred490 m ℝ)} {g : IsPolynomialRingsEqPred490 m ℝ → ℂ}
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖-g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hg
  exact ⟨C, j, fun y hy => by rw [norm_neg]; exact h y hy⟩

theorem norm_exists_lem_120 {m : ℕ} {S : Set (IsPolynomialRingsEqPred490 m ℝ)} {f g : IsPolynomialRingsEqPred490 m ℝ → ℂ}
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j)
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y * g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  obtain ⟨C', j', h'⟩ := hg
  refine ⟨C * C', j + j', fun y hy => ?_⟩
  rw [norm_mul, pow_add]
  calc ‖f y‖ * ‖g y‖ ≤ (C * (1 + ‖y‖) ^ j) * (C' * (1 + ‖y‖) ^ j') :=
        mul_le_mul (h y hy) (h' y hy) (norm_nonneg _) (le_trans (norm_nonneg _) (h y hy))
    _ = C * C' * ((1 + ‖y‖) ^ j * (1 + ‖y‖) ^ j') := by ring

theorem norm_exists_lem_200 {m : ℕ} {S : Set (IsPolynomialRingsEqPred490 m ℝ)} {f : IsPolynomialRingsEqPred490 m ℝ → ℂ} (c : ℂ)
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖c * f y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  refine ⟨‖c‖ * C, j, fun y hy => ?_⟩
  rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg c)

theorem matrix_linear_prop_lem_2052 {D : PolynomialRingsNs280} {l : CoreArithmeticNs1920 D.n ℚ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : CoreArithmeticNs3740.TensorLiouvilleNs16 D l f) (hg : CoreArithmeticNs3740.TensorLiouvilleNs16 D l g) :
    CoreArithmeticNs3740.TensorLiouvilleNs16 D l (f + g) := by
  unfold CoreArithmeticNs3740.TensorLiouvilleNs16 at *
  exact ⟨matrix_linear_eq_lem_6518 hf.1 hg.1, norm_exists_lem_198 hf.2 hg.2⟩

theorem matrix_linear_prop_lem_1542 {D : PolynomialRingsNs280} {l : CoreArithmeticNs1920 D.n ℚ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : CoreArithmeticNs3740.TensorLiouvilleNs16 D l f) (hg : CoreArithmeticNs3740.TensorLiouvilleNs16 D l g) :
    CoreArithmeticNs3740.TensorLiouvilleNs16 D l (f - g) := by
  unfold CoreArithmeticNs3740.TensorLiouvilleNs16 at *
  refine ⟨matrix_linear_eq_lem_11362 hf.1 hg.1, ?_⟩
  obtain ⟨C, j, h⟩ := norm_exists_lem_198 hf.2 (norm_exists_lem_246 hg.2)
  exact ⟨C, j, fun y hy => by simpa [sub_eq_add_neg] using h y hy⟩

theorem matrix_linear_prop_lem_1318 {D : PolynomialRingsNs280} {l : CoreArithmeticNs1920 D.n ℚ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : CoreArithmeticNs3740.TensorLiouvilleNs16 D l f) (hg : CoreArithmeticNs3740.TensorLiouvilleNs16 D l g) :
    CoreArithmeticNs3740.TensorLiouvilleNs16 D l (f * g) := by
  unfold CoreArithmeticNs3740.TensorLiouvilleNs16 at *
  exact ⟨matrix_linear_eq_lem_1602 hf.1 hg.1, norm_exists_lem_120 hf.2 hg.2⟩

theorem matrix_linear_prop_lem_312 {D : PolynomialRingsNs280} {l : CoreArithmeticNs1920 D.n ℚ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : CoreArithmeticNs3740.TensorLiouvilleNs16 D l f) (c : ℂ) :
    CoreArithmeticNs3740.TensorLiouvilleNs16 D l (c • f) := by
  unfold CoreArithmeticNs3740.TensorLiouvilleNs16 at *
  exact ⟨matrix_linear_eq_lem_4596 hf.1 c, norm_exists_lem_200 c hf.2⟩

theorem matrix_linear_eq_lem_9900 {D : PolynomialRingsNs280} {l : CoreArithmeticNs1920 D.n ℚ} : CoreArithmeticNs3740.TensorLiouvilleNs16 D l (0 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) := by
  unfold CoreArithmeticNs3740.TensorLiouvilleNs16
  exact ⟨norm_exists_lem_176, 0, 0, fun y _ => by simp⟩

theorem matrix_linear_eq_lem_2320 {D : PolynomialRingsNs280} {u : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hu : CoreArithmeticNs3740.TensorLiouvilleNs16 D 1 u) (l : CoreArithmeticNs1920 D.n ℚ) : CoreArithmeticNs3740.TensorLiouvilleNs16 D l u := by
  unfold CoreArithmeticNs3740.TensorLiouvilleNs16 at *
  obtain ⟨h1, C, j, h⟩ := hu
  exact ⟨h1, C, j, fun y hy => h y (matrix_linear_iff_lem_34.mpr (matrix_linear_le_lem_1792 hy))⟩

theorem matrix_linear_eq_lem_4324 {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {K : ℕ} {v : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (core_arithmetic_eq_lem_15176 : CoreArithmeticStepNs2 D Γ 1 K v)
    {γ : matrixLinearDef_768 D.n} (hγ : γ ∈ Γ) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) : v (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ K * v y := by
  unfold CoreArithmeticStepNs2 at core_arithmetic_eq_lem_15176
  exact core_arithmetic_eq_lem_15176.2 γ hγ (by rw [mul_one, one_mul]) y (matrix_linear_iff_lem_34.mpr hy)

theorem matrix_linear_prop_lem_78 {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {K : ℕ} {v : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (core_arithmetic_eq_lem_15176 : CoreArithmeticStepNs2 D Γ 1 K v) :
    CoreArithmeticNs3740.TensorLiouvilleNs16 D 1 v := by
  unfold CoreArithmeticStepNs2 at core_arithmetic_eq_lem_15176; exact core_arithmetic_eq_lem_15176.1

theorem matrix_linear_prop_lem_330 {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {K : ℕ} {v w : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
    (core_arithmetic_eq_lem_15176 : CoreArithmeticStepNs2 D Γ 1 K v) (hw : CoreArithmeticStepNs2 D Γ 1 K w) : CoreArithmeticStepNs2 D Γ 1 K (v + w) := by
  unfold CoreArithmeticStepNs2
  refine ⟨matrix_linear_prop_lem_2052 (matrix_linear_prop_lem_78 core_arithmetic_eq_lem_15176) (matrix_linear_prop_lem_78 hw), fun γ hγ _ y hy => ?_⟩
  have hy' := matrix_linear_iff_lem_34.mp hy
  simp only [Pi.add_apply]
  rw [matrix_linear_eq_lem_4324 core_arithmetic_eq_lem_15176 hγ hy', matrix_linear_eq_lem_4324 hw hγ hy']; ring

theorem matrix_linear_prop_lem_2474 {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {K : ℕ} {v : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
    (core_arithmetic_eq_lem_15176 : CoreArithmeticStepNs2 D Γ 1 K v) (c : ℂ) : CoreArithmeticStepNs2 D Γ 1 K (c • v) := by
  unfold CoreArithmeticStepNs2
  refine ⟨matrix_linear_prop_lem_312 (matrix_linear_prop_lem_78 core_arithmetic_eq_lem_15176) c, fun γ hγ _ y hy => ?_⟩
  have hy' := matrix_linear_iff_lem_34.mp hy
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [matrix_linear_eq_lem_4324 core_arithmetic_eq_lem_15176 hγ hy']; ring

theorem matrix_linear_le_lem_1522 {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {K : ℕ} : CoreArithmeticStepNs2 D Γ 1 K (0 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) := by
  unfold CoreArithmeticStepNs2
  exact ⟨matrix_linear_eq_lem_9900, fun γ _ _ y _ => by simp⟩

theorem matrix_linear_eq_lem_10404 {D : PolynomialRingsNs280} {Z Z' : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : Z ≤ Z') (hT : MatrixLinearReductionNs D Z y) : MatrixLinearReductionNs D Z' y := by
  unfold MatrixLinearReductionNs at *
  refine ⟨hT.1, fun a ha => ?_⟩
  have h1 := hT.2 a ha
  have IsConvexMeasureExistsPred82 : (Z : ℝ) ≤ Z' := by exact_mod_cast h
  have h_diff_hyp : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  rcases le_or_gt (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a)) 0 with hq | hq
  · nlinarith
  · nlinarith

theorem matrix_linear_prop_lem_1796 {D : PolynomialRingsNs280} {y₀ : IsPolynomialRingsEqPred490 D.n ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {η : ℝ} {T T' : ℕ}
    {l : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {x : IsPolynomialRingsEqPred490 D.n ℝ} (h : IsMatrixLinearExistsPred494 D y₀ t η T l x) (hT : T ≤ T') : IsMatrixLinearExistsPred494 D y₀ t η T' l x := by
  unfold IsMatrixLinearExistsPred494 IsMultiplicativeSpectrumPoint at *
  obtain ⟨⟨h_step_hyp_7972, artin_galois_eq_lem_3870, N, hN, hcx⟩, h2, h3⟩ := h
  exact ⟨⟨matrix_linear_eq_lem_10404 hT h_step_hyp_7972, artin_galois_eq_lem_3870, N, le_trans hN hT, hcx⟩, h2, h3⟩

theorem matrix_linear_prop_lem_1698 {D : PolynomialRingsNs280} {y₀ : IsPolynomialRingsEqPred490 D.n ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {η : ℝ} {Γ : Subgroup (matrixLinearDef_768 D.n)}
    {B T T' k : ℕ} {f : CoreArithmeticNs1898 D} (hT : WittSubspaceNs580 D y₀ t η Γ B T k f) (h : T' ≤ T) : WittSubspaceNs580 D y₀ t η Γ B T' k f := by
  unfold WittSubspaceNs580 at *
  exact ⟨hT.1, fun l x hl hx => hT.2 l x hl (matrix_linear_prop_lem_1796 hx h)⟩

theorem matrix_linear_eq_lem_4716 {D : PolynomialRingsNs280} {y₀ : IsPolynomialRingsEqPred490 D.n ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {η : ℝ} {Γ : Subgroup (matrixLinearDef_768 D.n)}
    {B T k k₀ : ℕ} {f : CoreArithmeticNs1898 D} {u : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hT : WittSubspaceNs580 D y₀ t η Γ B T k f) (hu : CoreArithmeticStepNs2 D Γ 1 k₀ u) :
    WittSubspaceNs580 D y₀ t η Γ B T (k₀ + k) (fun i l => u * f i l) := by
  unfold WittSubspaceNs580 CoreArithmeticNs186 at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨matrix_linear_prop_lem_1318 (matrix_linear_eq_lem_2320 (matrix_linear_prop_lem_78 hu) l) (h1 i l hl y hy).1, fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · have e1 := matrix_linear_eq_lem_4324 hu hγ (matrix_linear_le_lem_1792 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.mul_apply]
    rw [e1, e2]; ring
  · simp only [Pi.mul_apply]
    rw [h2 l x hl hx]

theorem matrix_linear_eq_lem_12888 {D : PolynomialRingsNs280} {y₀ : IsPolynomialRingsEqPred490 D.n ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {η : ℝ} {Γ : Subgroup (matrixLinearDef_768 D.n)}
    {B T K : ℕ} {F : CoreArithmeticNs1898 D} {v : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hT : WittSubspaceNs580 D y₀ t η Γ B T K F) (core_arithmetic_eq_lem_15176 : CoreArithmeticStepNs2 D Γ 1 K v) (c : ℂ) :
    WittSubspaceNs580 D y₀ t η Γ B T K (fun i l => c • (F i l - v)) := by
  unfold WittSubspaceNs580 CoreArithmeticNs186 at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨matrix_linear_prop_lem_312 (matrix_linear_prop_lem_1542 (h1 i l hl y hy).1 (matrix_linear_eq_lem_2320 (matrix_linear_prop_lem_78 core_arithmetic_eq_lem_15176) l)) c,
    fun γ hγ => ?_⟩, fun l x hl hx => ?_⟩
  · have e1 := matrix_linear_eq_lem_4324 core_arithmetic_eq_lem_15176 hγ (matrix_linear_le_lem_1792 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [e1, e2]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [h2 l x hl hx]


theorem matrix_linear_prop_lem_1072 {D : PolynomialRingsNs280} {Γ Γ' : Subgroup (matrixLinearDef_768 D.n)} {l : CoreArithmeticNs1920 D.n ℚ} {K : ℕ} {v : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
    (core_arithmetic_eq_lem_15176 : CoreArithmeticStepNs2 D Γ' l K v) (h : Γ ≤ Γ') : CoreArithmeticStepNs2 D Γ l K v := by
  unfold CoreArithmeticStepNs2 at *
  exact ⟨core_arithmetic_eq_lem_15176.1, fun γ hγ => core_arithmetic_eq_lem_15176.2 γ (h hγ)⟩

theorem sum_mem_lem_530 {D : PolynomialRingsNs280} {l : CoreArithmeticNs1920 D.n ℚ} {ι : Type} (s : Finset ι) (F : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ)
    (h : ∀ j ∈ s, CoreArithmeticNs3740.TensorLiouvilleNs16 D l (F j)) : CoreArithmeticNs3740.TensorLiouvilleNs16 D l (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (matrix_linear_eq_lem_9900 (D := D) (l := l))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact matrix_linear_prop_lem_2052 (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem matrix_linear_eq_lem_3644 {D : PolynomialRingsNs280} {γ : matrixLinearDef_768 D.n} {l : CoreArithmeticNs1920 D.n ℚ} (h : matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ) : matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹ = l := by
  have h1 : matrixMatrixDef_106 γ * matrixMatrixDef_106 γ⁻¹ = 1 := by
    unfold matrixMatrixDef_106
    show ((↑γ : Matrix (Fin D.n) (Fin D.n) ℤ).map (Int.castRingHom ℚ)) * ((↑γ⁻¹ : Matrix (Fin D.n) (Fin D.n) ℤ).map (Int.castRingHom ℚ)) = 1
    rw [← Matrix.map_mul, Units.mul_inv]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [h, mul_assoc, h1, mul_one]

theorem sum_eq_lem_2192 {D : PolynomialRingsNs280} {y₀ : IsPolynomialRingsEqPred490 D.n ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {η : ℝ} {Γ : Subgroup (matrixLinearDef_768 D.n)}
    {B T k m : ℕ} {f : Fin m → CoreArithmeticNs1898 D} (hf : ∀ j, WittSubspaceNs580 D y₀ t η Γ B T k (f j)) (a : Fin m → ℂ) :
    WittSubspaceNs580 D y₀ t η Γ B T k (fun i l => ∑ j, a j • f j i l) := by
  unfold WittSubspaceNs580 CoreArithmeticNs186 at *
  refine ⟨fun i l hl y hy => ⟨sum_mem_lem_530 _ _ fun j _ => matrix_linear_prop_lem_312 ((hf j).1 i l hl y hy).1 (a j), fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [((hf j).1 i l hl y hy).2 γ hγ]; ring
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [(hf j).2 l x hl hx]

theorem norm_sum_le_lem_12 {D : PolynomialRingsNs280} {k m : ℕ} (a : Fin m → ℂ) (F : Fin m → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ)
    (h : ∀ j, norm_integral_eq_of_measurable_lem D k (F j) y ≤ 1) : norm_integral_eq_of_measurable_lem D k (∑ j, a j • F j) y ≤ ∑ j, ‖a j‖ := by
  unfold norm_integral_eq_of_measurable_lem at *
  rw [Finset.sum_apply]
  calc ‖∑ j, (a j • F j) y‖ * √(matrixMatrixDef_4 D y ^ k) ≤ (∑ j, ‖(a j • F j) y‖) * √(matrixMatrixDef_4 D y ^ k) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)
    _ = ∑ j, ‖a j‖ * (‖F j y‖ * √(matrixMatrixDef_4 D y ^ k)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, norm_smul]; ring
    _ ≤ ∑ j, ‖a j‖ * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)
    _ = ∑ j, ‖a j‖ := by simp

theorem matrix_linear_le_of_log_lem (s B κ d₀ K Y coreArithmeticDef_2748 artinGaloisDef_1328 e₁ c : ℕ) (hs : 2 ≤ s) (hK : K + 2 ≤ s) (hY : Y + 2 ≤ s)
    (hd : d₀ ≤ s ^ e₁) (he₁ : 1 ≤ e₁)
    (hc : 3 * (coreArithmeticDef_2748 + (artinGaloisDef_1328 + e₁) * coreArithmeticDef_2748) + 2 * (5 ^ coreArithmeticDef_2748 * 3 ^ ((artinGaloisDef_1328 + e₁) * coreArithmeticDef_2748) * ((artinGaloisDef_1328 + e₁) * coreArithmeticDef_2748 + 1).factorial) + 1 ≤ c)
    (hB : s ^ c ≤ B)
    (hκ : (κ : ℝ) ≤ ((K : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ artinGaloisDef_1328 + Real.log ((d₀ : ℝ) + 2) + 1) :
    (s + κ) ^ coreArithmeticDef_2748 ≤ B := by
  obtain ⟨m, hm⟩ : ∃ m, m = (artinGaloisDef_1328 + e₁) * coreArithmeticDef_2748 := ⟨_, rfl⟩
  rw [← hm] at hc
  have hc1 : 1 ≤ c := by omega
  have mvpoly_poly_supp_mem_lem_114 : s ≤ s ^ c := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ c := Nat.pow_le_pow_right (by omega) hc1
  have hsB : s ≤ B := le_trans mvpoly_poly_supp_mem_lem_114 hB
  have h_lt_hyp_96 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have h_discr_finrank_eq_hyp_2 : ((s : ℝ)) ^ c ≤ B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hB0 : (0 : ℝ) < B := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log B := ⟨_, rfl⟩
  have h_exp_hyp_44 : Real.exp L = B := by rw [hL]; exact Real.exp_log hB0
  have h_le_hyp_4022 : 0 ≤ L := by rw [hL]; exact Real.log_nonneg hB1
  have h_step_hyp_18884 : (Y : ℝ) + 2 ≤ B := by exact_mod_cast (by omega : Y + 2 ≤ B)
  have h_log_hyp_74 : Real.log ((B : ℝ) + Y + 2) ≤ 1 + L := by
    have h1 : Real.log ((B : ℝ) + Y + 2) ≤ Real.log (2 * B) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hB0.ne'] at h1
    have := Real.log_two_lt_d9
    rw [hL]; linarith
  have h_log_le_hyp_808 : 0 ≤ Real.log ((B : ℝ) + Y + 2) := Real.log_nonneg (by linarith)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = s + L + 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hsA : (s : ℝ) ≤ A := by rw [hA]; linarith
  have h_le_hyp_3118 : (K : ℝ) + 2 ≤ s := by exact_mod_cast hK
  have hP : ((K : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ artinGaloisDef_1328 ≤ A ^ artinGaloisDef_1328 :=
    pow_le_pow_left₀ (by positivity) (by rw [hA]; linarith) artinGaloisDef_1328
  have hD : Real.log ((d₀ : ℝ) + 2) ≤ (s : ℝ) ^ e₁ + 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < d₀ + 2)
    have h2 : (d₀ : ℝ) ≤ (s : ℝ) ^ e₁ := by exact_mod_cast hd
    linarith
  have e1 : A ≤ A ^ (artinGaloisDef_1328 + e₁) := le_self_pow₀ hA1 (by omega)
  have e2 : A ^ artinGaloisDef_1328 ≤ A ^ (artinGaloisDef_1328 + e₁) := pow_le_pow_right₀ hA1 (by omega)
  have matrix_linear_eq_lem_9940 : (s : ℝ) ^ e₁ ≤ A ^ (artinGaloisDef_1328 + e₁) :=
    le_trans (pow_le_pow_left₀ (by positivity) hsA e₁) (pow_le_pow_right₀ hA1 (by omega))
  have matrix_linear_eq_lem_662 : (1 : ℝ) ≤ A ^ (artinGaloisDef_1328 + e₁) := one_le_pow₀ hA1
  have hsum : (s : ℝ) + κ ≤ 5 * A ^ (artinGaloisDef_1328 + e₁) := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ((s : ℝ) + κ) ^ coreArithmeticDef_2748 ≤ 5 ^ coreArithmeticDef_2748 * A ^ m := by
    calc ((s : ℝ) + κ) ^ coreArithmeticDef_2748 ≤ (5 * A ^ (artinGaloisDef_1328 + e₁)) ^ coreArithmeticDef_2748 := pow_le_pow_left₀ (by positivity) hsum coreArithmeticDef_2748
      _ = 5 ^ coreArithmeticDef_2748 * A ^ m := by rw [mul_pow, ← pow_mul, hm]
  have h_le_hyp_9884 : ((s : ℝ) + κ) ^ coreArithmeticDef_2748 ≤ B := by
    refine le_trans deriv_coeff_nat_deg_le_lem_6 ?_
    have h_le_hyp_13608 : 4 * (s : ℝ) ≤ (s : ℝ) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ s) (by linarith : (0:ℝ) ≤ s - 2))
        (by linarith : (0:ℝ) ≤ s + 2)]
    rcases le_or_gt L s with h_le_hyp_1048 | h_le_hyp_1048
    · have val_fld_2980 : A ≤ (s : ℝ) ^ 3 := by rw [hA]; linarith
      have h5 : (5 : ℝ) ≤ (s : ℝ) ^ 3 :=    by linarith
      calc (5 : ℝ) ^ coreArithmeticDef_2748 * A ^ m ≤ ((s : ℝ) ^ 3) ^ coreArithmeticDef_2748 * ((s : ℝ) ^ 3) ^ m :=
            mul_le_mul (pow_le_pow_left₀    (by norm_num) h5 coreArithmeticDef_2748) (pow_le_pow_left₀ (by linarith) val_fld_2980 m)
              (by positivity) (by positivity)
        _ = (s : ℝ) ^ (3 * (coreArithmeticDef_2748 + m)) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
        _ ≤ (s : ℝ) ^ c := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ B := h_discr_finrank_eq_hyp_2
    · have val_fld_5668 : 1 ≤ L := by linarith
      have val_fld_2980 : A ≤ 3 * L := by rw [hA]; linarith
      have hLc : (c : ℝ) / 2 ≤    L := by
        have h1 : Real.log ((s    : ℝ) ^ c) ≤ L := by rw [hL]; exact Real.log_le_log (by positivity) h_discr_finrank_eq_hyp_2
        rw [Real.log_pow] at h1
        have h2 : Real.log 2 ≤    Real.log s := Real.log_le_log (by norm_num) h_lt_hyp_96
        have := Real.log_two_gt_d9
        have h3 : (c : ℝ) * (1/2) ≤ c * Real.log s := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hQ : ((5 ^ coreArithmeticDef_2748 * 3 ^ m * (m + 1).factorial : ℕ) : ℝ) ≤ L := by
        have : ((2 * (5 ^ coreArithmeticDef_2748 * 3 ^ m * (m + 1).factorial) : ℕ) : ℝ) ≤ c := by exact_mod_cast (by omega)
        push_cast at this ⊢; linarith
      push_cast at hQ
      have hfac : (0 : ℝ) < (m    + 1).factorial := by exact_mod_cast Nat.factorial_pos _
      have matrix_linear_eq_lem_5150 := Real.pow_div_factorial_le_exp L h_le_hyp_4022 (m + 1)
      rw [h_exp_hyp_44] at matrix_linear_eq_lem_5150
      calc (5 : ℝ) ^ coreArithmeticDef_2748 * A ^ m ≤ 5 ^ coreArithmeticDef_2748 * (3 * L) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) val_fld_2980 m) (by positivity)
        _ = (5 ^ coreArithmeticDef_2748 * 3 ^ m * (m + 1).factorial) * L ^ m / (m + 1).factorial := by
            rw [mul_pow, eq_div_iff hfac.ne']; ring
        _ ≤ L * L ^ m / (m + 1).factorial := by
            apply div_le_div_of_nonneg_right _ hfac.le
            exact mul_le_mul_of_nonneg_right hQ (by positivity)
        _ = L ^ (m + 1) / (m +    1).factorial := by rw [pow_succ]; ring
        _ ≤ B := matrix_linear_eq_lem_5150
  exact_mod_cast h_le_hyp_9884

open scoped BoundedContinuousFunction

def MatrixLinearStruct44 (D : PolynomialRingsNs280) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (B : ℕ) : Type :=
  {p : Fin 2 × CoreArithmeticNs1920 D.n ℚ × IsPolynomialRingsEqPred490 D.n ℝ // SchemesCurvesNs922 D B (t p.1) p.2.1 ∧ p.2.2 ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 p.2.1)}

instance h_step_hyp_11518 (D : PolynomialRingsNs280) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (B : ℕ) : TopologicalSpace (MatrixLinearStruct44 D t B) := ⊥

instance h_step_hyp_1292 (D : PolynomialRingsNs280) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (B : ℕ) : DiscreteTopology (MatrixLinearStruct44 D t B) := ⟨rfl⟩

def normDef_6 {D : PolynomialRingsNs280} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {B : ℕ} (K : ℕ) (F : CoreArithmeticNs1898 D) (p : MatrixLinearStruct44 D t B) : ℂ :=
  F p.1.1 p.1.2.1 p.1.2.2 * ((√(matrixMatrixDef_4 D p.1.2.2 ^ K) : ℝ) : ℂ)

theorem norm_eq_lem_310 {D : PolynomialRingsNs280} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {B : ℕ} (K : ℕ) (F : CoreArithmeticNs1898 D) (p : MatrixLinearStruct44 D t B) :
    ‖normDef_6 K F p‖ = norm_integral_eq_of_measurable_lem D K (F p.1.1 p.1.2.1) p.1.2.2 := by
  unfold normDef_6 norm_integral_eq_of_measurable_lem; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

def normDef_20 {D : PolynomialRingsNs280} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {B : ℕ} (K : ℕ) (F : CoreArithmeticNs1898 D) (C : ℝ)
    (h : ∀ p : MatrixLinearStruct44 D t B, ‖normDef_6 K F p‖ ≤ C) : MatrixLinearStruct44 D t B →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfDiscrete (normDef_6 K F) (2 * C) fun x y => by
    have := dist_le_norm_add_norm (normDef_6 K F x) (normDef_6 K F y); linarith [h x, h y]

theorem matrix_linear_eq_of_norm_lem_30 {D : PolynomialRingsNs280} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {B : ℕ} (K : ℕ) (F : CoreArithmeticNs1898 D) (C : ℝ)
    (h : ∀ p : MatrixLinearStruct44 D t B, ‖normDef_6 K F p‖ ≤ C) (p : MatrixLinearStruct44 D t B) : normDef_20 K F C h p = normDef_6 K F p := rfl

def sumDef_104 {D : PolynomialRingsNs280} {m : ℕ} (f : Fin m → CoreArithmeticNs1898 D) (a : Fin m → ℂ) : CoreArithmeticNs1898 D := fun i l => ∑ j, a j • f j i l

def matrixLinearDef_240 {D : PolynomialRingsNs280} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {B : ℕ} (i : Fin 2) (l : CoreArithmeticNs1920 D.n ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ)
    (hl : SchemesCurvesNs922 D B (t i) l) (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : MatrixLinearStruct44 D t B := Subtype.mk (i, l, y) ⟨hl, hy⟩

theorem matrix_linear_eq_lem_2840 : CombinatoricsGraphNs1064.IsDiffAbsExistsPred → CoreArithmeticNs3740.IsCardExistsPred108 → IsExpExistsPred → IsLogExpExistsPred4 → ArtinGaloisNs298 → IsSumExistsPred116 := by
  intro h_step_hyp_47220 h_step_hyp_11368 h_step_hyp_49192 h_le_hyp_4390 h_step_hyp_60874 η hη D₀ y₀ t₀ h_eq_hyp_4572 n
  obtain ⟨coreArithmeticDef_2748, core_arithmetic_exists_lem_776, -, hA⟩ := h_step_hyp_49192 η hη D₀ y₀ t₀ h_eq_hyp_4572 n
  obtain ⟨artinGaloisDef_1328, h_step_hyp_36816, -, hL⟩ := h_le_hyp_4390 D₀ y₀ t₀ h_eq_hyp_4572 n
  obtain ⟨matrixDef_390, hM⟩ := h_step_hyp_11368 D₀ h_eq_hyp_4572.matrix_linear_eq_lem_14106.1 n
  obtain ⟨c, h_step_hyp_61688, prop_fld_2202, hc⟩ : ∃ c : ℕ, coreArithmeticDef_2748 ≤ c ∧ artinGaloisDef_1328 ≤ c ∧ 3 * (coreArithmeticDef_2748 + (artinGaloisDef_1328 + (matrixDef_390 + n + 1)) * coreArithmeticDef_2748) +
      2 * (5 ^ coreArithmeticDef_2748 * 3 ^ ((artinGaloisDef_1328 + (matrixDef_390 + n + 1)) * coreArithmeticDef_2748) * ((artinGaloisDef_1328 + (matrixDef_390 + n + 1)) * coreArithmeticDef_2748 + 1).factorial) + 1 ≤ c :=
    ⟨3 * (coreArithmeticDef_2748 + (artinGaloisDef_1328 + (matrixDef_390 + n + 1)) * coreArithmeticDef_2748) + 2 * (5 ^ coreArithmeticDef_2748 * 3 ^ ((artinGaloisDef_1328 + (matrixDef_390 + n + 1)) * coreArithmeticDef_2748) *
      ((artinGaloisDef_1328 + (matrixDef_390 + n + 1)) * coreArithmeticDef_2748 + 1).factorial) + 1 + coreArithmeticDef_2748 + artinGaloisDef_1328, by omega, by omega, by omega⟩
  refine ⟨c, (), trivial, ?_⟩
  intro D ι X t h_step_hyp_29232 hn hBC h_step_hyp_10822 Γ Y B h_step_hyp_5480 k k₀ N z f hk hk₀ hB h_step_hyp_60506 hf
  have hΓ : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3 := h_step_hyp_5480.1
  obtain ⟨-, -, -, -, C₁, c₁, hgr, -⟩ := h_step_hyp_47220 D
  have h_step_hyp_9926 : ∀ y ∈ D.X, 0 < matrixMatrixDef_4 D y := fun y hy => (hgr y hy).1
  have hc1 : 1 ≤ c := by omega
  have det_eq_lem_132 : 2 ≤ X + Y + 2 := by omega
  have h_step_hyp_60864 : c < 2 ^ c := Nat.lt_two_pow_self
  have h_card_eq_hyp_30 : 2 ^ c ≤ (X + Y + 2) ^ c := Nat.pow_le_pow_left det_eq_lem_132 c
  have h_le_hyp_7338 : coreArithmeticDef_2748 ≤ k₀ := by omega
  have h_lt_hyp_880 : (X + 2) ^ artinGaloisDef_1328 ≤ k₀ :=
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) artinGaloisDef_1328) (Nat.pow_le_pow_right (by omega) prop_fld_2202)) hk₀
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  obtain ⟨u₀, h_step_hyp_59186, h_step_hyp_27206, h_step_hyp_8704⟩ := hL D ι X t h_step_hyp_29232 hn hBC h_step_hyp_10822 B k₀ h_lt_hyp_880
  have h_step_hyp_44714 : CoreArithmeticStepNs2 D Γ 1 k₀ u₀ := matrix_linear_prop_lem_1072 h_step_hyp_59186.1 hΓ
  have hde : deriv_eq_zero_lem D ≤ n := by
    unfold deriv_eq_zero_lem matrixLinearDef_510
    exact le_trans (Nat.div_le_self _ _) (le_trans (Matrix.rank_le_width _) hn)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = (X + 2) ^ matrixDef_390 * Y * (k₀ + k + 1) ^ deriv_eq_zero_lem D := ⟨_, rfl⟩
  have h_le_hyp_12742 : d₀ ≤ (X + Y + k + k₀ + 2) ^ (matrixDef_390 + n + 1) := by
    rw [hd₀]
    have a1 : (X + 2) ^ matrixDef_390 ≤ (X + Y + k + k₀ + 2) ^ matrixDef_390 := Nat.pow_le_pow_left (by omega) matrixDef_390
    have a2 : Y ≤ X + Y + k + k₀ + 2 := by omega
    have a3 : (k₀ + k + 1) ^ deriv_eq_zero_lem D ≤ (X + Y + k + k₀ + 2) ^ n :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hde)
    calc (X + 2) ^ matrixDef_390 * Y * (k₀ + k + 1) ^ deriv_eq_zero_lem D ≤ (X + Y + k + k₀ + 2) ^ matrixDef_390 * (X + Y + k + k₀ + 2) *
          (X + Y + k + k₀ + 2) ^ n := Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = (X + Y + k + k₀ + 2) ^ (matrixDef_390 + n + 1) := by ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((k₀ : ℝ) + k + Real.log (B + Y + 2) + 2) ^ artinGaloisDef_1328 := ⟨_, rfl⟩
  have h_le_hyp_4818 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hP0 : 0 ≤ P := by
    rw [hP]; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ B + Y + 2); positivity
  have h_log_le_hyp_836 : 0 ≤ Real.log ((d₀ : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d₀ : (0:ℝ) ≤ d₀)])
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = ⌈P + Real.log ((d₀ : ℝ) + 2)⌉₊ := ⟨_, rfl⟩
  have h_le_hyp_2576 : P + Real.log ((d₀ : ℝ) + 2) ≤ κ := by rw [hκ]; exact Nat.le_ceil _
  have h_step_hyp_44066 : (κ : ℝ) ≤ (((k₀ + k : ℕ) : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ artinGaloisDef_1328 + Real.log ((d₀ : ℝ) + 2) + 1 := by
    have := Nat.ceil_lt_add_one (add_nonneg hP0 h_log_le_hyp_836)
    rw [← hκ, hP] at this; push_cast; linarith
  have hBA : (X + Y + k + k₀ + κ + 2) ^ coreArithmeticDef_2748 ≤ B := by
    have := matrix_linear_le_of_log_lem (X + Y + k + k₀ + 2) B κ d₀ (k₀ + k) Y coreArithmeticDef_2748 artinGaloisDef_1328 (matrixDef_390 + n + 1) c (by omega) (by omega) (by omega)
      h_le_hyp_12742 (by omega) hc hB h_step_hyp_44066
    rwa [show X + Y + k + k₀ + 2 + κ = X + Y + k + k₀ + κ + 2 by omega] at this
  have hdim : ∀ (j : ℕ) (F : Fin j → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ i, CoreArithmeticStepNs2 D Γ 1 (k₀ + k) (F i)) →
      LinearIndependent ℂ (fun i (y : D.X) => F i y) → j ≤ d₀ := fun j F h1 h2 => by
    rw [hd₀]; exact hM D ι X Γ Y (k₀ + k) j F h_step_hyp_29232 hn hBC h_step_hyp_5480 h1 h2
  have h_mem_hyp_2734 : ∀ a, WittSubspaceNs580 D (coreArithmeticDef_224 ι y₀) t η Γ B (B ^ c) k (sumDef_104 f a) := fun a => sum_eq_lem_2192 (fun j => (hf j).1) a
  have h_step_hyp_24984 : ∀ a, WittSubspaceNs580 D (coreArithmeticDef_224 ι y₀) t η Γ B (B ^ coreArithmeticDef_2748) k (sumDef_104 f a) :=
    fun a => matrix_linear_prop_lem_1698 (h_mem_hyp_2734 a) (Nat.pow_le_pow_right hB1 h_step_hyp_61688)
  have h_step_hyp_41426 : ∀ j i l, SchemesCurvesNs922 D B (t i) l → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D k (f j i l) y ≤ 1 := by
    intro j; have := (hf j).2; unfold IsMatrixLinearLePred70 CoreArithmeticNs186 at this; exact this
  have h_step_hyp_56076 : ∀ a i l, SchemesCurvesNs922 D B (t i) l → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D k (sumDef_104 f a i l) y ≤ ∑ j, ‖a j‖ :=
    fun a i l hl y hy => norm_sum_le_lem_12 a (fun j => f j i l) y (fun j => h_step_hyp_41426 j i l hl y hy)
  have h_step_hyp_44644 : ∀ a i l y, SchemesCurvesNs922 D B (t i) l → y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) → CoreArithmeticStepNs2 D Γ l k (sumDef_104 f a i l) := by
    intro a i l y hl hy
    have h := h_mem_hyp_2734 a
    unfold WittSubspaceNs580 CoreArithmeticNs186 at h
    unfold CoreArithmeticStepNs2
    refine ⟨(h.1 i l hl y hy).1, fun γ hγ hcomm y' hy' => ?_⟩
    have e := (h.1 i l hl y' hy').2 γ hγ
    rwa [matrix_linear_eq_lem_3644 hcomm] at e
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ a i l y, SchemesCurvesNs922 D B (t i) l → y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) → ∀ M : ℝ,
      (∀ y' ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * sumDef_104 f a i l) y' ≤ M) →
        norm_integral_eq_of_measurable_lem D k (sumDef_104 f a i l) y ≤ Real.exp P * M := by
    intro a i l y hl hy M hMb
    have coeff_ne_zero_of_val_lem : (norm_integral_eq_of_measurable_lem D k (sumDef_104 f a i l) '' SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)).Nonempty := ⟨_, Set.mem_image_of_mem _ hy⟩
    have hbdd : BddAbove (norm_integral_eq_of_measurable_lem D k (sumDef_104 f a i l) '' SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) := by
      refine ⟨∑ j, ‖a j‖, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      exact h_step_hyp_56076 a i l hl y' hy'
    obtain ⟨y', hy', hC⟩ := (h_step_hyp_8704 Γ Y k (sumDef_104 f a i l) _ i l h_step_hyp_5480 hl (h_step_hyp_44644 a i l y hl hy)).2 hk
      (isLUB_csSup coeff_ne_zero_of_val_lem hbdd)
    calc norm_integral_eq_of_measurable_lem D k (sumDef_104 f a i l) y ≤ sSup (norm_integral_eq_of_measurable_lem D k (sumDef_104 f a i l) '' SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) :=
          le_csSup hbdd (Set.mem_image_of_mem _ hy)
      _ ≤ _ := hC
      _ ≤ Real.exp P * M := by rw [← hP]; exact mul_le_mul_of_nonneg_left (hMb y' hy') (Real.exp_pos _).le

  have hgb : ∀ j (p : MatrixLinearStruct44 D t B), ‖normDef_6 (k₀ + k) (fun i l => u₀ * f j i l) p‖ ≤ 1 := by
    intro j p
    rw [norm_eq_lem_310]
    show norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f j p.1.1 p.1.2.1) p.1.2.2 ≤ 1
    rw [matrix_linear_eq_lem_1712]
    have a1 := h_step_hyp_27206 _ (matrix_linear_le_lem_1792 p.2.2)
    have a2 := h_step_hyp_41426 j _ _ p.2.1 _ p.2.2
    have a3 := matrix_linear_eq_zero_lem_1584 D k (f j p.1.1 p.1.2.1) p.1.2.2
    have polynomial_rings_le_lem_1128 := matrix_linear_eq_zero_lem_1584 D k₀ u₀ p.1.2.2
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g : Fin (N + 1) → (MatrixLinearStruct44 D t B →ᵇ ℂ),
      g = fun j => normDef_20 (k₀ + k) (fun i l => u₀ * f j i l) 1 (hgb j) := ⟨_, rfl⟩
  have h_step_hyp_2834 : ∀ (a : Fin (N + 1) → ℂ) (p : MatrixLinearStruct44 D t B),
      (∑ j, a j • g j) p = normDef_6 (k₀ + k) (fun i l => u₀ * sumDef_104 f a i l) p := by
    intro a p
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    simp only [BoundedContinuousFunction.smul_apply, hg, matrix_linear_eq_of_norm_lem_30, normDef_6, sumDef_104, Pi.mul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  let V : Submodule ℂ (MatrixLinearStruct44 D t B →ᵇ ℂ) :=
    { carrier := {φ | ∃ w, CoreArithmeticStepNs2 D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = normDef_6 (k₀ + k) (fun _ _ => w) p}
      add_mem' := by
        rintro φ ψ ⟨w, hw, e⟩ ⟨w', hw', e'⟩
        refine ⟨w + w', matrix_linear_prop_lem_330 hw hw', fun p => ?_⟩
        rw [show (φ + ψ) p = φ p + ψ p from rfl, e p, e' p]
        unfold normDef_6; simp only [Pi.add_apply]; ring
      zero_mem' := ⟨0, matrix_linear_le_lem_1522, fun p => by simp [normDef_6]⟩
      smul_mem' := by
        rintro r φ ⟨w, hw, e⟩
        refine ⟨r • w, matrix_linear_prop_lem_2474 hw r, fun p => ?_⟩
        rw [BoundedContinuousFunction.smul_apply, e p]
        unfold normDef_6; simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have h_submodule_mem_hyp_26 : ∀ φ, φ ∈ V ↔ ∃ w, CoreArithmeticStepNs2 D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = normDef_6 (k₀ + k) (fun _ _ => w) p :=
    fun φ => Iff.rfl
  have h_finrank_hyp_66 : Module.rank ℂ V ≤ ((min N d₀ : ℕ) : Cardinal) := by
    apply rank_le
    intro s hs
    have hch : ∀ φ : s, ∃ w, CoreArithmeticStepNs2 D Γ 1 (k₀ + k) w ∧
        ∀ p, ((φ : V) : MatrixLinearStruct44 D t B →ᵇ ℂ) p = normDef_6 (k₀ + k) (fun _ _ => w) p := fun φ => (h_submodule_mem_hyp_26 _).mp (φ : V).2
    choose W hW using hch
    have key : ∀ cc : s → ℂ, (∀ y ∈ D.X, ∑ φ, cc φ * W φ y = 0) → ∀ φ, cc φ = 0 := by
      intro cc hcc
      apply (Fintype.linearIndependent_iff.mp hs) cc
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro p
      rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul, Submodule.coe_zero,
        BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      have e : ∀ φ : s, cc φ * ((φ : V) : MatrixLinearStruct44 D t B →ᵇ ℂ) p =
          cc φ * W φ p.1.2.2 * ((√(matrixMatrixDef_4 D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ) := fun φ => by
        rw [(hW φ).2 p]; unfold normDef_6; ring
      rw [Finset.sum_congr rfl (fun φ _ => e φ), ← Finset.sum_mul, hcc _ (matrix_linear_le_lem_1792 p.2.2), zero_mul]
    have hb : ∀ φ : s, ∃ b : Fin N → ℂ, ∀ y ∈ D.X, W φ y = b ⬝ᵥ z y := fun φ => h_step_hyp_60506.2 _ (hW φ).1
    choose b hb using hb
    have h_lin_indep_hyp_10 : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro cc hcc
      apply key cc
      intro y hy
      have h0 : (∑ φ, cc φ • b φ) ⬝ᵥ z y = 0 := by rw [hcc]; simp
      rw [sum_dotProduct] at h0
      simp only [smul_dotProduct, smul_eq_mul] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun φ _ => by rw [hb φ y hy]
    have h1 : s.card ≤ N := by
      have := h_lin_indep_hyp_10.fintype_card_le_finrank
      simpa [Module.finrank_fin_fun] using this
    have h2 : s.card ≤ d₀ := by
      apply hdim s.card (fun i => W (s.equivFin.symm i)) (fun i => (hW _).1)
      rw [Fintype.linearIndependent_iff]
      intro gg hgg i
      have := key (fun φ => gg (s.equivFin φ)) (fun y hy => by
        have h3 := congrFun hgg ⟨y, hy⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        rw [← h3, ← Equiv.sum_comp s.equivFin.symm]
        simp) (s.equivFin.symm i)
      simpa using this
    exact le_min h1 h2

  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (MatrixLinearStruct44 D t B →ᵇ ℂ), U = Submodule.span ℂ (Set.range g) := ⟨_, rfl⟩
  have h_step_hyp_1224 : ∀ u ∈ U, ∃ v ∈ V, (((min N d₀ : ℕ) : ℝ) + 2) * ‖u - v‖ ≤ ‖u‖ := by
    intro u hu
    rw [hU] at hu
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    by_cases h0 : ‖∑ j, a j • g j‖ = 0
    · exact ⟨0, V.zero_mem, by rw [sub_zero, h0]; simp⟩
    have hpos : 0 < ‖∑ j, a j • g j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp P * ‖∑ j, a j • g j‖ := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have h_measurable_hyp_90 : ∀ i l y, SchemesCurvesNs922 D B (t i) l → y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) → norm_integral_eq_of_measurable_lem D k (sumDef_104 f a i l) y ≤ m := by
      intro i l y hl hy
      rw [hm]
      apply polynomial_rings_le_of_mvpoly_poly_lem_152 a i l y hl hy
      intro y' hy'
      have := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) (matrixLinearDef_240 i l y' hl hy')
      rw [h_step_hyp_2834, norm_eq_lem_310] at this
      exact this
    obtain ⟨a', ha'⟩ : ∃ a' : Fin (N + 1) → ℂ, a' = ((m : ℂ))⁻¹ • a := ⟨_, rfl⟩
    have h_step_hyp_6448 : ∀ i l, sumDef_104 f a i l = (m : ℂ) • sumDef_104 f a' i l := by
      intro i l; funext y
      have h_step_hyp_13410 : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      simp only [sumDef_104, ha', Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have h_lt_hyp_1426 : ‖((m : ℂ))‖ = m := by rw [Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have h_step_hyp_29198 : IsMatrixLinearLePred70 D t B k (sumDef_104 f a') 1 := by
      unfold IsMatrixLinearLePred70 CoreArithmeticNs186; intro i l hl y hy
      have h1 := h_measurable_hyp_90 i l y hl hy
      rw [h_step_hyp_6448, norm_eq_lem_70, h_lt_hyp_1426] at h1
      nlinarith [matrix_linear_eq_zero_lem_1584 D k (sumDef_104 f a' i l) y]
    obtain ⟨v', hv', h_step_hyp_55756⟩ := hA D ι X t h_step_hyp_29232 hn hBC h_step_hyp_10822 Γ Y B h_step_hyp_5480 k k₀ κ (sumDef_104 f a') u₀ h_le_hyp_7338 hBA (h_step_hyp_24984 a')
      h_step_hyp_29198 h_step_hyp_44714 h_step_hyp_27206
    unfold IsMatrixLinearLePred70 CoreArithmeticNs186 at h_step_hyp_55756
    have h_step_hyp_22132 : Real.exp (-(κ : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ; linarith
    have hdiff : ∀ p : MatrixLinearStruct44 D t B, ‖normDef_6 (k₀ + k) (fun i l => u₀ * sumDef_104 f a i l) p -
        normDef_6 (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      intro p
      have hG := congrFun (h_step_hyp_6448 p.1.1 p.1.2.1) p.1.2.2
      simp only [Pi.smul_apply, smul_eq_mul] at hG
      have e : normDef_6 (k₀ + k) (fun i l => u₀ * sumDef_104 f a i l) p - normDef_6 (k₀ + k) (fun _ _ => (m : ℂ) • v') p =
          (m : ℂ) * normDef_6 (k₀ + k) (fun i l => u₀ * sumDef_104 f a' i l - v') p := by
        unfold normDef_6
        simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (u₀ p.1.2.2 * ((√(matrixMatrixDef_4 D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ)) * hG
      rw [e, norm_mul, h_lt_hyp_1426, norm_eq_lem_310]
      exact mul_le_mul_of_nonneg_left (h_step_hyp_55756 _ _ p.2.1 _ p.2.2) hm0.le
    have hvb : ∀ p : MatrixLinearStruct44 D t B, ‖normDef_6 (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ ‖∑ j, a j • g j‖ + m := by
      intro p
      have h1 := hdiff p
      have h2 := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) p
      rw [h_step_hyp_2834] at h2
      have h3 := norm_sub_norm_le (normDef_6 (k₀ + k) (fun i l => u₀ * sumDef_104 f a i l) p)
        (normDef_6 (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
      have h4 : m * Real.exp (-(κ : ℝ)) ≤ m := by nlinarith
      have h5 := norm_le_insert' (normDef_6 (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
        (normDef_6 (k₀ + k) (fun i l => u₀ * sumDef_104 f a i l) p)
      rw [norm_sub_rev] at h5
      linarith
    refine ⟨normDef_20 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb, (h_submodule_mem_hyp_26 _).mpr ⟨(m : ℂ) • v', matrix_linear_prop_lem_2474 hv' _,
      fun p => rfl⟩, ?_⟩
    have hnorm : ‖∑ j, a j • g j - normDef_20 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro p
      rw [BoundedContinuousFunction.sub_apply, matrix_linear_eq_of_norm_lem_30, h_step_hyp_2834]
      exact hdiff p
    have h_tot_deg_le_hyp_6 : (((min N d₀ : ℕ) : ℝ) + 2) ≤ (d₀ : ℝ) + 2 := by
      have : ((min N d₀ : ℕ) : ℝ) ≤ d₀ := by exact_mod_cast min_le_right N d₀
      linarith
    have has_deriv_eq_lem_62 : (0 : ℝ) < (d₀ : ℝ) + 2 := by positivity
    have h_exp_hyp_114 : Real.exp P * Real.exp (-(κ : ℝ)) ≤ ((d₀ : ℝ) + 2)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_log has_deriv_eq_lem_62, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (((min N d₀ : ℕ) : ℝ) + 2) * ‖∑ j, a j • g j - normDef_20 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖
        ≤ ((d₀ : ℝ) + 2) * (m * Real.exp (-(κ : ℝ))) :=
          mul_le_mul h_tot_deg_le_hyp_6 hnorm (norm_nonneg _) has_deriv_eq_lem_62.le
      _ = ((d₀ : ℝ) + 2) * (Real.exp P * Real.exp (-(κ : ℝ))) * ‖∑ j, a j • g j‖ := by rw [hm]; ring
      _ ≤ ((d₀ : ℝ) + 2) * ((d₀ : ℝ) + 2)⁻¹ * ‖∑ j, a j • g j‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left h_exp_hyp_114 has_deriv_eq_lem_62.le
      _ = ‖∑ j, a j • g j‖ := by rw [mul_inv_cancel₀ has_deriv_eq_lem_62.ne', one_mul]
  have h_le_hyp_1910 := h_step_hyp_60874 (MatrixLinearStruct44 D t B →ᵇ ℂ) U V (min N d₀) h_finrank_hyp_66 h_step_hyp_1224
  have h_lin_indep_not_hyp : ¬ LinearIndependent ℂ g := by
    intro hli
    have hmem : ∀ j, g j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span (Set.mem_range_self j)
    have h_lin_indep_hyp_58 : LinearIndependent ℂ (fun j => (⟨g j, hmem j⟩ : U)) := LinearIndependent.of_comp U.subtype hli
    have h1 := h_lin_indep_hyp_58.cardinal_le_rank
    rw [Cardinal.mk_fin] at h1
    have h2 := h1.trans h_le_hyp_1910
    have h3 : N + 1 ≤ min N d₀ := by exact_mod_cast h2
    omega
  obtain ⟨a, ha0, j, hj⟩ := Fintype.not_linearIndependent_iff.mp h_lin_indep_not_hyp
  refine ⟨a, fun h => hj (by rw [h]; rfl), ?_⟩
  unfold CoreArithmeticNs186
  intro i l hl y hy
  have witt_subspace_eq_zero_lem_174 : ∀ y' ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * sumDef_104 f a i l) y' ≤ 0 := by
    intro y' hy'
    have h1 : (∑ j, a j • g j) (matrixLinearDef_240 i l y' hl hy') = 0 := by rw [ha0]; rfl
    rw [h_step_hyp_2834] at h1
    have h2 := norm_eq_lem_310 (k₀ + k) (fun i l => u₀ * sumDef_104 f a i l) (matrixLinearDef_240 i l y' hl hy')
    rw [h1, norm_zero] at h2
    exact le_of_eq h2.symm
  have h1 := polynomial_rings_le_of_mvpoly_poly_lem_152 a i l y hl hy 0 witt_subspace_eq_zero_lem_174
  rw [mul_zero] at h1
  have h2 : norm_integral_eq_of_measurable_lem D k (sumDef_104 f a i l) y = 0 := le_antisymm h1 (matrix_linear_eq_zero_lem_1584 _ _ _ _)
  unfold norm_integral_eq_of_measurable_lem at h2
  have hsq : 0 < √(matrixMatrixDef_4 D y ^ k) := Real.sqrt_pos.mpr (pow_pos (h_step_hyp_9926 y (matrix_linear_le_lem_1792 hy)) k)
  have h3 : ‖sumDef_104 f a i l y‖ = 0 := (mul_eq_zero.mp h2).resolve_right hsq.ne'
  rw [norm_eq_zero] at h3
  simpa [sumDef_104, Finset.sum_apply] using h3

end PureShimura.MatrixLinearNs1676
