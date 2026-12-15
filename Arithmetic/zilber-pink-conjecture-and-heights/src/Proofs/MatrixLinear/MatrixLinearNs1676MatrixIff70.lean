import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearProducts
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676
open Matrix Complex
open W hiding IsPolynomialRingsEqPred1054 ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open CoreArithmeticNs3740 hiding IsCoprimeMemPred4 IsMeasurableAbsEqZeroPred IsMatrixLinearExistsPred560 IsLinIndepExistsPred22 IsMatrixLinearEqPred862 IsMatrixLinearExistsPred36
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 ConvexMeasureNs412)

theorem matrix_iff_lem_70 {m : ℕ} : artin_galois_iff_lem_86 (1 : CoreArithmeticNs1920 m ℚ) = 1 := by
  unfold artin_galois_iff_lem_86; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem matrix_linear_iff_lem_488 {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 1) ↔ y ∈ D.X := by
  simp [SchemesCurvesNs450, matrix_iff_lem_70]

theorem matrix_linear_le_lem_350 {D : PolynomialRingsNs280} {l : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : y ∈ D.X := by
  simp only [SchemesCurvesNs450, Set.mem_setOf_eq] at h; exact h.1

theorem matrix_linear_le_lem_2444 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ matrixMatrixDef_4 D y := by
  unfold CombinatoricsGraphNs1064.matrixMatrixDef_4; exact norm_nonneg _

theorem matrix_linear_eq_zero_lem_1386 (D : PolynomialRingsNs280) (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ norm_integral_eq_of_measurable_lem D k f y := by
  unfold norm_integral_eq_of_measurable_lem; positivity

theorem matrix_linear_eq_zero_lem_970 (D : PolynomialRingsNs280) (k : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : norm_integral_eq_of_measurable_lem D k 0 y = 0 := by
  unfold norm_integral_eq_of_measurable_lem; simp

theorem matrix_linear_le_lem_1062 (D : PolynomialRingsNs280) (k : ℕ) (f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) :
    norm_integral_eq_of_measurable_lem D k (f - g) y ≤ norm_integral_eq_of_measurable_lem D k f y + norm_integral_eq_of_measurable_lem D k g y := by
  unfold norm_integral_eq_of_measurable_lem; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)

theorem matrix_linear_le_lem_808 (D : PolynomialRingsNs280) (k : ℕ) (f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) :
    norm_integral_eq_of_measurable_lem D k (f + g) y ≤ norm_integral_eq_of_measurable_lem D k f y + norm_integral_eq_of_measurable_lem D k g y := by
  unfold norm_integral_eq_of_measurable_lem; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem norm_eq_lem_242 (D : PolynomialRingsNs280) (k : ℕ) (c : ℂ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) :
    norm_integral_eq_of_measurable_lem D k (c • f) y = ‖c‖ * norm_integral_eq_of_measurable_lem D k f y := by
  unfold norm_integral_eq_of_measurable_lem; rw [Pi.smul_apply, norm_smul]; ring

theorem matrix_linear_eq_lem_5634 (D : PolynomialRingsNs280) (a b : ℕ) (f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) :
    norm_integral_eq_of_measurable_lem D (a + b) (f * g) y = norm_integral_eq_of_measurable_lem D a f y * norm_integral_eq_of_measurable_lem D b g y := by
  unfold norm_integral_eq_of_measurable_lem
  rw [Pi.mul_apply, norm_mul, pow_add, Real.sqrt_mul (pow_nonneg (matrix_linear_le_lem_2444 D y) a)]; ring

theorem matrix_linear_eq_lem_14006 {D : PolynomialRingsNs280} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) (hg : D.ComplexAnalyticNs154 g) : D.ComplexAnalyticNs154 (f + g) := by
  unfold PolynomialRingsNs280.ComplexAnalyticNs154 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp only [Pi.add_apply, e y hy, e' y hy]⟩

theorem matrix_linear_eq_lem_11088 {D : PolynomialRingsNs280} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) (hg : D.ComplexAnalyticNs154 g) : D.ComplexAnalyticNs154 (f - g) := by
  unfold PolynomialRingsNs280.ComplexAnalyticNs154 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ - ψ, hφ.sub hψ, fun y hy => by simp only [Pi.sub_apply, e y hy, e' y hy]⟩

theorem matrix_linear_eq_lem_1380 {D : PolynomialRingsNs280} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) (hg : D.ComplexAnalyticNs154 g) : D.ComplexAnalyticNs154 (f * g) := by
  unfold PolynomialRingsNs280.ComplexAnalyticNs154 at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp only [Pi.mul_apply, e y hy, e' y hy]⟩

theorem matrix_linear_eq_lem_10204 {D : PolynomialRingsNs280} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) (c : ℂ) : D.ComplexAnalyticNs154 (c • f) := by
  unfold PolynomialRingsNs280.ComplexAnalyticNs154 at *
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨c • φ, hφ.const_smul c, fun y hy => by simp only [Pi.smul_apply, e y hy]⟩

theorem norm_exists_lem_86 {D : PolynomialRingsNs280} : D.ComplexAnalyticNs154 (0 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) := by
  unfold PolynomialRingsNs280.ComplexAnalyticNs154
  exact ⟨0, differentiableOn_const 0, fun y _ => rfl⟩

theorem norm_exists_lem_186 {m : ℕ} {S : Set (IsPolynomialRingsEqPred490 m ℝ)} {f g : IsPolynomialRingsEqPred490 m ℝ → ℂ}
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

theorem norm_exists_lem_232 {m : ℕ} {S : Set (IsPolynomialRingsEqPred490 m ℝ)} {g : IsPolynomialRingsEqPred490 m ℝ → ℂ}
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖-g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hg
  exact ⟨C, j, fun y hy => by rw [norm_neg]; exact h y hy⟩

theorem norm_exists_lem_4 {m : ℕ} {S : Set (IsPolynomialRingsEqPred490 m ℝ)} {f g : IsPolynomialRingsEqPred490 m ℝ → ℂ}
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

theorem norm_exists_lem_46 {m : ℕ} {S : Set (IsPolynomialRingsEqPred490 m ℝ)} {f : IsPolynomialRingsEqPred490 m ℝ → ℂ} (c : ℂ)
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖c * f y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  refine ⟨‖c‖ * C, j, fun y hy => ?_⟩
  rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg c)

theorem matrix_linear_prop_lem_1496 {D : PolynomialRingsNs280} {l : CoreArithmeticNs1920 D.n ℚ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : CoreArithmeticNs3740.TensorLiouvilleNs16 D l f) (hg : CoreArithmeticNs3740.TensorLiouvilleNs16 D l g) :
    CoreArithmeticNs3740.TensorLiouvilleNs16 D l (f + g) := by
  unfold CoreArithmeticNs3740.TensorLiouvilleNs16 at *
  exact ⟨matrix_linear_eq_lem_14006 hf.1 hg.1, norm_exists_lem_186 hf.2 hg.2⟩

theorem matrix_linear_prop_lem_814 {D : PolynomialRingsNs280} {l : CoreArithmeticNs1920 D.n ℚ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : CoreArithmeticNs3740.TensorLiouvilleNs16 D l f) (hg : CoreArithmeticNs3740.TensorLiouvilleNs16 D l g) :
    CoreArithmeticNs3740.TensorLiouvilleNs16 D l (f - g) := by
  unfold CoreArithmeticNs3740.TensorLiouvilleNs16 at *
  refine ⟨matrix_linear_eq_lem_11088 hf.1 hg.1, ?_⟩
  obtain ⟨C, j, h⟩ := norm_exists_lem_186 hf.2 (norm_exists_lem_232 hg.2)
  exact ⟨C, j, fun y hy => by simpa [sub_eq_add_neg] using h y hy⟩

theorem matrix_linear_prop_lem_1702 {D : PolynomialRingsNs280} {l : CoreArithmeticNs1920 D.n ℚ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : CoreArithmeticNs3740.TensorLiouvilleNs16 D l f) (hg : CoreArithmeticNs3740.TensorLiouvilleNs16 D l g) :
    CoreArithmeticNs3740.TensorLiouvilleNs16 D l (f * g) := by
  unfold CoreArithmeticNs3740.TensorLiouvilleNs16 at *
  exact ⟨matrix_linear_eq_lem_1380 hf.1 hg.1, norm_exists_lem_4 hf.2 hg.2⟩

theorem matrix_linear_prop_lem_1760 {D : PolynomialRingsNs280} {l : CoreArithmeticNs1920 D.n ℚ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : CoreArithmeticNs3740.TensorLiouvilleNs16 D l f) (c : ℂ) :
    CoreArithmeticNs3740.TensorLiouvilleNs16 D l (c • f) := by
  unfold CoreArithmeticNs3740.TensorLiouvilleNs16 at *
  exact ⟨matrix_linear_eq_lem_10204 hf.1 c, norm_exists_lem_46 c hf.2⟩

theorem matrix_linear_eq_lem_3286 {D : PolynomialRingsNs280} {l : CoreArithmeticNs1920 D.n ℚ} : CoreArithmeticNs3740.TensorLiouvilleNs16 D l (0 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) := by
  unfold CoreArithmeticNs3740.TensorLiouvilleNs16
  exact ⟨norm_exists_lem_86, 0, 0, fun y _ => by simp⟩

theorem matrix_linear_eq_lem_9966 {D : PolynomialRingsNs280} {u : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hu : CoreArithmeticNs3740.TensorLiouvilleNs16 D 1 u) (l : CoreArithmeticNs1920 D.n ℚ) : CoreArithmeticNs3740.TensorLiouvilleNs16 D l u := by
  unfold CoreArithmeticNs3740.TensorLiouvilleNs16 at *
  obtain ⟨h1, C, j, h⟩ := hu
  exact ⟨h1, C, j, fun y hy => h y (matrix_linear_iff_lem_488.mpr (matrix_linear_le_lem_350 hy))⟩

theorem matrix_linear_eq_lem_7204 {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {K : ℕ} {v : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (core_arithmetic_eq_lem_15176 : CoreArithmeticStepNs2 D Γ 1 K v)
    {γ : matrixLinearDef_768 D.n} (hγ : γ ∈ Γ) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) : v (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ K * v y := by
  unfold CoreArithmeticStepNs2 at core_arithmetic_eq_lem_15176
  exact core_arithmetic_eq_lem_15176.2 γ hγ (by rw [mul_one, one_mul]) y (matrix_linear_iff_lem_488.mpr hy)

theorem matrix_linear_prop_lem_200 {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {K : ℕ} {v : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (core_arithmetic_eq_lem_15176 : CoreArithmeticStepNs2 D Γ 1 K v) :
    CoreArithmeticNs3740.TensorLiouvilleNs16 D 1 v := by
  unfold CoreArithmeticStepNs2 at core_arithmetic_eq_lem_15176; exact core_arithmetic_eq_lem_15176.1

theorem matrix_linear_prop_lem_600 {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {K : ℕ} {v w : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
    (core_arithmetic_eq_lem_15176 : CoreArithmeticStepNs2 D Γ 1 K v) (hw : CoreArithmeticStepNs2 D Γ 1 K w) : CoreArithmeticStepNs2 D Γ 1 K (v + w) := by
  unfold CoreArithmeticStepNs2
  refine ⟨matrix_linear_prop_lem_1496 (matrix_linear_prop_lem_200 core_arithmetic_eq_lem_15176) (matrix_linear_prop_lem_200 hw), fun γ hγ _ y hy => ?_⟩
  have hy' := matrix_linear_iff_lem_488.mp hy
  simp only [Pi.add_apply]
  rw [matrix_linear_eq_lem_7204 core_arithmetic_eq_lem_15176 hγ hy', matrix_linear_eq_lem_7204 hw hγ hy']; ring

theorem matrix_linear_prop_lem_356 {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {K : ℕ} {v : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
    (core_arithmetic_eq_lem_15176 : CoreArithmeticStepNs2 D Γ 1 K v) (c : ℂ) : CoreArithmeticStepNs2 D Γ 1 K (c • v) := by
  unfold CoreArithmeticStepNs2
  refine ⟨matrix_linear_prop_lem_1760 (matrix_linear_prop_lem_200 core_arithmetic_eq_lem_15176) c, fun γ hγ _ y hy => ?_⟩
  have hy' := matrix_linear_iff_lem_488.mp hy
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [matrix_linear_eq_lem_7204 core_arithmetic_eq_lem_15176 hγ hy']; ring

theorem matrix_linear_le_lem_686 {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {K : ℕ} : CoreArithmeticStepNs2 D Γ 1 K (0 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) := by
  unfold CoreArithmeticStepNs2
  exact ⟨matrix_linear_eq_lem_3286, fun γ _ _ y _ => by simp⟩

theorem matrix_linear_eq_lem_4398 {D : PolynomialRingsNs280} {Z Z' : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : Z ≤ Z') (hT : MatrixLinearReductionNs D Z y) : MatrixLinearReductionNs D Z' y := by
  unfold MatrixLinearReductionNs at *
  refine ⟨hT.1, fun a ha => ?_⟩
  have h1 := hT.2 a ha
  have IsConvexMeasureExistsPred82 : (Z : ℝ) ≤ Z' := by exact_mod_cast h
  have h_diff_hyp : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  rcases le_or_gt (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a)) 0 with hq | hq
  · nlinarith
  · nlinarith

theorem matrix_linear_prop_lem_1448 {D : PolynomialRingsNs280} {y₀ : IsPolynomialRingsEqPred490 D.n ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {η : ℝ} {T T' : ℕ}
    {l : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {x : IsPolynomialRingsEqPred490 D.n ℝ} (h : IsMatrixLinearExistsPred494 D y₀ t η T l x) (hT : T ≤ T') : IsMatrixLinearExistsPred494 D y₀ t η T' l x := by
  unfold IsMatrixLinearExistsPred494 IsMultiplicativeSpectrumPoint at *
  obtain ⟨⟨h_step_hyp_7972, artin_galois_eq_lem_3870, N, hN, hcx⟩, h2, h3⟩ := h
  exact ⟨⟨matrix_linear_eq_lem_4398 hT h_step_hyp_7972, artin_galois_eq_lem_3870, N, le_trans hN hT, hcx⟩, h2, h3⟩

theorem matrix_linear_prop_lem_1260 {D : PolynomialRingsNs280} {y₀ : IsPolynomialRingsEqPred490 D.n ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {η : ℝ} {Γ : Subgroup (matrixLinearDef_768 D.n)}
    {B T T' k : ℕ} {f : CoreArithmeticNs1898 D} (hT : WittSubspaceNs580 D y₀ t η Γ B T k f) (h : T' ≤ T) : WittSubspaceNs580 D y₀ t η Γ B T' k f := by
  unfold WittSubspaceNs580 at *
  exact ⟨hT.1, fun l x hl hx => hT.2 l x hl (matrix_linear_prop_lem_1448 hx h)⟩

theorem matrix_linear_eq_lem_13000 {D : PolynomialRingsNs280} {y₀ : IsPolynomialRingsEqPred490 D.n ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {η : ℝ} {Γ : Subgroup (matrixLinearDef_768 D.n)}
    {B T k k₀ : ℕ} {f : CoreArithmeticNs1898 D} {u : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hT : WittSubspaceNs580 D y₀ t η Γ B T k f) (hu : CoreArithmeticStepNs2 D Γ 1 k₀ u) :
    WittSubspaceNs580 D y₀ t η Γ B T (k₀ + k) (fun i l => u * f i l) := by
  unfold WittSubspaceNs580 CoreArithmeticNs186 at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨matrix_linear_prop_lem_1702 (matrix_linear_eq_lem_9966 (matrix_linear_prop_lem_200 hu) l) (h1 i l hl y hy).1, fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · have e1 := matrix_linear_eq_lem_7204 hu hγ (matrix_linear_le_lem_350 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.mul_apply]
    rw [e1, e2]; ring
  · simp only [Pi.mul_apply]
    rw [h2 l x hl hx]

theorem matrix_linear_eq_lem_1892 {D : PolynomialRingsNs280} {y₀ : IsPolynomialRingsEqPred490 D.n ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {η : ℝ} {Γ : Subgroup (matrixLinearDef_768 D.n)}
    {B T K : ℕ} {F : CoreArithmeticNs1898 D} {v : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hT : WittSubspaceNs580 D y₀ t η Γ B T K F) (core_arithmetic_eq_lem_15176 : CoreArithmeticStepNs2 D Γ 1 K v) (c : ℂ) :
    WittSubspaceNs580 D y₀ t η Γ B T K (fun i l => c • (F i l - v)) := by
  unfold WittSubspaceNs580 CoreArithmeticNs186 at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨matrix_linear_prop_lem_1760 (matrix_linear_prop_lem_814 (h1 i l hl y hy).1 (matrix_linear_eq_lem_9966 (matrix_linear_prop_lem_200 core_arithmetic_eq_lem_15176) l)) c,
    fun γ hγ => ?_⟩, fun l x hl hx => ?_⟩
  · have e1 := matrix_linear_eq_lem_7204 core_arithmetic_eq_lem_15176 hγ (matrix_linear_le_lem_350 hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [e1, e2]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [h2 l x hl hx]

theorem matrix_eq_lem_1518 (D : PolynomialRingsNs280) : D.MatrixLinearNs62 D 1 := by
  unfold PolynomialRingsNs280.MatrixLinearNs62 PolynomialRingsNs280.Hom
  refine ⟨by simp [Matrix.rank_one], rfl, fun x => by simp, fun y hy => ?_⟩
  rw [show ((1 : CoreArithmeticNs1920 D.n ℚ).map (Rat.cast : ℚ → ℝ)) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one,
    Matrix.one_mulVec]
  exact hy

theorem matrix_exp_le_lem {D : PolynomialRingsNs280} : IsMatrixMatrixExistsPred24 1 (1 : CoreArithmeticNs1920 D.n ℚ) := by
  refine ⟨1, one_pos, le_rfl, fun i j => ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem exp_le_lem_582 (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h1 := Real.add_one_le_exp x
  have h : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-x)]

theorem exp_le_lem_252 (m : ℕ) : Real.exp (-(m : ℝ)) ≤ (2⁻¹ : ℝ) ^ m := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h1 : Real.exp (-1) ≤ 2⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) h2
  calc Real.exp (-(m : ℝ)) = Real.exp (-1) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 m

theorem exp_le_lem_388 (κ : ℕ) : (2⁻¹ : ℝ) ^ (2 * κ) ≤ Real.exp (-(κ : ℝ)) := by
  have h4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
  have h1 : (2⁻¹ : ℝ) ^ 2 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    calc (2⁻¹ : ℝ) ^ 2 = 4⁻¹ := by norm_num
      _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) h4
  calc (2⁻¹ : ℝ) ^ (2 * κ) = ((2⁻¹ : ℝ) ^ 2) ^ κ := pow_mul _ _ _
    _ ≤ (Real.exp (-1)) ^ κ := pow_le_pow_left₀ (by positivity) h1 κ
    _ = Real.exp (-(κ : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem exp_le_lem_364 (cS κ : ℕ) : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) +
    2 * (((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ))) ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
  have hx : ((2 * κ + 2 * cS + 3 : ℕ) : ℝ) = ((2 * κ : ℕ) : ℝ) + ((2 * cS + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [hx, neg_add, Real.exp_add]
  have ha : Real.exp (-((2 * κ : ℕ) : ℝ)) ≤ (2⁻¹ : ℝ) ^ (2 * κ) := exp_le_lem_252 (2 * κ)
  have hb := exp_le_lem_582 ((2 * cS + 3 : ℕ) : ℝ)
  have ha0 := (Real.exp_pos (-((2 * κ : ℕ) : ℝ))).le
  have polynomial_rings_eq_lem_496 := (Real.exp_pos (-((2 * cS + 3 : ℕ) : ℝ))).le
  have hm := mul_le_mul_of_nonneg_left hb ha0
  push_cast at ha ha0 polynomial_rings_eq_lem_496 hb hm ⊢
  nlinarith

theorem matrix_linear_le_lem_2402 (W k k₀ κ cS cont_deriv_norm_eq_lem_4 : ℕ) :
    (W + (k₀ + k) + (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4 + 2) ^ cS ≤
      (W + k + k₀ + κ + 2) ^ ((2 * cS + 10) * (cont_deriv_norm_eq_lem_4 + 2) * (cS + 1)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = W + k + k₀ + κ + 2 := ⟨_, rfl⟩
  rw [← hs]
  have det_eq_lem_132 : 2 ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have hb : W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2 ≤ (2 * cS + 8) * s := by
    have : cS * 2 ≤ cS * s := Nat.mul_le_mul_left _ det_eq_lem_132
    nlinarith
  have hA' : 2 * cS + 8 ≤ s ^ (2 * cS + 8) :=
    le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left det_eq_lem_132 _)
  have hb' : W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2 ≤ s ^ (2 * cS + 9) := by
    calc _ ≤ (2 * cS + 8) * s := hb
      _ ≤ s ^ (2 * cS + 8) * s := Nat.mul_le_mul_right _ hA'
      _ = s ^ (2 * cS + 9) := (pow_succ s _).symm
  have IsConvexMeasureExistsPred82 : (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4 ≤ s ^ ((2 * cS + 9) * (cont_deriv_norm_eq_lem_4 + 1)) := by
    calc _ ≤ (s ^ (2 * cS + 9)) ^ cont_deriv_norm_eq_lem_4 := Nat.pow_le_pow_left hb' cont_deriv_norm_eq_lem_4
      _ = s ^ ((2 * cS + 9) * cont_deriv_norm_eq_lem_4) := (pow_mul s _ cont_deriv_norm_eq_lem_4).symm
      _ ≤ _ := Nat.pow_le_pow_right hs1 (Nat.mul_le_mul_left _ (Nat.le_succ cont_deriv_norm_eq_lem_4))
  have artin_galois_eq_lem_7136 : s ≤ s ^ ((2 * cS + 9) * (cont_deriv_norm_eq_lem_4 + 1)) := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ _ := Nat.pow_le_pow_right hs1 (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hsum : W + (k₀ + k) + (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4 + 2 ≤
      s ^ ((2 * cS + 9) * (cont_deriv_norm_eq_lem_4 + 1) + 1) := by
    have h1 : W + (k₀ + k) + 2 ≤ s := by omega
    have h2 : s ^ ((2 * cS + 9) * (cont_deriv_norm_eq_lem_4 + 1)) * 2 ≤ s ^ ((2 * cS + 9) * (cont_deriv_norm_eq_lem_4 + 1)) * s := Nat.mul_le_mul_left _ det_eq_lem_132
    rw [pow_succ]; omega
  have matrix_linear_eq_lem_5150 : ((2 * cS + 9) * (cont_deriv_norm_eq_lem_4 + 1) + 1) * cS ≤ (2 * cS + 10) * (cont_deriv_norm_eq_lem_4 + 2) * (cS + 1) := by
    have e1 : (2 * cS + 9) * (cont_deriv_norm_eq_lem_4 + 1) + 1 ≤ (2 * cS + 10) * (cont_deriv_norm_eq_lem_4 + 2) := by nlinarith
    exact Nat.mul_le_mul e1 (Nat.le_succ cS)
  calc _ ≤ (s ^ ((2 * cS + 9) * (cont_deriv_norm_eq_lem_4 + 1) + 1)) ^ cS := Nat.pow_le_pow_left hsum cS
    _ = s ^ (((2 * cS + 9) * (cont_deriv_norm_eq_lem_4 + 1) + 1) * cS) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hs1 matrix_linear_eq_lem_5150

theorem matrix_linear_eq_lem_12856 : IsMatrixLinearEqPred1150 := by
  intro hS hD η hη D₀ y₀ t₀ h_eq_hyp_4572 n
  obtain ⟨cS, τS, -, hS'⟩ := hS η hη D₀ y₀ t₀ h_eq_hyp_4572 n
  obtain ⟨cont_deriv_norm_eq_lem_4, hD'⟩ := hD n
  refine ⟨(2 * cS + 10) * (cont_deriv_norm_eq_lem_4 + 2) * (cS + 1), (), trivial, ?_⟩
  intro D ι X t h_step_hyp_29232 hn hBC h_step_hyp_10822 Γ Y B h_step_hyp_5480 k k₀ κ f u₀ hk₀ hB hT h_step_hyp_41426 h_ne_zero_hyp_810 h_step_hyp_27206
  have diff_det_eq_of_matrix_lem_6 : |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ (X : ℤ) := by unfold IsMatrixPrimeNormExistsPred4 at hBC; exact hBC.2.2.2.2.1
  have h_step_hyp_3686 := hD' D X hn h_step_hyp_29232 diff_det_eq_of_matrix_lem_6
  have hSc := hS' D ι X t h_step_hyp_29232 hn hBC h_step_hyp_10822 Γ Y B h_step_hyp_5480
  have h_step_hyp_61688 : cS + 1 ≤ (2 * cS + 10) * (cont_deriv_norm_eq_lem_4 + 2) * (cS + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have core_arithmetic_exists_lem_758 : 0 < k₀ := by omega
  have hK : 0 < k₀ + k := by omega
  have h_le_hyp_15204 : cS ≤ k₀ + k := by omega
  have hsB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  have h_exists_hyp_268 : ∀ (K κ' : ℕ) (C : ℝ) (w : IsPolynomialRingsEqPred490 D.n ℝ → ℂ), 0 < K → 1 ≤ C → CoreArithmeticStepNs2 D Γ 1 K w →
      (∀ y ∈ D.X, norm_integral_eq_of_measurable_lem D K w y ≤ C) → ∀ y ∈ D.X, ¬ MatrixLinearReductionNs D ((X + Y + 1 + K + κ' + 2) ^ cont_deriv_norm_eq_lem_4) y →
        norm_integral_eq_of_measurable_lem D K w y ≤ C * Real.exp (-(κ' : ℝ)) := by
    intro K κ' C w hK0 hC hw hwb y hy h_step_hyp_7972
    have val_fld_5594 : 0 < C := by linarith
    have prop_fld_2238 : ‖((C : ℂ))⁻¹‖ = C⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg val_fld_5594.le]
    have hb : ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 1), norm_integral_eq_of_measurable_lem D K ((C : ℂ)⁻¹ • w) y ≤ 1 := by
      intro y hy
      rw [norm_eq_lem_242, prop_fld_2238]
      exact (inv_mul_le_iff₀ val_fld_5594).mpr (by linarith [hwb y (matrix_linear_iff_lem_488.mp hy)])
    have := h_step_hyp_3686 Γ Y 1 1 K κ' ((C : ℂ)⁻¹ • w) h_step_hyp_5480 (matrix_eq_lem_1518 D) (mul_one _) matrix_exp_le_lem hK0
      (matrix_linear_prop_lem_356 hw _) hb y (matrix_linear_iff_lem_488.mpr hy) h_step_hyp_7972
    rw [norm_eq_lem_242, prop_fld_2238] at this
    exact (inv_mul_le_iff₀ val_fld_5594).mp this
  have h_not_hyp_182 : ∀ y, ¬ MatrixLinearReductionNs D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4) y →
      ¬ MatrixLinearReductionNs D ((X + Y + 1 + k₀ + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4) y := by
    intro y h h'
    exact h (matrix_linear_eq_lem_4398 (Nat.pow_le_pow_left (by omega) _) h')
  have h_step_hyp_29198 : ∀ i l, SchemesCurvesNs922 D B (t i) l → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D k (f i l) y ≤ 1 := by
    unfold IsMatrixLinearLePred70 CoreArithmeticNs186 at h_step_hyp_41426; exact h_step_hyp_41426
  have h_ideal_mem_hyp_64 : ∀ i l, SchemesCurvesNs922 D B (t i) l → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f i l) y ≤ 1 := by
    intro i l hl y hy
    rw [matrix_linear_eq_lem_5634]
    have a := h_step_hyp_27206 y (matrix_linear_le_lem_350 hy)
    have b := h_step_hyp_29198 i l hl y hy
    have c0 := matrix_linear_eq_zero_lem_1386 D k₀ u₀ y
    have c1 := matrix_linear_eq_zero_lem_1386 D k (f i l) y
    nlinarith
  have h_step_hyp_2866 : ∀ i l, SchemesCurvesNs922 D B (t i) l → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l),
      ¬ MatrixLinearReductionNs D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4) y →
        norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := by
    intro i l hl y hy h_step_hyp_7972
    rw [matrix_linear_eq_lem_5634]
    have a := h_exists_hyp_268 k₀ (2 * κ + 2 * cS + 3) 1 u₀ core_arithmetic_exists_lem_758 le_rfl h_ne_zero_hyp_810 h_step_hyp_27206 y (matrix_linear_le_lem_350 hy) (h_not_hyp_182 y h_step_hyp_7972)
    have b := h_step_hyp_29198 i l hl y hy
    have c1 := matrix_linear_eq_zero_lem_1386 D k (f i l) y
    rw [one_mul] at a
    calc norm_integral_eq_of_measurable_lem D k₀ u₀ y * norm_integral_eq_of_measurable_lem D k (f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) * 1 :=
          mul_le_mul a b c1 (Real.exp_pos _).le
      _ = _ := mul_one _
  have h_step_hyp_8726 : WittSubspaceNs580 D (coreArithmeticDef_224 ι y₀) t η Γ B (B ^ cS) (k₀ + k) (fun i l => u₀ * f i l) :=
    matrix_linear_eq_lem_13000 (matrix_linear_prop_lem_1260 hT (Nat.pow_le_pow_right hsB (by omega))) h_ne_zero_hyp_810
  have h_step_hyp_11636 : (X + Y + (k₀ + k) + (X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4 + 2) ^ cS ≤ B :=
    le_trans (matrix_linear_le_lem_2402 (X + Y) k k₀ κ cS cont_deriv_norm_eq_lem_4) hB
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have PolynomialRingsNs1206 : 0 ≤ E := by rw [hE]; positivity
  have hnum : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) + 2 * E ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
    rw [hE]; exact exp_le_lem_364 cS κ
  have key : ∀ j, j ≤ 2 * κ → ∃ v, CoreArithmeticStepNs2 D Γ 1 (k₀ + k) v ∧
      (∀ i l, SchemesCurvesNs922 D B (t i) l → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f i l - v) y ≤ (2⁻¹ : ℝ) ^ j) ∧
      (∀ y ∈ D.X, ¬ MatrixLinearReductionNs D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4) y →
        norm_integral_eq_of_measurable_lem D (k₀ + k) v y ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * E) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, matrix_linear_le_lem_686, fun i l hl y hy => ?_, fun y _ _ => ?_⟩
      · rw [sub_zero, pow_zero]; exact h_ideal_mem_hyp_64 i l hl y hy
      · rw [matrix_linear_eq_zero_lem_970]; simp
    | succ j ih =>
      intro hj
      obtain ⟨v, core_arithmetic_eq_lem_15176, hv1, matrix_linear_eq_lem_4296⟩ := ih (by omega)
      have h_eq_hyp_1070 := matrix_linear_eq_lem_1892 h_step_hyp_8726 core_arithmetic_eq_lem_15176 ((2 : ℂ) ^ j)
      have h_step_hyp_63388 : IsMatrixLinearLePred70 D t B (k₀ + k) (fun i l => (2 : ℂ) ^ j • (u₀ * f i l - v)) 1 := by
        unfold IsMatrixLinearLePred70 CoreArithmeticNs186
        intro i l hl y hy
        rw [norm_eq_lem_242, norm_pow, Complex.norm_ofNat]
        have := hv1 i l hl y hy
        calc (2 : ℝ) ^ j * norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f i l - v) y ≤ 2 ^ j * (2⁻¹ : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      obtain ⟨u, hu, combinatoricsGraphDef_132, hu2⟩ := hSc (k₀ + k) _ _ h_le_hyp_15204 h_step_hyp_11636 h_eq_hyp_1070 h_step_hyp_63388
      unfold CoreArithmeticNs186 at hu2
      have h_step_hyp_39884 : ∀ y ∈ D.X, ¬ MatrixLinearReductionNs D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4) y →
          norm_integral_eq_of_measurable_lem D (k₀ + k) u y ≤ E := by
        intro y hy h_step_hyp_7972
        rw [hE]
        have hc0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg cS
        exact h_exists_hyp_268 (k₀ + k) (2 * κ + 2 * cS + 3) ((cS : ℝ) + 1) u hK (by linarith) hu
          (fun y hy => by linarith [combinatoricsGraphDef_132 y hy]) y hy h_step_hyp_7972
      have p0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ j := by positivity
      have hn2 : ‖((2 : ℂ)⁻¹) ^ j‖ = (2⁻¹ : ℝ) ^ j := by rw [norm_pow, norm_inv, Complex.norm_ofNat]
      refine ⟨v + ((2 : ℂ)⁻¹) ^ j • u, matrix_linear_prop_lem_600 core_arithmetic_eq_lem_15176 (matrix_linear_prop_lem_356 hu _), fun i l hl y hy => ?_,
        fun y hy h_step_hyp_7972 => ?_⟩
      · by_cases h_step_hyp_7972 : MatrixLinearReductionNs D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4) y
        · have h2 : norm_integral_eq_of_measurable_lem D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y ≤ 1 / 2 := hu2 i l hl y hy h_step_hyp_7972
          have e : (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (-((2 : ℂ)⁻¹) ^ j) * (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
            have : ((2 : ℂ)⁻¹) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
            linear_combination (-(u₀ y * f i l y - v y)) * this
          have hn : norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (2⁻¹ : ℝ) ^ j * norm_integral_eq_of_measurable_lem D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            unfold norm_integral_eq_of_measurable_lem; rw [e, norm_mul, norm_neg, hn2]; ring
          rw [hn, pow_succ]
          exact mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) p0
        · have a := h_step_hyp_2866 i l hl y hy h_step_hyp_7972
          have b := matrix_linear_eq_lem_4296 y (matrix_linear_le_lem_350 hy) h_step_hyp_7972
          have c := h_step_hyp_39884 y (matrix_linear_le_lem_350 hy) h_step_hyp_7972
          have s1 := matrix_linear_le_lem_1062 D (k₀ + k) (u₀ * f i l) (v + ((2 : ℂ)⁻¹) ^ j • u) y
          have s2 := matrix_linear_le_lem_808 D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
          rw [norm_eq_lem_242, hn2] at s2
          have deriv_coeff_nat_deg_le_lem_6 : (2⁻¹ : ℝ) ^ (2 * κ) ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          have witt_subspace_eq_lem_336 : (2⁻¹ : ℝ) ^ j * norm_integral_eq_of_measurable_lem D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
          have core_arithmetic_exists_lem_182 : 0 ≤ (2⁻¹ : ℝ) ^ j * E := mul_nonneg p0 PolynomialRingsNs1206
          nlinarith
      · have b := matrix_linear_eq_lem_4296 y hy h_step_hyp_7972
        have c := h_step_hyp_39884 y hy h_step_hyp_7972
        have s2 := matrix_linear_le_lem_808 D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
        rw [norm_eq_lem_242, hn2] at s2
        have witt_subspace_eq_lem_336 : (2⁻¹ : ℝ) ^ j * norm_integral_eq_of_measurable_lem D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
        rw [pow_succ]
        nlinarith
  obtain ⟨v, core_arithmetic_eq_lem_15176, hv1, -⟩ := key (2 * κ) le_rfl
  refine ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
  unfold IsMatrixLinearLePred70 CoreArithmeticNs186
  intro i l hl y hy
  exact le_trans (hv1 i l hl y hy) (exp_le_lem_388 κ)

end PureShimura.MatrixLinearNs1676
