module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
open scoped NNReal

variable {𝔏 : Type*} [CoreArithmeticExtendNs4 𝔏] {X : Type*} [MetricSpace X]

def IsCardLePred12 (z : FilteredRingGrading 𝔏) : Prop := z.integrable_integral_eq_of_tendsto_lem = 0

def IsCoreArithmeticExistsPred342 (z : FilteredRingGrading 𝔏) : Prop := ∃ a, ConvexMeasureExactNs z a

structure CoreArithmeticNs3676 (𝔏 : Type*) [CoreArithmeticExtendNs4 𝔏] (X : Type*) [MetricSpace X] where
  Z : Set X
  ComplexAnalyticNs18 : Set X
  R : X → FilteredRingGrading 𝔏 → X
  b : FilteredRingGrading 𝔏 → X → ℝ
  val_fld_1920 : ComplexAnalyticNs18 ⊆ Z
  prop_fld_256 : ∀ n ∈ ComplexAnalyticNs18, ∀ z, IsCardLePred12 z → R n z ∈ Z
  prop_fld_2328 : ∀ n ∈ ComplexAnalyticNs18, ∀ z, IsCardLePred12 z → ∀ a, ConvexMeasureExactNs z a → R n z ∈ ComplexAnalyticNs18
  abs_iff_lem_184 : ∀ n ∈ ComplexAnalyticNs18, R n 0 = n
  prop_fld_1100 : ∀ n ∈ ComplexAnalyticNs18, ∀ z z', IsCardLePred12 z → IsCardLePred12 z' → dist (R n z) (R n z') ≤ dist z z'
  prop_fld_1878 : ∀ n ∈ ComplexAnalyticNs18, ∀ n' ∈ ComplexAnalyticNs18, ∀ z, IsCardLePred12 z → dist (R n z) (R n' z) ≤ dist n n'
  prop_fld_974 : ∀ n ∈ ComplexAnalyticNs18, ∀ z, IsCardLePred12 z → dist (R n z) n = norm_integral_eq_of_measurable_lem z
  prop_fld_608 : ∀ n ∈ ComplexAnalyticNs18, ∀ y z, IsCardLePred12 y → IsCardLePred12 z → b y n + tensorLiouvilleDef_126 y z ≤ b y (R n z)
  cmp : ∀ n ∈ ComplexAnalyticNs18, ∀ m ∈ Z, ∀ y, IsCardLePred12 y →
    dist m (R n y) ^ 2 ≤ dist m n ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 - 2 * (b y m - b y n)
  core_arithmetic_le_lem_1526 : ∀ m ∈ Z, ∀ m' ∈ Z, ∀ y y', IsCardLePred12 y → IsCardLePred12 y' →
    |(b y m - b y' m) - (b y m' - b y' m')| ≤ dist y y' * dist m m'
  mvpoly_poly_eq_lem_1076 : ∀ m ∈ Z, b 0 m = 0
  convex_measure_eq_lem_1024 : ∀ m ∈ Z, ∀ (ξ : ℝ≥0) y, IsCardLePred12 y → b (ξ • y) m = ξ * b y m
  val_fld_226 : ∀ n ∈ ComplexAnalyticNs18, ∀ y z, IsCardLePred12 y → IsCardLePred12 z →
    ConcaveOn ℝ (Set.Ici 0) fun s : ℝ => b y (R n (s.toNNReal • z))

namespace CoreArithmeticNs3676

variable (S : CoreArithmeticNs3676 𝔏 X)

def wittSubspaceDef_534 (n : X) (y : FilteredRingGrading 𝔏) (m : X) : ℝ := S.b y m - S.b y n

def defect (n : X) (y z : FilteredRingGrading 𝔏) : ℝ := S.wittSubspaceDef_534 n y (S.R n z) - tensorLiouvilleDef_126 y z

theorem core_arithmetic_le_lem_5044 {z : FilteredRingGrading 𝔏} (hz : IsCardLePred12 z) (t : ℝ≥0) : IsCardLePred12 (t • z) := by
  unfold IsCardLePred12 at *
  rw [FilteredRingGrading.integral_le_lem_12, hz, mul_zero]

theorem prime_le_lem_114 {n : X} (hn : n ∈ S.ComplexAnalyticNs18) {y z : FilteredRingGrading 𝔏} (hy : IsCardLePred12 y) (hz : IsCardLePred12 z) :
    0 ≤ S.defect n y z := by
  have := S.prop_fld_608 n hn y z hy hz
  unfold defect wittSubspaceDef_534
  linarith

theorem convex_measure_le_lem_300 {n : X} (hn : n ∈ S.ComplexAnalyticNs18) {y z : FilteredRingGrading 𝔏} (hy : IsCardLePred12 y) (hz : IsCardLePred12 z)
    {s t : ℝ≥0} (hst : s ≤ t) : S.defect n y (s • z) ≤ S.defect n y (t • z) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun u : ℝ => S.b y (S.R n (u.toNNReal • z)) := ⟨_, rfl⟩
  have h_eq_hyp_8450 : ConcaveOn ℝ (Set.Ici 0) f := hf ▸ S.val_fld_226 n hn y z hy hz
  have hD : ∀ u : ℝ≥0, S.defect n y (u • z) = f u - S.b y n - u * tensorLiouvilleDef_126 y z := by
    intro u
    rw [hf]
    simp only [defect, wittSubspaceDef_534, convex_measure_eq_lem_5064, Real.toNNReal_coe]
  have hpos : ∀ u : ℝ≥0, 0 ≤ f u - S.b y n - u * tensorLiouvilleDef_126 y z := fun u =>
    hD u ▸ S.prime_le_lem_114 hn hy (core_arithmetic_le_lem_5044 hz u)
  rw [hD s, hD t]
  rcases eq_or_lt_of_le hst with h | h
  · rw [h]
  have hst' : (s : ℝ) < t := h
  by_contra hlt
  push_neg at hlt
  have he0 : 0 < (f s - S.b y n - s * tensorLiouvilleDef_126 y z) - (f t - S.b y n - t * tensorLiouvilleDef_126 y z) := by linarith
  have hDs := hpos s
  obtain ⟨T, val_fld_2864, h_tendsto_hyp_58, h_step_hyp_45116⟩ : ∃ T : ℝ, 0 ≤ T ∧ (t : ℝ) < T ∧
      ((t : ℝ) - s) * (f s - S.b y n - s * tensorLiouvilleDef_126 y z) <
        (T - s) * ((f s - S.b y n - s * tensorLiouvilleDef_126 y z) - (f t - S.b y n - t * tensorLiouvilleDef_126 y z)) := by
    set CoreArithmeticNs3580 := f s - S.b y n - s * tensorLiouvilleDef_126 y z
    set e := (f s - S.b y n - s * tensorLiouvilleDef_126 y z) - (f t - S.b y n - t * tensorLiouvilleDef_126 y z)
    have hX : 0 ≤ ((t : ℝ) - s) * CoreArithmeticNs3580 / e := div_nonneg (mul_nonneg (by linarith) hDs) he0.le
    have hXe : ((t : ℝ) - s) * CoreArithmeticNs3580 / e * e = ((t : ℝ) - s) * CoreArithmeticNs3580 := div_mul_cancel₀ _ he0.ne'
    have hpe : 0 < ((t : ℝ) - s) * e := mul_pos (by linarith) he0
    refine ⟨t + ((t : ℝ) - s) * CoreArithmeticNs3580 / e + 1, by positivity, by linarith, ?_⟩
    nlinarith
  have hTs : 0 < T - s := by linarith
  have coeff_ne_zero_of_val_lem : T - s ≠ 0 := hTs.ne'
  have key := h_eq_hyp_8450.2 (Set.mem_Ici.mpr (NNReal.coe_nonneg s)) (Set.mem_Ici.mpr val_fld_2864)
    (div_nonneg (by linarith : (0 : ℝ) ≤ T - t) hTs.le)
    (div_nonneg (by linarith : (0 : ℝ) ≤ t - s) hTs.le)
    (by rw [← add_div, div_eq_one_iff_eq coeff_ne_zero_of_val_lem]; ring :
      (T - t) / (T - s) + (t - s) / (T - s) = 1)
  have hmid : (T - t) / (T - s) * (s : ℝ) + (t - s) / (T - s) * T = t := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff coeff_ne_zero_of_val_lem]
    ring
  simp only [smul_eq_mul] at key
  replace key := key.trans_eq (congrArg f hmid)
  have core_arithmetic_eq_of_matrix_lem_356 : (T - t) * f s + (t - s) * f T ≤ (T - s) * f t := by
    have h1 := mul_le_mul_of_nonneg_left key hTs.le
    have h2 : (T - s) * ((T - t) / (T - s) * f s + (t - s) / (T - s) * f T) =
        (T - t) * f s + (t - s) * f T := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, mul_div_assoc']
      rw [mul_div_cancel_left₀ _ coeff_ne_zero_of_val_lem]
    linarith
  have h_prime_spectrum_val_lt_hyp : S.b y n + T * tensorLiouvilleDef_126 y z ≤ f T := by
    have := hpos T.toNNReal
    rw [Real.coe_toNNReal _ val_fld_2864] at this
    linarith
  have h_supp_finite_hyp_2 := mul_le_mul_of_nonneg_left h_prime_spectrum_val_lt_hyp (by linarith : (0 : ℝ) ≤ t - s)
  nlinarith

def coreArithmeticDef_120 (ConvexMeasureNs1540 : Set (FilteredRingGrading 𝔏)) (n : X) : ℕ → Set X
  | 0 => {n}
  | k + 1 => coreArithmeticDef_120 ConvexMeasureNs1540 n k ∪ {m | ∃ n' ∈ coreArithmeticDef_120 ConvexMeasureNs1540 n k, ∃ z ∈ ConvexMeasureNs1540, m = S.R n' z}

theorem core_arithmetic_subset_lem_14 {ConvexMeasureNs1540 : Set (FilteredRingGrading 𝔏)} (h_step_hyp_14174 : ∀ z ∈ ConvexMeasureNs1540, IsCardLePred12 z ∧ IsCoreArithmeticExistsPred342 z)
    {n : X} (hn : n ∈ S.ComplexAnalyticNs18) (k : ℕ) : S.coreArithmeticDef_120 ConvexMeasureNs1540 n k ⊆ S.ComplexAnalyticNs18 := by
  induction k with
  | zero => simpa [coreArithmeticDef_120] using hn
  | succ k ih =>
    rintro m (hm | ⟨n', hn', z, hz, rfl⟩)
    · exact ih hm
    · obtain ⟨hc, a, ha⟩ := h_step_hyp_14174 z hz
      exact S.prop_fld_2328 n' (ih hn') z hc a ha

end CoreArithmeticNs3676

end ArtinDedekindLSeries.ArtinGaloisNs748
