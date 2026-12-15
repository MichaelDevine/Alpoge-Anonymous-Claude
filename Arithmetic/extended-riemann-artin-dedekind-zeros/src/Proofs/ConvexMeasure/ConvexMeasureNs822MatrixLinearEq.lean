module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open MeasureTheory

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs822

def matrix_linear_eq_lem_2540 (t : ℝ) : ℝ := Int.fract t * (1 - Int.fract t) / 2

theorem abs_eq_lem_284 {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1 / 5) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * matrix_linear_eq_lem_2540 (2 * t) + matrix_linear_eq_lem_2540 t + matrix_linear_eq_lem_2540 (5 * t) - 2 * matrix_linear_eq_lem_2540 (3 * t) - matrix_linear_eq_lem_2540 (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have PolynomialRingsNs1186 : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [matrix_linear_eq_lem_2540, Int.fract, PolynomialRingsNs1186]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 0 (by push_cast; linarith) (by push_cast; linarith),
    F 4 0 (by push_cast; linarith) (by push_cast; linarith),
    F 5 0 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem abs_eq_lem_818 {t : ℝ} (h0 : 1 / 5 ≤ t) (h1 : t < 1 / 4) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * matrix_linear_eq_lem_2540 (2 * t) + matrix_linear_eq_lem_2540 t + matrix_linear_eq_lem_2540 (5 * t) - 2 * matrix_linear_eq_lem_2540 (3 * t) - matrix_linear_eq_lem_2540 (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have PolynomialRingsNs1186 : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [matrix_linear_eq_lem_2540, Int.fract, PolynomialRingsNs1186]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 0 (by push_cast; linarith) (by push_cast; linarith),
    F 4 0 (by push_cast; linarith) (by push_cast; linarith),
    F 5 1 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem abs_eq_lem_1498 {t : ℝ} (h0 : 1 / 4 ≤ t) (h1 : t < 1 / 3) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * matrix_linear_eq_lem_2540 (2 * t) + matrix_linear_eq_lem_2540 t + matrix_linear_eq_lem_2540 (5 * t) - 2 * matrix_linear_eq_lem_2540 (3 * t) - matrix_linear_eq_lem_2540 (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have PolynomialRingsNs1186 : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [matrix_linear_eq_lem_2540, Int.fract, PolynomialRingsNs1186]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 0 (by push_cast; linarith) (by push_cast; linarith),
    F 4 1 (by push_cast; linarith) (by push_cast; linarith),
    F 5 1 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem abs_eq_lem_222 {t : ℝ} (h0 : 1 / 3 ≤ t) (h1 : t < 2 / 5) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * matrix_linear_eq_lem_2540 (2 * t) + matrix_linear_eq_lem_2540 t + matrix_linear_eq_lem_2540 (5 * t) - 2 * matrix_linear_eq_lem_2540 (3 * t) - matrix_linear_eq_lem_2540 (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have PolynomialRingsNs1186 : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [matrix_linear_eq_lem_2540, Int.fract, PolynomialRingsNs1186]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 1 (by push_cast; linarith) (by push_cast; linarith),
    F 4 1 (by push_cast; linarith) (by push_cast; linarith),
    F 5 1 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem abs_eq_lem_1272 {t : ℝ} (h0 : 2 / 5 ≤ t) (h1 : t < 1 / 2) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * matrix_linear_eq_lem_2540 (2 * t) + matrix_linear_eq_lem_2540 t + matrix_linear_eq_lem_2540 (5 * t) - 2 * matrix_linear_eq_lem_2540 (3 * t) - matrix_linear_eq_lem_2540 (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have PolynomialRingsNs1186 : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [matrix_linear_eq_lem_2540, Int.fract, PolynomialRingsNs1186]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 1 (by push_cast; linarith) (by push_cast; linarith),
    F 4 1 (by push_cast; linarith) (by push_cast; linarith),
    F 5 2 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem abs_eq_lem_1248 {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t < 3 / 5) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * matrix_linear_eq_lem_2540 (2 * t) + matrix_linear_eq_lem_2540 t + matrix_linear_eq_lem_2540 (5 * t) - 2 * matrix_linear_eq_lem_2540 (3 * t) - matrix_linear_eq_lem_2540 (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have PolynomialRingsNs1186 : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [matrix_linear_eq_lem_2540, Int.fract, PolynomialRingsNs1186]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 1 (by push_cast; linarith) (by push_cast; linarith),
    F 4 2 (by push_cast; linarith) (by push_cast; linarith),
    F 5 2 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem abs_eq_lem_954 {t : ℝ} (h0 : 3 / 5 ≤ t) (h1 : t < 2 / 3) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * matrix_linear_eq_lem_2540 (2 * t) + matrix_linear_eq_lem_2540 t + matrix_linear_eq_lem_2540 (5 * t) - 2 * matrix_linear_eq_lem_2540 (3 * t) - matrix_linear_eq_lem_2540 (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have PolynomialRingsNs1186 : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [matrix_linear_eq_lem_2540, Int.fract, PolynomialRingsNs1186]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 1 (by push_cast; linarith) (by push_cast; linarith),
    F 4 2 (by push_cast; linarith) (by push_cast; linarith),
    F 5 3 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem abs_eq_lem_1132 {t : ℝ} (h0 : 2 / 3 ≤ t) (h1 : t < 3 / 4) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * matrix_linear_eq_lem_2540 (2 * t) + matrix_linear_eq_lem_2540 t + matrix_linear_eq_lem_2540 (5 * t) - 2 * matrix_linear_eq_lem_2540 (3 * t) - matrix_linear_eq_lem_2540 (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have PolynomialRingsNs1186 : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [matrix_linear_eq_lem_2540, Int.fract, PolynomialRingsNs1186]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 2 (by push_cast; linarith) (by push_cast; linarith),
    F 4 2 (by push_cast; linarith) (by push_cast; linarith),
    F 5 3 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem abs_eq_lem_764 {t : ℝ} (h0 : 3 / 4 ≤ t) (h1 : t < 4 / 5) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * matrix_linear_eq_lem_2540 (2 * t) + matrix_linear_eq_lem_2540 t + matrix_linear_eq_lem_2540 (5 * t) - 2 * matrix_linear_eq_lem_2540 (3 * t) - matrix_linear_eq_lem_2540 (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have PolynomialRingsNs1186 : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [matrix_linear_eq_lem_2540, Int.fract, PolynomialRingsNs1186]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 2 (by push_cast; linarith) (by push_cast; linarith),
    F 4 3 (by push_cast; linarith) (by push_cast; linarith),
    F 5 3 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem abs_eq_lem_1356 {t : ℝ} (h0 : 4 / 5 ≤ t) (h1 : t < 1) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * matrix_linear_eq_lem_2540 (2 * t) + matrix_linear_eq_lem_2540 t + matrix_linear_eq_lem_2540 (5 * t) - 2 * matrix_linear_eq_lem_2540 (3 * t) - matrix_linear_eq_lem_2540 (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have PolynomialRingsNs1186 : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [matrix_linear_eq_lem_2540, Int.fract, PolynomialRingsNs1186]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 2 (by push_cast; linarith) (by push_cast; linarith),
    F 4 3 (by push_cast; linarith) (by push_cast; linarith),
    F 5 4 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem abs_eq_lem_418 {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * matrix_linear_eq_lem_2540 (2 * t) + matrix_linear_eq_lem_2540 t + matrix_linear_eq_lem_2540 (5 * t) - 2 * matrix_linear_eq_lem_2540 (3 * t) - matrix_linear_eq_lem_2540 (4 * t) := by
  rcases lt_or_ge t (1 / 5) with c | c
  · exact abs_eq_lem_284 (by linarith) c
  rcases lt_or_ge t (1 / 4) with c | c
  · exact abs_eq_lem_818 (by linarith) c
  rcases lt_or_ge t (1 / 3) with c | c
  · exact abs_eq_lem_1498 (by linarith) c
  rcases lt_or_ge t (2 / 5) with c | c
  · exact abs_eq_lem_222 (by linarith) c
  rcases lt_or_ge t (1 / 2) with c | c
  · exact abs_eq_lem_1272 (by linarith) c
  rcases lt_or_ge t (3 / 5) with c | c
  · exact abs_eq_lem_1248 (by linarith) c
  rcases lt_or_ge t (2 / 3) with c | c
  · exact abs_eq_lem_954 (by linarith) c
  rcases lt_or_ge t (3 / 4) with c | c
  · exact abs_eq_lem_1132 (by linarith) c
  rcases lt_or_ge t (4 / 5) with c | c
  · exact abs_eq_lem_764 (by linarith) c
  exact abs_eq_lem_1356 c h1

theorem abs_eq_lem_1214 (y : ℝ) :
    max 0 (1 - 2 * |3 * y - 1 - ⌊2 * y⌋ - ⌊y⌋| - |4 * y - 1 - 2 * ⌊2 * y⌋|) / 2 =
      2 * matrix_linear_eq_lem_2540 (2 * y) + matrix_linear_eq_lem_2540 y + matrix_linear_eq_lem_2540 (5 * y) - 2 * matrix_linear_eq_lem_2540 (3 * y) - matrix_linear_eq_lem_2540 (4 * y) := by
  have hs : ∀ k : ℤ, matrix_linear_eq_lem_2540 ((k : ℝ) * y) = matrix_linear_eq_lem_2540 ((k : ℝ) * Int.fract y) := by
    intro k
    unfold matrix_linear_eq_lem_2540
    have e : (k : ℝ) * y = k * Int.fract y + ((k * ⌊y⌋ : ℤ) : ℝ) := by
      push_cast; unfold Int.fract; ring
    rw [e, Int.fract_add_intCast]
  have h2 : ⌊2 * y⌋ = ⌊2 * Int.fract y⌋ + 2 * ⌊y⌋ := by
    rw [show 2 * y = 2 * Int.fract y + ((2 * ⌊y⌋ : ℤ) : ℝ) by push_cast; unfold Int.fract; ring,
      Int.floor_add_intCast]
  have hy : matrix_linear_eq_lem_2540 y = matrix_linear_eq_lem_2540 (Int.fract y) := by unfold matrix_linear_eq_lem_2540; rw [Int.fract_fract]
  have s2 := hs 2
  have witt_subspace_eq_lem_2272 := hs 3
  have witt_subspace_eq_lem_3180 := hs 4
  have witt_subspace_le_lem_560 := hs 5
  push_cast at s2 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 witt_subspace_le_lem_560
  have matrix_linear_eq_lem_9940 : 3 * y - 1 - (⌊2 * y⌋ : ℝ) - ⌊y⌋ = 3 * Int.fract y - 1 - ⌊2 * Int.fract y⌋ := by
    rw [h2]; push_cast; unfold Int.fract; ring
  have matrix_linear_eq_lem_662 : 4 * y - 1 - 2 * (⌊2 * y⌋ : ℝ) = 4 * Int.fract y - 1 - 2 * ⌊2 * Int.fract y⌋ := by
    rw [h2]; push_cast; unfold Int.fract; ring
  rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, hy]
  exact abs_eq_lem_418 (Int.fract_nonneg y) (Int.fract_lt_one y)

theorem convex_measure_le_lem_780 (t : ℝ) : 0 ≤ matrix_linear_eq_lem_2540 t ∧ matrix_linear_eq_lem_2540 t ≤ 1 / 8 := by
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  unfold matrix_linear_eq_lem_2540
  constructor <;> nlinarith [sq_nonneg (2 * Int.fract t - 1)]

theorem integrable_measurable_eq_lem_4 : Measurable matrix_linear_eq_lem_2540 := by
  unfold matrix_linear_eq_lem_2540
  exact Measurable.div_const (Measurable.mul measurable_fract (measurable_const.sub measurable_fract)) 2

theorem integrable_measurable_eq_lem (χ a b : ℝ) : IntervalIntegrable (fun x => matrix_linear_eq_lem_2540 (χ / x)) volume a b := by
  have hm : Measurable (fun x : ℝ => matrix_linear_eq_lem_2540 (χ / x)) :=
    integrable_measurable_eq_lem_4.comp (measurable_const.div measurable_id)
  have hb : ∀ x : ℝ, ‖matrix_linear_eq_lem_2540 (χ / x)‖ ≤ 1 := fun x => by
    obtain ⟨h0, h1⟩ := convex_measure_le_lem_780 (χ / x)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    linarith
  constructor <;>
    exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm.aestronglyMeasurable
      (ae_of_all _ hb)

theorem integral_eq_lem_480 {χ : ℝ} (hχ : 0 < χ) :
    ∫ x in (0 : ℝ)..χ, matrix_linear_eq_lem_2540 (χ / x) = χ * ∫ s in (0 : ℝ)..1, matrix_linear_eq_lem_2540 (1 / s) := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := χ)
    (fun s => matrix_linear_eq_lem_2540 (1 / s)) (inv_ne_zero hχ.ne')
  simp only [mul_zero, inv_mul_cancel₀ hχ.ne', inv_inv, smul_eq_mul] at h
  rw [← h]
  congr 1
  funext x
  congr 1
  field_simp

theorem log_integral_eq_lem_22 {χ : ℝ} (hχ : 0 < χ) (h1 : χ ≤ 1) :
    ∫ x in χ..1, matrix_linear_eq_lem_2540 (χ / x) = (χ ^ 2 - χ * Real.log χ - χ) / 2 := by
  have hpos : ∀ x ∈ Set.uIcc χ 1, 0 < x := fun x hx => by
    rw [Set.uIcc_of_le h1] at hx
    exact lt_of_lt_of_le hχ hx.1
  have heq : Set.EqOn (fun x => matrix_linear_eq_lem_2540 (χ / x)) (fun x => (χ * x⁻¹ + χ ^ 2 * (-(x ^ 2)⁻¹)) / 2)
      (Set.uIcc χ 1) := by
    intro x hx
    have hx0 := hpos x hx
    rw [Set.uIcc_of_le h1] at hx
    have hle : χ / x ≤ 1 := (div_le_one hx0).mpr hx.1
    simp only [matrix_linear_eq_lem_2540]
    rcases hle.eq_or_lt with he | hlt
    · have hxe : x = χ := by
        field_simp at he
        linarith
      subst hxe
      rw [div_self hχ.ne']
      simp
      field_simp
      ring
    · rw [Int.fract_eq_self.mpr ⟨div_nonneg hχ.le hx0.le, hlt⟩]
      field_simp
      ring
  rw [intervalIntegral.integral_congr heq]
  have hd : ∀ x ∈ Set.uIcc χ 1, HasDerivAt (fun x => (χ * Real.log x + χ ^ 2 * x⁻¹) / 2)
      ((χ * x⁻¹ + χ ^ 2 * (-(x ^ 2)⁻¹)) / 2) x := fun x hx => by
    have hx0 := (hpos x hx).ne'
    exact (((Real.hasDerivAt_log hx0).const_mul χ).add
      ((hasDerivAt_inv hx0).const_mul (χ ^ 2))).div_const 2
  have hc : ContinuousOn (fun x : ℝ => (χ * x⁻¹ + χ ^ 2 * (-(x ^ 2)⁻¹)) / 2) (Set.uIcc χ 1) := by
    apply ContinuousOn.div_const
    apply ContinuousOn.add
    · exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => (hpos x hx).ne')
    · apply continuousOn_const.mul
      apply ContinuousOn.neg
      exact ((continuous_pow 2).continuousOn).inv₀ fun x hx => pow_ne_zero 2 (hpos x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp only [Real.log_one]
  field_simp
  ring

theorem log_integral_eq_lem {χ : ℝ} (hχ : 0 < χ) (h1 : χ ≤ 1) :
    ∫ x in (0 : ℝ)..1, matrix_linear_eq_lem_2540 (χ / x) =
      χ * (∫ s in (0 : ℝ)..1, matrix_linear_eq_lem_2540 (1 / s)) + (χ ^ 2 - χ * Real.log χ - χ) / 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable_measurable_eq_lem χ 0 χ) (integrable_measurable_eq_lem χ χ 1),
    integral_eq_lem_480 hχ, log_integral_eq_lem_22 hχ h1]


end ArtinDedekindLSeries.ConvexMeasureNs822
