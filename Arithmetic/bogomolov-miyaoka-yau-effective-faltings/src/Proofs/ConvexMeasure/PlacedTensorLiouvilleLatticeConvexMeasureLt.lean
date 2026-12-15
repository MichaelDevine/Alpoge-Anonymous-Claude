module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs118

section Lattice
variable {L : Type} [CoreArithmeticExtendNs4 L] {δ : ℝ}

def IsConvexMeasureLtPred20 (hδ : 0 < δ) (w : FilteredRingGrading L) : FilteredRingGrading L := ((1 / 2 : ℝ≥0) • w).convex_measure_prop_lem δ 0 hδ
def IsConvexMeasureLtPred42 (hδ : 0 < δ) (w : FilteredRingGrading L) : FilteredRingGrading L := (((1 / 2 : ℝ≥0) • w).convex_measure_eq_lem_126 (δ / 2)).convex_measure_prop_lem δ 0 hδ

theorem convex_measure_eq_lem_2074 (hδ : 0 < δ) (w : FilteredRingGrading L) (a : ℝ) :
    (IsConvexMeasureLtPred20 hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [IsConvexMeasureLtPred20, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_eq_lem_7182 (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem convex_measure_eq_lem_5784 (hδ : 0 < δ) (w : FilteredRingGrading L) (a : ℝ) :
    (IsConvexMeasureLtPred42 hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [IsConvexMeasureLtPred42, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem convex_measure_le_lem_2272 (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]

theorem convex_measure_prop_lem_1582 (hδ : 0 < δ) {r : ℕ} {w y : FilteredRingGrading L} (hw : ConvexMeasureNs1194 w δ (r * δ + r * δ)) {j : ℤ} (h₀ : 0 ≤ j)
    (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) : ConvexMeasureNs1194 y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => by rw [hy, hy, mul_comm δ, convex_measure_le_lem_2272 hδ], ?_, fun a ha => ?_⟩
  · rw [hy, show -(r * δ) = ((-r : ℤ) : ℝ) * δ by push_cast; ring, convex_measure_le_lem_2272 hδ, eq_top_iff, ← hw.2.1]
    refine w.anti ?_
    push_cast
    nlinarith
  · have lt : (r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rw [lt_div_iff₀ hδ]; exact_mod_cast ha)
    have le : (r : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast lt
    rw [hy]
    refine hw.2.2 _ ?_
    push_cast
    nlinarith

theorem convex_measure_prop_lem_378 (hδ : 0 < δ) {r : ℕ} {w : FilteredRingGrading L} (hw : ConvexMeasureNs1194 w δ (r * δ + r * δ)) :
    ConvexMeasureNs1194 (IsConvexMeasureLtPred20 hδ w) δ (r * δ) :=
  convex_measure_prop_lem_1582 hδ hw le_rfl zero_le_one fun a => by rw [convex_measure_eq_lem_2074, sub_zero]

theorem convex_measure_prop_lem_272 (hδ : 0 < δ) {r : ℕ} {w : FilteredRingGrading L} (hw : ConvexMeasureNs1194 w δ (r * δ + r * δ)) :
    ConvexMeasureNs1194 (IsConvexMeasureLtPred42 hδ w) δ (r * δ) :=
  convex_measure_prop_lem_1582 hδ hw zero_le_one le_rfl (convex_measure_eq_lem_5784 hδ w)

theorem sum_mem_lem_50 (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ)) (fun i => i % 2 = 0)]
  congr 1
  · refine Finset.sum_bij' (fun i _ => 2 * i) (fun i _ => i / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega
  · refine Finset.sum_bij' (fun i _ => 2 * i - 1) (fun i _ => (i + 1) / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega

theorem integral_eq_lem_472 (hδ : 0 < δ) {r : ℕ} {w : FilteredRingGrading L} (hw : ConvexMeasureNs1194 w δ (r * δ + r * δ)) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((IsConvexMeasureLtPred20 hδ w).step a)) + ∫ a, χ ((IsConvexMeasureLtPred42 hδ w).step a) = ∫ a, χ (w.step a) := by
  rw [(convex_measure_prop_lem_378 hδ hw).sum_integral_mem_lem_10 hδ χ h₀ h₁ le_rfl, (convex_measure_prop_lem_272 hδ hw).sum_integral_mem_lem_10 hδ χ h₀ h₁ le_rfl,
    hw.sum_integral_mem_lem_10 hδ χ h₀ h₁ (r := 2 * r) (by push_cast; linarith), ← mul_add,
    ← sum_mem_lem_50 (fun i => χ (w.step (i * δ))) r]
  simp only [convex_measure_eq_lem_2074, convex_measure_eq_lem_5784, convex_measure_le_lem_2272 hδ]

theorem convex_measure_le_lem_4222 (y z : FilteredRingGrading L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]

variable (hm : mass_2 L = 1)
include hm

theorem convex_measure_le_lem_732 (hδ : 0 < δ) (x : FilteredRingGrading L) : norm_integral_eq_of_measurable_lem (x.convex_measure_prop_lem δ 0 hδ).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + δ := by
  have sum_ne_zero_of_abs_lem := (FilteredRingGrading.abs_le_lem_1176 hm _ _).trans (FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) hδ x)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at sum_ne_zero_of_abs_lem
  linarith [dist_triangle (x.convex_measure_prop_lem δ 0 hδ).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 0, show norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 = dist x.matrix_linear_eq_lem_3254 0 from rfl,
    show norm_integral_eq_of_measurable_lem (x.convex_measure_prop_lem δ 0 hδ).matrix_linear_eq_lem_3254 = dist (x.convex_measure_prop_lem δ 0 hδ).matrix_linear_eq_lem_3254 0 from rfl]

theorem convex_measure_le_lem_1234 {y : FilteredRingGrading L} {R : ℝ} (hR : 0 ≤ R) (hy : ConvexMeasureNs1194 y δ R) : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ R := by
  have := FilteredRingGrading.convex_measure_le_lem_3332 hy.2.1 hy.2.2
  rw [hm, mul_one] at this
  exact (FilteredRingGrading.matrix_linear_le_lem_668 hm y).trans (abs_le_of_sq_le_sq' this hR).2

theorem convex_measure_le_lem_3382 {y z u : FilteredRingGrading L} {R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R)
    (hu : norm_integral_eq_of_measurable_lem u.matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem (mid y z).matrix_linear_eq_lem_3254 + δ) :
    norm_integral_eq_of_measurable_lem u.matrix_linear_eq_lem_3254 ^ 2 ≤ (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2 + norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 ^ 2) / 2 - dist y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 ^ 2 / 4 + 3 * R * δ := by
  have MatrixLinearNs1918 : 0 ≤ R := hδ.le.trans hR
  have cn := FilteredRingGrading.convex_measure_le_lem_3094 hm y z
  have ry := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_le_lem_1234 hm MatrixLinearNs1918 hy) 2
  have separable_eq_lem_16 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_le_lem_1234 hm MatrixLinearNs1918 hz) 2
  have core_arithmetic_eq_lem_13686 : norm_integral_eq_of_measurable_lem (mid y z).matrix_linear_eq_lem_3254 ≤ R :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (dist y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254)]) MatrixLinearNs1918).2
  have := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) hu 2
  nlinarith

theorem convex_measure_le_lem_3344 (hδ : 0 < δ) (y z : FilteredRingGrading L) : norm_integral_eq_of_measurable_lem (IsConvexMeasureLtPred20 hδ (y ⊞₂ z)).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem (mid y z).matrix_linear_eq_lem_3254 + δ := by
  rw [IsConvexMeasureLtPred20, convex_measure_le_lem_4222]; exact convex_measure_le_lem_732 hm hδ _

theorem convex_measure_le_lem_4326 (hδ : 0 < δ) (y z : FilteredRingGrading L) : norm_integral_eq_of_measurable_lem (IsConvexMeasureLtPred42 hδ (y ⊞₂ z)).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem (mid y z).matrix_linear_eq_lem_3254 + δ := by
  rw [IsConvexMeasureLtPred42, convex_measure_le_lem_4222, ← FilteredRingGrading.convex_measure_eq_lem_6644 hm (mid y z) (δ / 2)]; exact convex_measure_le_lem_732 hm hδ _
end Lattice

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (ν : A.ConvexMeasureNs)

def CoreArithmeticNs2422 (A : MatrixLinearNs110) (δ R : ℝ) : Set A.M.F := {y | A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs1194 y δ R}

def IsSuppAbsLePred (Λ : ℝ) (y : A.M.F) : ℝ := -d.logSumDef_14 ν y - Λ / 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2

theorem convex_measure_eq_lem_1214 (A : MatrixLinearNs110) : mass_2 (A.M.Sub Unit) = 1 := A.mass

theorem convex_measure_lt_lem_174 {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (IsProdLePred14 : A.ConvexMeasureReductionNs2 w) : A.ConvexMeasureReductionNs2 (IsConvexMeasureLtPred20 hδ w) :=
  (IsProdLePred14.smul _).convex_measure_prop_lem 0 hδ

theorem convex_measure_lt_lem_376 {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (IsProdLePred14 : A.ConvexMeasureReductionNs2 w) : A.ConvexMeasureReductionNs2 (IsConvexMeasureLtPred42 hδ w) :=
  ((IsProdLePred14.smul _).convex_measure_eq_lem_126 _).convex_measure_prop_lem 0 hδ

theorem convex_measure_eq_lem_7062 {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (IsProdLePred14 : A.ConvexMeasureReductionNs2 w) (hw : ConvexMeasureNs1194 w δ (r * δ + r * δ)) :
    d.logSumDef_14 ν (IsConvexMeasureLtPred20 hδ w) + d.logSumDef_14 ν (IsConvexMeasureLtPred42 hδ w) = d.logSumDef_14 ν w := by
  rw [d.integrable_log_prime_eq_lem ν IsProdLePred14, d.integrable_log_prime_eq_lem ν (convex_measure_lt_lem_174 hδ IsProdLePred14), d.integrable_log_prime_eq_lem ν (convex_measure_lt_lem_376 hδ IsProdLePred14),
    ← integral_eq_lem_472 hδ hw (d.logSumDef_18 ν) (d.convex_measure_eq_zero_lem_26 ν) (d.matrix_eq_zero_lem_238 ν), neg_add]

theorem log_exists_lem_64 {C δ Λ : ℝ} (hC : d.IsLogLePred24 C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ} (hr : δ ≤ r * δ)
    {y z : A.M.F} (hy : y ∈ CoreArithmeticNs2422 A δ (r * δ)) (hz : z ∈ CoreArithmeticNs2422 A δ (r * δ)) :
    ∃ u ∈ CoreArithmeticNs2422 A δ (r * δ), (IsSuppAbsLePred d ν Λ y + IsSuppAbsLePred d ν Λ z) / 2 + Λ * dist y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ IsSuppAbsLePred d ν Λ u := by
  have IsProdLePred14 := hy.1.box hz.1
  have hw := ConvexMeasureNs1194.box hδ hy.2 hz.2
  have box := d.log_le_lem_1104 ν hC hδ hr hy.1 hz.1 hy.2 hz.2
  have sum_exists_lem_32 := convex_measure_eq_lem_7062 d ν hδ IsProdLePred14 hw
  have even := mul_le_mul_of_nonneg_left
    (convex_measure_le_lem_3382 (convex_measure_eq_lem_1214 A) hδ hr hy.2 hz.2 (convex_measure_le_lem_3344 (convex_measure_eq_lem_1214 A) hδ y z)) hΛ
  have odd := mul_le_mul_of_nonneg_left
    (convex_measure_le_lem_3382 (convex_measure_eq_lem_1214 A) hδ hr hy.2 hz.2 (convex_measure_le_lem_4326 (convex_measure_eq_lem_1214 A) hδ y z)) hΛ
  rcases le_total (d.logSumDef_14 ν (IsConvexMeasureLtPred20 hδ (y ⊞₂ z))) (d.logSumDef_14 ν (IsConvexMeasureLtPred42 hδ (y ⊞₂ z))) with le | le
  · refine ⟨_, ⟨convex_measure_lt_lem_174 hδ IsProdLePred14, convex_measure_prop_lem_378 hδ hw⟩, ?_⟩
    simp only [IsSuppAbsLePred]
    linarith
  · refine ⟨_, ⟨convex_measure_lt_lem_376 hδ IsProdLePred14, convex_measure_prop_lem_272 hδ hw⟩, ?_⟩
    simp only [IsSuppAbsLePred]
    linarith

end ConvexMeasureNs118
end PlacedTensorLiouville
