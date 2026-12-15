module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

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
def IsConvexMeasureLtPred42 (hδ : 0 < δ) (w : FilteredRingGrading L) : FilteredRingGrading L :=
  (((1 / 2 : ℝ≥0) • w).convex_measure_eq_lem_126 (δ / 2)).convex_measure_prop_lem δ 0 hδ

theorem convex_measure_eq_lem_2074 (hδ : 0 < δ) (w : FilteredRingGrading L) (a : ℝ) :
    (IsConvexMeasureLtPred20 hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [IsConvexMeasureLtPred20, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_eq_lem_7182 (by norm_num)]
  simp only [sub_zero, zero_add]
  push_cast
  ring_nf
theorem convex_measure_eq_lem_5784 (hδ : 0 < δ) (w : FilteredRingGrading L) (a : ℝ) :
    (IsConvexMeasureLtPred42 hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [IsConvexMeasureLtPred42, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 (by norm_num)]
  simp only [sub_zero, zero_add]
  push_cast
  ring_nf
theorem convex_measure_le_lem_2272 (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]
theorem convex_measure_prop_lem_1582 (hδ : 0 < δ) {r : ℕ} {w y : FilteredRingGrading L} (hw : ConvexMeasureNs1194 w δ (r * δ + r * δ))
    {j : ℤ} (h₀ : 0 ≤ j) (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) :
    ConvexMeasureNs1194 y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hy, hy, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [hy, neg_div, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_neg, Int.floor_natCast]
    refine top_le_iff.1 (hw.2.1.ge.trans (w.anti ?_))
    push_cast
    nlinarith
  · rw [hy]
    have hc : (r : ℤ) + 1 ≤ ⌈a / δ⌉ := Int.lt_ceil.2 (by push_cast; rwa [lt_div_iff₀ hδ])
    have hc' : (r : ℝ) + 1 ≤ (⌈a / δ⌉ : ℝ) := by exact_mod_cast hc
    refine hw.2.2 _ ?_
    push_cast
    nlinarith
theorem convex_measure_prop_lem_378 (hδ : 0 < δ) {r : ℕ} {w : FilteredRingGrading L} (hw : ConvexMeasureNs1194 w δ (r * δ + r * δ)) :
    ConvexMeasureNs1194 (IsConvexMeasureLtPred20 hδ w) δ (r * δ) :=
  convex_measure_prop_lem_1582 hδ hw (j := 0) le_rfl zero_le_one fun a => by rw [convex_measure_eq_lem_2074, sub_zero]
theorem convex_measure_prop_lem_272 (hδ : 0 < δ) {r : ℕ} {w : FilteredRingGrading L} (hw : ConvexMeasureNs1194 w δ (r * δ + r * δ)) :
    ConvexMeasureNs1194 (IsConvexMeasureLtPred42 hδ w) δ (r * δ) :=
  convex_measure_prop_lem_1582 hδ hw (j := 1) zero_le_one le_rfl (convex_measure_eq_lem_5784 hδ w)
theorem sum_mem_lem_50 (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : ℤ => Even i) f]
  congr 1
  · refine Finset.sum_nbij' (2 * ·) (· / 2) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [Int.even_iff] <;> omega
  · refine Finset.sum_nbij' (2 * · - 1) ((· + 1) / 2) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [Int.even_iff] <;> omega
theorem integral_eq_lem_472 (hδ : 0 < δ) {r : ℕ} {w : FilteredRingGrading L} (hw : ConvexMeasureNs1194 w δ (r * δ + r * δ))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((IsConvexMeasureLtPred20 hδ w).step a)) + ∫ a, χ ((IsConvexMeasureLtPred42 hδ w).step a) = ∫ a, χ (w.step a) := by
  have e := sum_mem_lem_50 (fun i : ℤ => χ (w.step (i * δ))) r
  rw [(convex_measure_prop_lem_378 hδ hw).sum_integral_mem_lem_10 hδ χ h₀ h₁ le_rfl,
    (convex_measure_prop_lem_272 hδ hw).sum_integral_mem_lem_10 hδ χ h₀ h₁ le_rfl,
    hw.sum_integral_mem_lem_10 hδ χ h₀ h₁ (r := 2 * r) (le_of_eq (by push_cast; ring)), ← e, mul_add]
  congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · rw [convex_measure_eq_lem_2074, convex_measure_le_lem_2272 hδ]
  · rw [convex_measure_eq_lem_5784, convex_measure_le_lem_2272 hδ]
theorem convex_measure_le_lem_4222 (y z : FilteredRingGrading L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul]
  norm_num
variable (hm : mass_2 L = 1)
include hm

theorem convex_measure_le_lem_732 (hδ : 0 < δ) (x : FilteredRingGrading L) : norm_integral_eq_of_measurable_lem (x.convex_measure_prop_lem δ 0 hδ).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + δ := by
  have h₁ := FilteredRingGrading.abs_le_lem_1176 hm (x.convex_measure_prop_lem δ 0 hδ) x
  have h₂ := FilteredRingGrading.convex_measure_le_lem_3330 hδ x (θ := 0)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at h₂
  have h₃ := dist_triangle (x.convex_measure_prop_lem δ 0 hδ).matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 0
  simp only [norm_integral_eq_of_measurable_lem]
  linarith
theorem convex_measure_le_lem_1234 {y : FilteredRingGrading L} {R : ℝ} (hR : 0 ≤ R) (hy : ConvexMeasureNs1194 y δ R) : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ R :=
  (FilteredRingGrading.matrix_linear_le_lem_668 hm y).trans <| (sq_le_sq₀ (convex_measure_eq_zero_lem_728 y) hR).1 <| by
    simpa [hm] using FilteredRingGrading.convex_measure_le_lem_3332 hy.2.1 hy.2.2
theorem convex_measure_le_lem_3382 {y z u : FilteredRingGrading L} {R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R) (hu : norm_integral_eq_of_measurable_lem u.matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem (mid y z).matrix_linear_eq_lem_3254 + δ) :
    norm_integral_eq_of_measurable_lem u.matrix_linear_eq_lem_3254 ^ 2 ≤ (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2 + norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 ^ 2) / 2 - dist y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 ^ 2 / 4 + 3 * R * δ := by
  have hc := FilteredRingGrading.convex_measure_le_lem_3094 hm y z
  have ny := convex_measure_le_lem_1234 hm (hδ.le.trans hR) hy
  have nz := convex_measure_le_lem_1234 hm (hδ.le.trans hR) hz
  have u₀ := convex_measure_eq_zero_lem_728 u.matrix_linear_eq_lem_3254
  have submodule_iff_lem_122 : norm_integral_eq_of_measurable_lem (mid y z).matrix_linear_eq_lem_3254 ≤ R := (sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) (hδ.le.trans hR)).1 (by
    nlinarith [sq_nonneg (dist y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254), convex_measure_eq_zero_lem_728 y.matrix_linear_eq_lem_3254, convex_measure_eq_zero_lem_728 z.matrix_linear_eq_lem_3254])
  nlinarith [mul_le_mul hu hu u₀ (u₀.trans hu), mul_le_mul_of_nonneg_right submodule_iff_lem_122 hδ.le,
    mul_le_mul_of_nonneg_right hR hδ.le]
theorem convex_measure_le_lem_3344 (hδ : 0 < δ) (y z : FilteredRingGrading L) :
    norm_integral_eq_of_measurable_lem (IsConvexMeasureLtPred20 hδ (y ⊞₂ z)).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem (mid y z).matrix_linear_eq_lem_3254 + δ := by
  rw [IsConvexMeasureLtPred20, convex_measure_le_lem_4222]
  exact convex_measure_le_lem_732 hm hδ _
theorem convex_measure_le_lem_4326 (hδ : 0 < δ) (y z : FilteredRingGrading L) :
    norm_integral_eq_of_measurable_lem (IsConvexMeasureLtPred42 hδ (y ⊞₂ z)).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem (mid y z).matrix_linear_eq_lem_3254 + δ := by
  rw [IsConvexMeasureLtPred42, convex_measure_le_lem_4222]
  simpa only [FilteredRingGrading.convex_measure_eq_lem_6644 hm] using convex_measure_le_lem_732 hm hδ ((mid y z).convex_measure_eq_lem_126 (δ / 2))
end Lattice

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (ν : A.ConvexMeasureNs)

def CoreArithmeticNs2422 (A : MatrixLinearNs110) (δ R : ℝ) : Set A.M.F := {y | A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs1194 y δ R}

def IsSuppAbsLePred (Λ : ℝ) (y : A.M.F) : ℝ := -d.logSumDef_14 ν y - Λ / 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2

theorem convex_measure_eq_lem_1214 (A : MatrixLinearNs110) : mass_2 (A.M.Sub Unit) = 1 := A.mass
theorem convex_measure_lt_lem_174 {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (IsProdLePred14 : A.ConvexMeasureReductionNs2 w) : A.ConvexMeasureReductionNs2 (IsConvexMeasureLtPred20 hδ w) :=
  (IsProdLePred14.smul _).convex_measure_prop_lem 0 hδ
theorem convex_measure_lt_lem_376 {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (IsProdLePred14 : A.ConvexMeasureReductionNs2 w) : A.ConvexMeasureReductionNs2 (IsConvexMeasureLtPred42 hδ w) :=
  ((IsProdLePred14.smul _).convex_measure_eq_lem_126 _).convex_measure_prop_lem 0 hδ
theorem convex_measure_eq_lem_7062 {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (IsProdLePred14 : A.ConvexMeasureReductionNs2 w)
    (hw : ConvexMeasureNs1194 w δ (r * δ + r * δ)) :
    d.logSumDef_14 ν (IsConvexMeasureLtPred20 hδ w) + d.logSumDef_14 ν (IsConvexMeasureLtPred42 hδ w) = d.logSumDef_14 ν w := by
  have h := integral_eq_lem_472 hδ hw (d.logSumDef_18 ν) (d.convex_measure_eq_zero_lem_26 ν) (d.matrix_eq_zero_lem_238 ν)
  rw [d.integrable_log_prime_eq_lem ν (convex_measure_lt_lem_174 hδ IsProdLePred14), d.integrable_log_prime_eq_lem ν (convex_measure_lt_lem_376 hδ IsProdLePred14),
    d.integrable_log_prime_eq_lem ν IsProdLePred14]
  linarith
theorem log_exists_lem_64 {C δ Λ : ℝ} (hC : d.IsLogLePred24 C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ}
    (hr : δ ≤ r * δ) {y z : A.M.F} (hy : y ∈ CoreArithmeticNs2422 A δ (r * δ)) (hz : z ∈ CoreArithmeticNs2422 A δ (r * δ)) :
    ∃ u ∈ CoreArithmeticNs2422 A δ (r * δ), (IsSuppAbsLePred d ν Λ y + IsSuppAbsLePred d ν Λ z) / 2 + Λ * dist y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ IsSuppAbsLePred d ν Λ u := by
  obtain ⟨polynomial_rings_eq_lem_7266, my⟩ := hy
  obtain ⟨abelianHeightsDef_16, witt_subspace_eq_lem_2366⟩ := hz
  have hm := convex_measure_eq_lem_1214 A
  have IsProdLePred14 := polynomial_rings_eq_lem_7266.box abelianHeightsDef_16
  have submodule_eq_lem_196 := my.box hδ witt_subspace_eq_lem_2366
  have hb := d.log_le_lem_1104 ν hC hδ hr polynomial_rings_eq_lem_7266 abelianHeightsDef_16 my witt_subspace_eq_lem_2366
  have hs := convex_measure_eq_lem_7062 d ν hδ IsProdLePred14 submodule_eq_lem_196
  have ne := mul_le_mul_of_nonneg_left
    (convex_measure_le_lem_3382 hm hδ hr my witt_subspace_eq_lem_2366 (convex_measure_le_lem_3344 hm hδ y z)) hΛ
  have no := mul_le_mul_of_nonneg_left
    (convex_measure_le_lem_3382 hm hδ hr my witt_subspace_eq_lem_2366 (convex_measure_le_lem_4326 hm hδ y z)) hΛ
  by_cases h : IsSuppAbsLePred d ν Λ (IsConvexMeasureLtPred42 hδ (y ⊞₂ z)) ≤ IsSuppAbsLePred d ν Λ (IsConvexMeasureLtPred20 hδ (y ⊞₂ z))
  · refine ⟨_, ⟨convex_measure_lt_lem_174 hδ IsProdLePred14, convex_measure_prop_lem_378 hδ submodule_eq_lem_196⟩, ?_⟩
    simp only [IsSuppAbsLePred] at h ⊢
    linarith
  · refine ⟨_, ⟨convex_measure_lt_lem_376 hδ IsProdLePred14, convex_measure_prop_lem_272 hδ submodule_eq_lem_196⟩, ?_⟩
    simp only [IsSuppAbsLePred] at h ⊢
    linarith
end ConvexMeasureNs118
end PlacedTensorLiouville
