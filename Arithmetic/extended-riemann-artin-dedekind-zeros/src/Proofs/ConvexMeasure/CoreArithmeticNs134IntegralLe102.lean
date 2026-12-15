module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogAbsLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableEq248

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110

theorem integral_le_lem_102 : IsAbsIntegralLePred = 3 := by
  unfold IsAbsIntegralLePred
  show ∫ z, z ^ (2 * 2) ∂ProbabilityTheory.gaussianReal 0 1 = 3
  rw [integral_eq_lem_214]
  norm_num [Nat.doubleFactorial]

theorem convex_measure_le_lem_1240 : (3 + 4 * √IsAbsIntegralLePred) * Real.pi ≤ 2000 := by
  rw [integral_le_lem_102]
  have hs : √(3 : ℝ) ≤ 2 := by
    have h0 := Real.sqrt_nonneg (3 : ℝ)
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  have hp := Real.pi_le_four
  have hp0 := Real.pi_pos
  nlinarith

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem convex_measure_eq_zero_lem_178 : d.deg (⊤ : A.M.Sub Unit) = 0 := by
  have := d.matrix_eq_zero_lem_238 (ConvexMeasureNs.triv A) (ι := Unit); rwa [d.convex_measure_eq_lem_5944] at this

theorem convex_measure_eq_zero_lem_538 : d.deg (⊥ : A.M.Sub Unit) = 0 := by
  have := d.convex_measure_eq_zero_lem_26 (ConvexMeasureNs.triv A) (ι := Unit); rwa [d.convex_measure_eq_lem_5944] at this

theorem convex_measure_le_lem_1546 (y : A.M.F) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) (b : ℝ) :
    ((y.convex_measure_prop_lem δ θ h).convex_measure_le_lem_8 a).step b =
      if b ≤ -(a : ℝ) then ⊤ else if b ≤ a then y.step (θ + δ * ⌈(b - θ) / δ⌉) else ⊥ := rfl

theorem abs_le_lem_330 {δ : ℝ} (θ b : ℝ) (h : 0 < δ) : |θ + δ * ⌈(b - θ) / δ⌉ - b| ≤ δ := by
  have ht : δ * ((b - θ) / δ) = b - θ := by field_simp
  have h1 : δ * ((b - θ) / δ) ≤ δ * ⌈(b - θ) / δ⌉ :=
    mul_le_mul_of_nonneg_left (Int.le_ceil _) h.le
  have h2 : δ * (⌈(b - θ) / δ⌉ : ℝ) ≤ δ * ((b - θ) / δ + 1) :=
    mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one _).le h.le
  rw [abs_le]; constructor <;> nlinarith

open Classical in
theorem convex_measure_prop_lem_954 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) :
    A.ConvexMeasureReductionNs2 (((A.F x).convex_measure_prop_lem δ θ h).convex_measure_le_lem_8 a) := by
  constructor
  · apply Set.Finite.subset (insert ⊤ (insert ⊥ ((Finset.Icc ⌈(-(a : ℝ) - θ) / δ⌉ ⌈((a : ℝ) - θ) / δ⌉).image
      fun n : ℤ => (A.F x).step (θ + δ * n))) : Finset (A.M.Sub Unit)).finite_toSet
    rintro _ ⟨b, rfl⟩
    rw [convex_measure_le_lem_1546]
    split_ifs with h1 h2
    · simp
    · simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe,
        Finset.mem_Icc]
      right; right
      refine ⟨⌈(b - θ) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩
      · have : -(a : ℝ) - θ ≤ b - θ := by linarith
        exact div_le_div_of_nonneg_right this h.le
      · have : b - θ ≤ (a : ℝ) - θ := by linarith
        exact div_le_div_of_nonneg_right this h.le
    · simp
  · intro b
    rw [convex_measure_le_lem_1546]
    split_ifs
    · exact convex_measure_eq_lem_6330 (convex_measure_mem_lem_316 A)
    · exact convex_measure_eq_lem_6330 ⟨x, _, hx, rfl⟩
    · exact convex_measure_eq_lem_6330 (convex_measure_mem_lem_250 A)

theorem convex_measure_le_lem_1166 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0)
    (b : ℝ) : -d.deg ((((A.F x).convex_measure_prop_lem δ θ h).convex_measure_le_lem_8 a).step b) ≤
      (3 + 4 * √IsAbsIntegralLePred) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by
  have hK : 0 ≤ (3 + 4 * √IsAbsIntegralLePred) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by positivity
  rw [convex_measure_le_lem_1546]
  split_ifs
  · rw [convex_measure_eq_zero_lem_178]; linarith
  · have hst := d.step _ ⟨x, θ + δ * ⌈(b - θ) / δ⌉, hx, rfl⟩
    rw [A.toConvexMeasureNs210.convex_measure_eq_lem_6322 hx] at hst
    have hσ : 0 ≤ x.norm := by rw [← (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hx).2]; exact dist_nonneg
    have := convex_measure_le_of_abs_lem_32 hσ h (abs_le_lem_330 θ b h)
    linarith
  · rw [convex_measure_eq_zero_lem_538]; linarith

theorem convex_measure_eq_lem_4596 {C : ℝ} (hC : (3 + 4 * √IsAbsIntegralLePred) * Real.pi ≤ C) : d.IsTensorLiouvilleLePred4 C := by
  intro x δ θ h a hx
  have hfin := convex_measure_prop_lem_954 (A := A) hx θ h a
  refine ⟨hfin, ?_⟩
  have hσ : 0 ≤ x.norm := by rw [← (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hx).2]; exact dist_nonneg
  have hs : 0 < x.norm + δ := by linarith
  have hint := d.integrable_le_lem_16 hfin
  have hb := (integral_lt_of_integrable_lem hs).const_mul (3 + 4 * √IsAbsIntegralLePred)
  have hK : 0 ≤ 3 + 4 * √IsAbsIntegralLePred := by positivity
  have key : d.D (((A.F x).convex_measure_prop_lem δ θ h).convex_measure_le_lem_8 a) ≤ (3 + 4 * √IsAbsIntegralLePred) * ((x.norm + δ) * Real.pi) := by
    rw [ConvexMeasureNs62.D, ← integral_neg, ← convex_measure_eq_of_integral_lem hs, ← integral_const_mul]
    exact integral_mono hint.neg hb fun b => convex_measure_le_lem_1166 d hx θ h a b
  rw [(A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hx).2]
  have : (3 + 4 * √IsAbsIntegralLePred) * Real.pi * (x.norm + δ) ≤ C * (x.norm + δ) :=
    mul_le_mul_of_nonneg_right hC hs.le
  nlinarith

end AnalyticZeroFree.CoreArithmeticNs134
