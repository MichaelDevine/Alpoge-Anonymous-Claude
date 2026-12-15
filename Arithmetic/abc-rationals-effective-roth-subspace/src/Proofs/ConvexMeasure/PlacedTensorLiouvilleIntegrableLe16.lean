module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart46
import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLe382
import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLog

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs62
open MatrixLinearNs110
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem integrable_le_lem_16 (h : A.ConvexMeasureReductionNs2 y) : Integrable fun a => d.deg (y.step a) :=
  FilteredRingGrading.integrable_eq_lem_136 h.1 d.deg d.matrix_linear_eq_zero_lem_1686 d.matrix_log_prime_eq_zero_lem
theorem convex_measure_eq_zero_lem_348 (h : A.ConvexMeasureReductionNs2 y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem witt_subspace_eq_lem_1384 : d.D 0 = 0 := by
  simp only [D, FilteredRingGrading.convex_measure_ne_zero_lem_168, apply_ite d.deg, d.matrix_log_prime_eq_zero_lem, d.matrix_linear_eq_zero_lem_1686, ite_self, integral_zero, neg_zero]
theorem convex_measure_eq_lem_822 {S : A.M.Sub Unit} : d.D (FilteredRingGrading.propIndicator S) = -d.deg S := by
  have e : (fun a => d.deg ((FilteredRingGrading.propIndicator S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [FilteredRingGrading.convex_measure_le_lem_3596 S h₀, d.matrix_log_prime_eq_zero_lem, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [FilteredRingGrading.convex_measure_lt_lem_182 S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [FilteredRingGrading.convex_measure_eq_lem_5914 S h₁, d.matrix_linear_eq_zero_lem_1686, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem convex_measure_eq_lem_2552 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (h : A.ConvexMeasureReductionNs2 y) : d.D (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = d.D y := by
  simp only [D, ConvexMeasureNs210.convex_measure_eq_lem_2926, d.act g _ (h.2 _)]
theorem convex_measure_eq_lem_1554 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : d.D ((ξ • y).convex_measure_eq_lem_126 c) = ξ * d.D y := by
  have shift : d.D ((ξ • y).convex_measure_eq_lem_126 c) = d.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [CoreArithmeticNs3666.zero_smul', d.witt_subspace_eq_lem_1384, NNReal.coe_zero, zero_mul]
  · simp only [D, FilteredRingGrading.convex_measure_eq_lem_7182 hξ]
    rw [Measure.integral_comp_div fun a => d.deg (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem convex_measure_exists_lem_156 (h : A.ConvexMeasureReductionNs2 y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, d.D (y.convex_measure_prop_lem δ θ hδ) ≤ d.D y := by
  simpa only [D, integral_neg] using FilteredRingGrading.integral_exists_lem_4 h.1 hδ (fun S => -d.deg S) (by rw [d.matrix_linear_eq_zero_lem_1686, neg_zero])
    (by rw [d.matrix_log_prime_eq_zero_lem, neg_zero]) fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
theorem convex_measure_eventually_lem_166 (h : A.ConvexMeasureReductionNs2 y) (a : ℝ≥0) : d.D (y.convex_measure_le_lem_8 a) ≤ d.D y := by
  refine neg_le_neg (integral_mono (d.integrable_le_lem_16 h) (d.integrable_le_lem_16 (h.convex_measure_le_lem_8 a)) fun b => ?_)
  simp only [FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs
  · exact (d.nonpos _ (h.2 b)).trans_eq d.matrix_log_prime_eq_zero_lem.symm
  · exact le_rfl
  · exact (d.nonpos _ (h.2 b)).trans_eq d.matrix_linear_eq_zero_lem_1686.symm
theorem convex_measure_eventually_lem_148 : ∀ᶠ C in atTop, d.IsTensorLiouvilleLePred4 C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √IsAbsIntegralLePred) * Real.pi)] with C hC x δ θ hδ a hx
  have fin : A.ConvexMeasureReductionNs2 (((A.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a) := by
    refine ⟨FilteredRingGrading.convex_measure_finite_lem_16 _ θ hδ a, fun b => ?_⟩
    rw [FilteredRingGrading.convex_measure_le_lem_2954]
    split_ifs
    exacts [convex_measure_eq_lem_3958, convex_measure_eq_lem_6330 ⟨x, _, hx, rfl⟩, convex_measure_eq_lem_6724]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.abs_iff_lem hδ
  have bound : ∀ b, -d.deg ((((A.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a).step b) ≤
      (3 + 4 * √IsAbsIntegralLePred) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [FilteredRingGrading.convex_measure_le_lem_2954]
    split_ifs
    · rw [d.matrix_log_prime_eq_zero_lem, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toConvexMeasureNs210.convex_measure_eq_lem_6322 hx]
      refine convex_measure_le_of_abs_lem_32 x.abs_iff_lem hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.matrix_linear_eq_zero_lem_1686, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.integrable_le_lem_16 fin).neg ((integral_lt_of_integrable_lem hs).const_mul _) bound
  rw [integral_const_mul, convex_measure_eq_of_integral_lem hs] at le
  rw [D, ← integral_neg, (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hx).2]
  exact le.trans (by nlinarith)
theorem expDef_50 : ∀ᶠ C in atTop, d.IsLogLePred24 C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
  have h := d.log_sum_le_of_prime_lem_36 hδ hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz d.deg d.matrix_linear_eq_zero_lem_1686 d.matrix_log_prime_eq_zero_lem (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.matrix_card_le_lem_2 hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [logPrimeSumDef_4, D]
  linarith

include d in
theorem convex_measure_le_of_prime_lem_18 (hδ : 0 < δ) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).convex_measure_eq_lem_7024 n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.suppSumDef ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  classical
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have h := d.log_sum_le_of_prime_lem_36 hδ (le_max_right R δ) polynomial_rings_eq_lem_7266 abelianHeightsDef_16 (hy.convex_measure_lt_lem_136 (le_max_left R δ))
    (hz.convex_measure_lt_lem_136 (le_max_left R δ)) (fun S => A.primePrimeDef_26 ℓ S n) (prime_eq_zero_lem_42 ℓ n) (witt_subspace_eq_zero_of_prime_lem ℓ hn)
    (fun val_fld_2370 => if val_fld_2370 = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (fun val_fld_2370 => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [ite_mul, zero_mul, tsum_ite_eq] at h
    rw [integral_eq_of_prime_lem_2 ℓ polynomial_rings_eq_lem_7266.1 hn, integral_eq_of_prime_lem_2 ℓ abelianHeightsDef_16.1 hn, integral_eq_of_prime_lem_2 ℓ (polynomial_rings_eq_lem_7266.box abelianHeightsDef_16).1 hn]
    linarith
  · split_ifs with e
    · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
    · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))
  · simp only [ite_mul, zero_mul, tsum_ite_eq]
    linarith [convex_measure_le_lem_3290 ℓ d hS hS' n]
include d in
theorem convex_measure_le_of_prime_lem_20 (hδ : 0 < δ) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R) (P : Nat.Primes) :
    dist (A.primeDef_126 P (y ⊞₂ z)) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P z) ^ 2 ≤ 8 * R * A.suppSumDef P y z ∧
      tensorLiouvilleDef_126 (A.primeDef_126 P y) (A.primeDef_126 P z) ≤ tensorLiouvilleDef_126 y z + 4 * R * A.suppSumDef P y z := by
  have hR : 0 ≤ R := not_lt.1 fun hR => by
    have e := congrArg ConvexMeasureNs826.matrixLinearDef_900 (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
    rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_754, ← ConvexMeasureNs826.mass_2, A.mass] at e
    exact one_ne_zero e
  obtain ⟨h₁, h₂⟩ := FilteredRingGrading.abs_integral_le_lem_4 (abs_sum_integral_mem_lem_2 P (hy.box hδ hz)).computable_exists_lem_38
    ((abs_sum_integral_mem_lem_2 P hy).box hδ (abs_sum_integral_mem_lem_2 P hz)).computable_exists_lem_38
  have h₃ := mul_le_mul_of_nonneg_left (d.abs_integral_le_of_prime_lem hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz P) (by linarith : 0 ≤ 2 * (R + R))
  rw [convex_measure_eq_lem_3584, convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_eq_lem_3584, convex_measure_eq_lem_3584] at h₂
  constructor <;> linarith

variable (ν : ConvexMeasureNs A) {S : A.M.Sub ι}
include d in
theorem convex_measure_le_of_matrix_prime_lem (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.ConvexMeasureNs104 S) (n : A.X ℓ) :
    0 ≤ A.matrixPrimeDef_10 ℓ t S n := by
  have pure := (A.prop_fld_224 ℓ (card_eq_lem_12 t S)).1
  rw [core_arithmetic_eq_of_matrix_lem_190] at pure
  have h := Closed2.convex_measure_le_of_matrix_lem_28 t (A.prop_fld_224 ℓ S).1 pure (A.prop_fld_224 ℓ (MatrixLinearNs110.IsAbsExistsPred156 t S)).1 (A.convex_measure_eq_of_matrix_lem_88 ℓ t S)
    (log_ne_zero_of_matrix_lem ℓ (d.summable t S hS)) n.pt.2
  simp only [matrixPrimeDef_10, matrixMatrixPrimeDef_2, primePrimeDef_26, core_arithmetic_eq_of_matrix_lem_190]
  linarith
theorem _root_.PlacedTensorLiouville.MatrixLinearNs110.convex_measure_eq_zero_of_matrix_prime_lem [DecidableEq ι] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1) (S : A.M.Sub ι) (n : A.X ℓ) : A.matrixPrimeDef_10 ℓ t S n = 0 := by
  rw [matrixPrimeDef_10, matrix_ne_lem_22, witt_subspace_eq_zero_of_matrix_lem_4 ℓ h, convex_measure_eq_of_matrix_lem_22 h, prime_eq_zero_lem_42, convex_measure_eq_of_matrix_lem_8 ℓ h]
  simp
theorem log_prime_mem_of_matrix_lem (t : Matrix κ ι ℤ) (hS : A.ConvexMeasureNs104 S) :
    d.convex_measure_eq_lem_7024 S t = d.logSumDef_18 ν S - d.logSumDef_18 ν (card_eq_lem_12 t S) - d.logSumDef_18 ν (MatrixLinearNs110.IsAbsExistsPred156 t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ * A.matrixPrimeDef_10 ℓ t S (ν.n ℓ) +
        ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1 * A.matrixMatrixPrimeDef_2 ℓ.1 t S) := by
  rw [convex_measure_eq_lem_7024, MatrixLinearNs110.tau_2, ← (log_prime_eq_of_matrix_lem (d.summable t S hS)).sum_add_tsum_subtype_compl ν.supp]
  simp only [logSumDef_18, matrixPrimeDef_10, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring
theorem log_sum_le_of_matrix_prime_lem (t : Matrix κ ι ℤ) (hS : A.ConvexMeasureNs104 S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.logSumDef_18 ν S - d.logSumDef_18 ν (card_eq_lem_12 t S) - d.logSumDef_18 ν (MatrixLinearNs110.IsAbsExistsPred156 t S) + ∑ ℓ ∈ s, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ t S ≤
      d.convex_measure_eq_lem_7024 S t := by
  classical
  have tau : ∑ ℓ ∈ s, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ t S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ t S ≤ A.tau_2 t S := by
    rw [← Finset.sum_union hs]
    exact (log_prime_eq_of_matrix_lem (d.summable t S hS)).sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have absDef_436 : 0 ≤ ∑ ℓ ∈ ν.supp, Real.log ℓ * A.matrixPrimeDef_10 ℓ t S (ν.n ℓ) :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (d.convex_measure_le_of_matrix_prime_lem ℓ t hS _)
  simp only [matrixPrimeDef_10, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at absDef_436
  simp only [convex_measure_eq_lem_7024, logSumDef_18]
  linarith
theorem convex_measure_eq_lem_5944 (S : A.M.Sub ι) : d.logSumDef_18 (ConvexMeasureNs.triv A) S = d.deg S := by simp [logSumDef_18, ConvexMeasureNs.triv]
theorem convex_measure_eq_zero_lem_158 (y : A.M.F) : d.logSumDef_14 (ConvexMeasureNs.triv A) y = d.D y := by simp [logSumDef_14, ConvexMeasureNs.triv]
theorem convex_measure_eq_zero_lem_26 : d.logSumDef_18 ν (⊥ : A.M.Sub ι) = 0 := by simp [logSumDef_18, d.matrix_linear_eq_zero_lem_1686, prime_eq_zero_lem_42]
theorem matrix_eq_zero_lem_238 : d.logSumDef_18 ν (⊤ : A.M.Sub ι) = 0 := by simp [logSumDef_18, d.matrix_log_prime_eq_zero_lem, witt_subspace_eq_zero_of_prime_lem _ (ν.convex_measure_eq_lem_7024 _)]
theorem convex_measure_eq_of_matrix_lem_136 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.ConvexMeasureNs104 S) :
    d.convex_measure_eq_lem_7024 S t = d.logSumDef_18 ν S - d.logSumDef_18 ν (MatrixLinearNs110.IsAbsExistsPred156 t S) := by
  rw [d.log_prime_mem_of_matrix_lem ν t hS, convex_measure_eq_of_matrix_lem_22 h, d.convex_measure_eq_zero_lem_26]
  simp [convex_measure_eq_zero_of_matrix_prime_lem _ h, matrix_ne_lem_22, witt_subspace_eq_zero_of_matrix_lem_4 _ h]
theorem convex_measure_eq_lem_4464 {S' : A.M.Sub κ} (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') :
    d.logSumDef_18 ν (matrix_linear_prop_lem_1388 S S') = d.logSumDef_18 ν S + d.logSumDef_18 ν S' := by
  simp only [logSumDef_18, d.convex_measure_eq_lem_4092 S S' hS hS', convex_measure_eq_lem_7556, mul_add, Finset.sum_add_distrib]
  ring
theorem sum_eq_lem_2464 {U : ι → A.M.Sub Unit} (h : ∀ j, A.ConvexMeasureNs104 (U j)) :
    d.logSumDef_18 ν (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ∑ j, d.logSumDef_18 ν (U j) := by
  simp only [logSumDef_18, d.sum_eq_lem_778 h, sum_eq_lem_1120, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem integrable_log_prime_eq_lem (h : A.ConvexMeasureReductionNs2 y) : d.logSumDef_14 ν y = -∫ a, d.logSumDef_18 ν (y.step a) := by
  have int : ∀ ℓ : Nat.Primes, Integrable fun a => Real.log ℓ * A.primePrimeDef_26 ℓ (y.step a) (ν.n ℓ) := fun ℓ =>
    (FilteredRingGrading.integrable_eq_lem_136 h.1 (fun S => A.primePrimeDef_26 ℓ S (ν.n ℓ)) (prime_eq_zero_lem_42 ℓ _) (witt_subspace_eq_zero_of_prime_lem ℓ (ν.convex_measure_eq_lem_7024 ℓ))).const_mul _
  simp only [logSumDef_14, D, logSumDef_18, integral_eq_of_prime_lem_2 _ h.1 (ν.convex_measure_eq_lem_7024 _)]
  rw [integral_add (d.integrable_le_lem_16 h) (integrable_finsetSum _ fun ℓ _ => int ℓ),
    integral_finsetSum _ fun ℓ _ => int ℓ]
  simp only [integral_const_mul]
  ring
theorem sum_mem_lem_882 (h : A.ConvexMeasureReductionNs2 y) {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) :
    d.logSumDef_14 ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.logSumDef_18 ν (y.step i) := by
  rw [d.integrable_log_prime_eq_lem ν h, (convex_measure_iff_lem_166.2 hy).sum_integral_mem_lem_10 one_pos (d.logSumDef_18 ν) (d.convex_measure_eq_zero_lem_26 ν)
    (d.matrix_eq_zero_lem_238 ν) (mul_one _).ge]
  simp
theorem _root_.PlacedTensorLiouville.MatrixLinearNs110.sum_mem_of_prime_lem_12 (ℓ : Nat.Primes) {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).convex_measure_eq_lem_7024 n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.primePrimeDef_26 ℓ (y.step i) n := by
  have hy' := convex_measure_iff_lem_166.2 hy
  rw [integral_eq_of_prime_lem_2 ℓ (hy'.convex_measure_eq_lem_52 one_pos) hn,
    hy'.sum_integral_mem_lem_10 one_pos (fun S => A.primePrimeDef_26 ℓ S n) (prime_eq_zero_lem_42 ℓ n) (witt_subspace_eq_zero_of_prime_lem ℓ hn) (mul_one _).ge]
  simp
theorem log_le_lem_1104 {C : ℝ} (hC : d.IsLogLePred24 C) (hδ : 0 < δ) (hR : δ ≤ R) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z)
    (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R) :
    d.logSumDef_14 ν (y ⊞₂ z) ≤ d.logSumDef_14 ν y + d.logSumDef_14 ν z + C * R * Real.log (2 * R / δ) := by
  have box := hC y z δ R hδ hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
  have part := (d.log_prime_eq_lem_8 hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (matrix_linear_le_lem_1636 ℓ y z)
  have col := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.convex_measure_le_of_prime_lem_18 hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz ℓ (ν.n ℓ) (ν.convex_measure_eq_lem_7024 ℓ)) (Real.log_natCast_nonneg ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at col
  simp only [logPrimeSumDef_4] at box
  simp only [logSumDef_14]
  linarith
theorem _root_.PlacedTensorLiouville.MatrixLinearNs110.sum_mem_of_prime_lem_6 {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.wittSubspaceDef_534 u y z = ∑ ℓ ∈ s, A.padicValLogPrimeDef ℓ u y z := by
  refine finsum_eq_sum_of_support_subset _ fun ℓ hℓ => hs ℓ (by_contra fun h => hℓ ?_)
  change A.padicValLogPrimeDef ℓ u y z = 0
  rw [padicValLogPrimeDef, padicValInt.eq_zero_of_not_dvd h, Nat.cast_zero, ((A.pl ℓ).abs_eq_zero_lem_218 z z).2.2.2.1, Place.convex_measure_eq_zero_lem_268, mul_zero]
theorem _root_.PlacedTensorLiouville.MatrixLinearNs110.log_abs_le_lem_176 {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.wittSubspaceDef_534 u y z| ≤ Real.log |(u : ℝ)| * (norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) := by
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  have one : ∀ ℓ : Nat.Primes, |A.padicValLogPrimeDef ℓ u y z| ≤
      Real.log ℓ * padicValInt ℓ u * (norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) := fun ℓ => by
    obtain ⟨-, -, convex_measure_eq_lem_4730, base, -⟩ := (A.pl ℓ).abs_eq_zero_lem_218 z z
    have h := (A.pl ℓ).abs_le_lem_1136 y ((A.pl ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • z))
    rw [← base, convex_measure_eq_lem_4730 (padicValInt ℓ u) 0, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at h
    rw [padicValLogPrimeDef, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)
  rw [sum_mem_of_prime_lem_6 hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ℓ _ => one ℓ).trans ?_)
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _))
  exact sum_le_hasSum _ (fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (padic_val_has_sum_log_eq_lem u)

end ConvexMeasureNs62
end PlacedTensorLiouville
