module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart5
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogAbsLe
import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLogPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs62
open MatrixLinearNs110
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem log_le_of_prime_lem_32 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ :=
  Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
private theorem sum_eq_of_prime_lem_6 (ℓ : Nat.Primes) (X : Nat.Primes → ℝ) :
    ∑' val_fld_2370, (if val_fld_2370 = ℓ then (-1 : ℝ) else 0) * X val_fld_2370 = -X ℓ := by
  rw [tsum_eq_single ℓ fun b hb => by simp [hb]]
  simp
private theorem core_arithmetic_eventually_lem_16 (hy : ConvexMeasureNs1194 y δ R) : 0 ≤ R := by
  by_contra hR
  have h := congrArg ConvexMeasureNs2062.val (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
  have hm : ConvexMeasureNs2062.val (⊤ : A.M.Sub Unit) = 1 := ConvexMeasureNs826.sum_mem_lem_2074.trans A.mass
  rw [CoreArithmeticExtendNs4.val_bot, hm] at h
  exact one_ne_zero h

theorem integrable_le_lem_16 (h : A.ConvexMeasureReductionNs2 y) : Integrable fun a => d.deg (y.step a) :=
  FilteredRingGrading.integrable_eq_lem_136 h.1 (fun S => d.deg S) d.matrix_linear_eq_zero_lem_1686 d.matrix_log_prime_eq_zero_lem
theorem convex_measure_eq_zero_lem_348 (h : A.ConvexMeasureReductionNs2 y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem witt_subspace_eq_lem_1384 : d.D 0 = 0 := by
  simp [D, FilteredRingGrading.convex_measure_ne_zero_lem_168, apply_ite d.deg, matrix_log_prime_eq_zero_lem, matrix_linear_eq_zero_lem_1686]
theorem convex_measure_eq_lem_822 {S : A.M.Sub Unit} : d.D (FilteredRingGrading.propIndicator S) = -d.deg S := by
  have : (fun a => d.deg ((FilteredRingGrading.propIndicator S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    ext a
    simp only [FilteredRingGrading.convex_measure_le_lem_1502, Set.indicator_apply, Set.mem_Ioc]
    by_cases h0 : a ≤ 0
    · simp [h0, not_lt.2 h0, matrix_log_prime_eq_zero_lem]
    · by_cases h1 : a ≤ 1 <;> simp [h0, h1, lt_of_not_ge h0, matrix_linear_eq_zero_lem_1686]
  simp [D, this, integral_indicator_const _ measurableSet_Ioc]
theorem convex_measure_eq_lem_2552 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (h : A.ConvexMeasureReductionNs2 y) : d.D (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = d.D y := by
  simp only [D, ConvexMeasureNs210.convex_measure_eq_lem_2926, d.act g _ (h.2 _)]
theorem convex_measure_eq_lem_1554 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : d.D ((ξ • y).convex_measure_eq_lem_126 c) = ξ * d.D y := by
  rw [show d.D ((ξ • y).convex_measure_eq_lem_126 c) = d.D (ξ • y) from
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [CoreArithmeticNs3666.zero_smul', witt_subspace_eq_lem_1384, NNReal.coe_zero, zero_mul]
  · simp only [D, FilteredRingGrading.convex_measure_eq_lem_7182 hξ]
    rw [Measure.integral_comp_div (fun a => d.deg (y.step a)) (ξ : ℝ), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem convex_measure_exists_lem_156 (h : A.ConvexMeasureReductionNs2 y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, d.D (y.convex_measure_prop_lem δ θ hδ) ≤ d.D y := by
  obtain ⟨θ, hθ, hle⟩ := FilteredRingGrading.integral_exists_lem_4 h.1 hδ (fun S => -d.deg S) (by simp [matrix_linear_eq_zero_lem_1686]) (by simp [matrix_log_prime_eq_zero_lem])
    fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
  exact ⟨θ, hθ, by simpa only [D, integral_neg] using hle⟩
theorem convex_measure_eventually_lem_166 (h : A.ConvexMeasureReductionNs2 y) (a : ℝ≥0) : d.D (y.convex_measure_le_lem_8 a) ≤ d.D y := by
  simp only [D, neg_le_neg_iff]
  refine integral_mono (d.integrable_le_lem_16 h) (d.integrable_le_lem_16 (h.convex_measure_le_lem_8 a)) fun b => ?_
  simp only [FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs <;> simp [matrix_log_prime_eq_zero_lem, matrix_linear_eq_zero_lem_1686, d.nonpos _ (h.2 b)]
theorem convex_measure_eventually_lem_148 : ∀ᶠ C in atTop, d.IsTensorLiouvilleLePred4 C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √IsAbsIntegralLePred) * Real.pi)] with C hC x δ θ hδ a hx
  have hσ : 0 ≤ x.norm := (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hx).2 ▸ convex_measure_eq_zero_lem_728 _
  have core_arithmetic_exists_lem_630 : ∀ b, (((A.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a).step b = ⊤ ∨ (((A.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a).step b = ⊥ ∨
      ∃ b', |b' - b| ≤ δ ∧ (((A.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a).step b = (A.F x).step b' := by
    intro b
    simp only [FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_lem_5548]
    split_ifs
    · exact .inl rfl
    · refine .inr (.inr ⟨_, ?_, rfl⟩)
      have e : δ * ((b - θ) / δ) = b - θ := mul_div_cancel₀ _ hδ.ne'
      have h1 := mul_le_mul_of_nonneg_left (Int.le_ceil ((b - θ) / δ)) hδ.le
      have h2 := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((b - θ) / δ)) hδ
      rw [abs_le]
      constructor <;> linarith
    · exact .inr (.inl rfl)
  have fin : A.ConvexMeasureReductionNs2 (((A.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a) := ⟨FilteredRingGrading.convex_measure_finite_lem_16 _ θ hδ a, fun b => by
    rcases core_arithmetic_exists_lem_630 b with e | e | ⟨b', -, e⟩ <;> rw [e]
    exacts [MatrixLinearNs110.convex_measure_eq_lem_3958, MatrixLinearNs110.convex_measure_eq_lem_6724, MatrixLinearNs110.convex_measure_eq_lem_6330 ⟨x, b', hx, rfl⟩]⟩
  refine ⟨fin, ?_⟩
  have hs : 0 < x.norm + δ := by linarith
  have hle : d.D (((A.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a) ≤
      ∫ b, (3 + 4 * √IsAbsIntegralLePred) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by
    rw [D, ← integral_neg]
    refine integral_mono (d.integrable_le_lem_16 fin).neg ((integral_lt_of_integrable_lem hs).const_mul _) fun b => ?_
    have hpos : 0 ≤ (3 + 4 * √IsAbsIntegralLePred) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by positivity
    rcases core_arithmetic_exists_lem_630 b with e | e | ⟨b', hb, e⟩
    · rw [e, matrix_log_prime_eq_zero_lem, neg_zero]
      exact hpos
    · rw [e, matrix_linear_eq_zero_lem_1686, neg_zero]
      exact hpos
    · have h1 := d.step _ ⟨x, b', hx, rfl⟩
      rw [A.toConvexMeasureNs210.convex_measure_eq_lem_6322 hx] at h1
      have h2 := convex_measure_le_of_abs_lem_32 hσ hδ hb
      rw [e]
      linarith
  rw [integral_const_mul, convex_measure_eq_of_integral_lem hs] at hle
  rw [(A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hx).2]
  have := mul_le_mul_of_nonneg_right hC hs.le
  linarith
theorem expDef_50 : ∀ᶠ C in atTop, d.IsLogLePred24 C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
  have hL : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key := d.log_sum_le_of_prime_lem_36 hδ hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz (fun S => d.deg S) d.matrix_linear_eq_zero_lem_1686 d.matrix_log_prime_eq_zero_lem (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by simp [abs_of_nonneg (log_le_of_prime_lem_32 ℓ)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.matrix_card_le_lem_2 hS hS'
  have := mul_le_mul_of_nonneg_right hC hL
  simp only [logPrimeSumDef_4, D]
  linarith

include d in
theorem convex_measure_le_of_prime_lem_18 (hδ : 0 < δ) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).convex_measure_eq_lem_7024 n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.suppSumDef ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  have key := d.log_sum_le_of_prime_lem_36 hδ (le_max_right R δ) polynomial_rings_eq_lem_7266 abelianHeightsDef_16 (hy.convex_measure_lt_lem_136 (le_max_left R δ))
    (hz.convex_measure_lt_lem_136 (le_max_left R δ)) (fun S => A.primePrimeDef_26 ℓ S n) (MatrixLinearNs110.prime_eq_zero_lem_42 ℓ n) (MatrixLinearNs110.witt_subspace_eq_zero_of_prime_lem ℓ hn)
    (fun val_fld_2370 => if val_fld_2370 = ℓ then -1 else 0) (1 / Real.log 2) (fun val_fld_2370 => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [sum_eq_of_prime_lem_6, mul_zero, sub_zero] at key
    rw [MatrixLinearNs110.integral_eq_of_prime_lem_2 ℓ polynomial_rings_eq_lem_7266.1 hn, MatrixLinearNs110.integral_eq_of_prime_lem_2 ℓ abelianHeightsDef_16.1 hn,
      MatrixLinearNs110.integral_eq_of_prime_lem_2 ℓ (polynomial_rings_eq_lem_7266.box abelianHeightsDef_16).1 hn]
    linarith
  · have h2 : Real.log 2 ≤ Real.log val_fld_2370 := Real.log_le_log two_pos (by exact_mod_cast val_fld_2370.2.two_le)
    split_ifs
    · rw [abs_neg, abs_one, one_div, inv_mul_eq_div, le_div_iff₀ (Real.log_pos one_lt_two), one_mul]
      exact h2
    · rw [abs_zero]
      positivity
  · simp only [sum_eq_of_prime_lem_6]
    linarith [MatrixLinearNs110.convex_measure_le_lem_3290 ℓ d hS hS' n]
include d in
theorem convex_measure_le_of_prime_lem_20 (hδ : 0 < δ) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R) (P : Nat.Primes) :
    dist (A.primeDef_126 P (y ⊞₂ z)) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P z) ^ 2 ≤ 8 * R * A.suppSumDef P y z ∧
      tensorLiouvilleDef_126 (A.primeDef_126 P y) (A.primeDef_126 P z) ≤ tensorLiouvilleDef_126 y z + 4 * R * A.suppSumDef P y z := by
  have hR := core_arithmetic_eventually_lem_16 hy
  have hl := mul_le_mul_of_nonneg_left (d.abs_integral_le_of_prime_lem hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz P) (by linarith : 0 ≤ 2 * (R + R))
  obtain ⟨h1, h2⟩ := FilteredRingGrading.abs_integral_le_lem_4 (MatrixLinearNs110.abs_sum_integral_mem_lem_2 P (ConvexMeasureNs1194.box hδ hy hz)).computable_exists_lem_38
    (ConvexMeasureNs1194.box hδ (MatrixLinearNs110.abs_sum_integral_mem_lem_2 P hy) (MatrixLinearNs110.abs_sum_integral_mem_lem_2 P hz)).computable_exists_lem_38
  have e1 := convex_measure_le_lem_3988 y z
  have e2 := convex_measure_le_lem_3988 (A.primeDef_126 P y) (A.primeDef_126 P z)
  rw [MatrixLinearNs110.convex_measure_eq_lem_3584, MatrixLinearNs110.convex_measure_eq_lem_3584] at e2
  rw [MatrixLinearNs110.convex_measure_eq_lem_3584] at h2
  constructor <;> linarith

variable (ν : ConvexMeasureNs A) {S : A.M.Sub ι}
include d in
theorem convex_measure_le_of_matrix_prime_lem (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.ConvexMeasureNs104 S) (n : A.X ℓ) :
    0 ≤ A.matrixPrimeDef_10 ℓ t S n := by
  have hK : (A.pl ℓ).T.ConvexMeasureNs26 (A.IsPolynomialRingsExistsPred102 ℓ S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) := by
    rw [← MatrixLinearNs110.core_arithmetic_eq_of_matrix_lem_190]
    exact (A.prop_fld_224 ℓ _).1
  have := (A.pl ℓ).T.convex_measure_le_of_matrix_lem_28 (n := n.pt.1) t (A.prop_fld_224 ℓ S).1 hK (A.prop_fld_224 ℓ (MatrixLinearNs110.IsAbsExistsPred156 t S)).1
    (A.convex_measure_eq_of_matrix_lem_88 ℓ t S) (MatrixLinearNs110.log_ne_zero_of_matrix_lem ℓ (d.summable t S hS)) n.pt.2
  rw [← MatrixLinearNs110.core_arithmetic_eq_of_matrix_lem_190] at this
  simp only [MatrixLinearNs110.matrixPrimeDef_10, MatrixLinearNs110.primePrimeDef_26, MatrixLinearNs110.matrixMatrixPrimeDef_2]
  linarith
theorem _root_.PlacedTensorLiouville.MatrixLinearNs110.convex_measure_eq_zero_of_matrix_prime_lem [DecidableEq ι] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1) (S : A.M.Sub ι) (n : A.X ℓ) : A.matrixPrimeDef_10 ℓ t S n = 0 := by
  simp [MatrixLinearNs110.matrixPrimeDef_10, MatrixLinearNs110.matrix_ne_lem_22, MatrixLinearNs110.witt_subspace_eq_zero_of_matrix_lem_4 ℓ h, MatrixLinearNs110.convex_measure_eq_of_matrix_lem_22 h, MatrixLinearNs110.prime_eq_zero_lem_42,
    MatrixLinearNs110.convex_measure_eq_of_matrix_lem_8 ℓ h]
theorem log_prime_mem_of_matrix_lem (t : Matrix κ ι ℤ) (hS : A.ConvexMeasureNs104 S) :
    d.convex_measure_eq_lem_7024 S t = d.logSumDef_18 ν S - d.logSumDef_18 ν (card_eq_lem_12 t S) - d.logSumDef_18 ν (MatrixLinearNs110.IsAbsExistsPred156 t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ * A.matrixPrimeDef_10 ℓ t S (ν.n ℓ) +
        ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1 * A.matrixMatrixPrimeDef_2 ℓ.1 t S) := by
  have h2 := (MatrixLinearNs110.log_prime_eq_of_matrix_lem (d.summable t S hS)).sum_add_tsum_compl (s := ν.supp)
  change _ + ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, _ = _ at h2
  simp only [convex_measure_eq_lem_7024, logSumDef_18, MatrixLinearNs110.tau_2, MatrixLinearNs110.matrixPrimeDef_10, ← h2, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring
theorem log_sum_le_of_matrix_prime_lem (t : Matrix κ ι ℤ) (hS : A.ConvexMeasureNs104 S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.logSumDef_18 ν S - d.logSumDef_18 ν (card_eq_lem_12 t S) - d.logSumDef_18 ν (MatrixLinearNs110.IsAbsExistsPred156 t S) + ∑ ℓ ∈ s, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ t S ≤
      d.convex_measure_eq_lem_7024 S t := by
  have hsum := MatrixLinearNs110.log_prime_eq_of_matrix_lem (d.summable t S hS)
  have h1 := hsum.sum_le_tsum (ν.supp ∪ s) fun ℓ _ =>
    mul_nonneg (log_le_of_prime_lem_32 ℓ) (by rw [MatrixLinearNs110.matrix_ne_lem_22]; exact ENNReal.toReal_nonneg)
  rw [Finset.sum_union hs.symm] at h1
  have h2 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.convex_measure_le_of_matrix_prime_lem ℓ t hS (ν.n ℓ)) (log_le_of_prime_lem_32 ℓ)
  simp only [MatrixLinearNs110.matrixPrimeDef_10, mul_zero, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const_zero] at h2
  simp only [logSumDef_18, convex_measure_eq_lem_7024, MatrixLinearNs110.tau_2] at h1 ⊢
  linarith
theorem convex_measure_eq_lem_5944 (S : A.M.Sub ι) : d.logSumDef_18 (ConvexMeasureNs.triv A) S = d.deg S := by
  simp [logSumDef_18, ConvexMeasureNs.triv]
theorem convex_measure_eq_zero_lem_158 (y : A.M.F) : d.logSumDef_14 (ConvexMeasureNs.triv A) y = d.D y := by
  simp [logSumDef_14, ConvexMeasureNs.triv]
theorem convex_measure_eq_zero_lem_26 : d.logSumDef_18 ν (⊥ : A.M.Sub ι) = 0 := by
  simp [logSumDef_18, matrix_linear_eq_zero_lem_1686, MatrixLinearNs110.prime_eq_zero_lem_42]
theorem matrix_eq_zero_lem_238 : d.logSumDef_18 ν (⊤ : A.M.Sub ι) = 0 := by
  simp [logSumDef_18, matrix_log_prime_eq_zero_lem, MatrixLinearNs110.witt_subspace_eq_zero_of_prime_lem _ (ν.convex_measure_eq_lem_7024 _)]
theorem convex_measure_eq_of_matrix_lem_136 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.ConvexMeasureNs104 S) :
    d.convex_measure_eq_lem_7024 S t = d.logSumDef_18 ν S - d.logSumDef_18 ν (MatrixLinearNs110.IsAbsExistsPred156 t S) := by
  simp [convex_measure_eq_lem_7024, logSumDef_18, MatrixLinearNs110.convex_measure_eq_of_matrix_lem_22 h, matrix_linear_eq_zero_lem_1686, MatrixLinearNs110.convex_measure_eq_of_matrix_lem_8 _ h, MatrixLinearNs110.tau_2, MatrixLinearNs110.matrix_ne_lem_22,
    MatrixLinearNs110.witt_subspace_eq_zero_of_matrix_lem_4 _ h]
theorem convex_measure_eq_lem_4464 {S' : A.M.Sub κ} (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') :
    d.logSumDef_18 ν (matrix_linear_prop_lem_1388 S S') = d.logSumDef_18 ν S + d.logSumDef_18 ν S' := by
  simp only [logSumDef_18, d.convex_measure_eq_lem_4092 S S' hS hS', MatrixLinearNs110.convex_measure_eq_lem_7556, mul_add, Finset.sum_add_distrib]
  ring
theorem sum_eq_lem_2464 {U : ι → A.M.Sub Unit} (h : ∀ j, A.ConvexMeasureNs104 (U j)) :
    d.logSumDef_18 ν (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ∑ j, d.logSumDef_18 ν (U j) := by
  simp only [logSumDef_18, d.sum_eq_lem_778 h, MatrixLinearNs110.sum_eq_lem_1120, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem integrable_log_prime_eq_lem (h : A.ConvexMeasureReductionNs2 y) : d.logSumDef_14 ν y = -∫ a, d.logSumDef_18 ν (y.step a) := by
  have hb (ℓ : Nat.Primes) : Integrable fun a => A.primePrimeDef_26 ℓ (y.step a) (ν.n ℓ) :=
    FilteredRingGrading.integrable_eq_lem_136 h.1 (A.primePrimeDef_26 ℓ · (ν.n ℓ)) (MatrixLinearNs110.prime_eq_zero_lem_42 ℓ _) (MatrixLinearNs110.witt_subspace_eq_zero_of_prime_lem ℓ (ν.convex_measure_eq_lem_7024 ℓ))
  simp only [logSumDef_14, D, logSumDef_18, MatrixLinearNs110.integral_eq_of_prime_lem_2 _ h.1 (ν.convex_measure_eq_lem_7024 _)]
  rw [integral_add (d.integrable_le_lem_16 h) (integrable_finsetSum _ fun ℓ _ => (hb ℓ).const_mul _),
    integral_finsetSum _ fun ℓ _ => (hb ℓ).const_mul _]
  simp only [integral_const_mul]
  ring
theorem sum_mem_lem_882 (h : A.ConvexMeasureReductionNs2 y) {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) :
    d.logSumDef_14 ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.logSumDef_18 ν (y.step i) := by
  rw [d.integrable_log_prime_eq_lem ν h, (convex_measure_iff_lem_166.2 hy).sum_integral_mem_lem_10 one_pos _ (d.convex_measure_eq_zero_lem_26 ν) (d.matrix_eq_zero_lem_238 ν)
    (r := R) (by simp)]
  simp
theorem _root_.PlacedTensorLiouville.MatrixLinearNs110.sum_mem_of_prime_lem_12 (ℓ : Nat.Primes) {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).convex_measure_eq_lem_7024 n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.primePrimeDef_26 ℓ (y.step i) n := by
  have hm := convex_measure_iff_lem_166.2 hy
  rw [MatrixLinearNs110.integral_eq_of_prime_lem_2 ℓ (hm.convex_measure_eq_lem_52 one_pos) hn,
    hm.sum_integral_mem_lem_10 one_pos (fun S => A.primePrimeDef_26 ℓ S n) (MatrixLinearNs110.prime_eq_zero_lem_42 ℓ n) (MatrixLinearNs110.witt_subspace_eq_zero_of_prime_lem ℓ hn) (r := R) (by simp)]
  simp
theorem log_le_lem_1104 {C : ℝ} (hC : d.IsLogLePred24 C) (hδ : 0 < δ) (hR : δ ≤ R) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z)
    (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R) :
    d.logSumDef_14 ν (y ⊞₂ z) ≤ d.logSumDef_14 ν y + d.logSumDef_14 ν z + C * R * Real.log (2 * R / δ) := by
  have hb := hC y z δ R hδ hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
  have hc := (d.log_prime_eq_lem_8 hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (log_le_of_prime_lem_32 ℓ) (MatrixLinearNs110.matrix_linear_le_lem_1636 ℓ y z)
  have hl := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.convex_measure_le_of_prime_lem_18 hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz ℓ _ (ν.convex_measure_eq_lem_7024 ℓ)) (log_le_of_prime_lem_32 ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hl
  simp only [logSumDef_14, logPrimeSumDef_4] at hb ⊢
  linarith
theorem _root_.PlacedTensorLiouville.MatrixLinearNs110.sum_mem_of_prime_lem_6 {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.wittSubspaceDef_534 u y z = ∑ ℓ ∈ s, A.padicValLogPrimeDef ℓ u y z :=
  finsum_eq_sum_of_support_subset _ fun ℓ hℓ =>
    Classical.byContradiction fun hns => Function.mem_support.1 hℓ <| by
    rw [MatrixLinearNs110.padicValLogPrimeDef, padicValInt.eq_zero_of_not_dvd fun hdvd => hns (hs ℓ hdvd), Nat.cast_zero,
      ((A.pl ℓ).abs_eq_zero_lem_218 z z).2.2.2.1, Place.convex_measure_eq_zero_lem_268, mul_zero]
theorem _root_.PlacedTensorLiouville.MatrixLinearNs110.log_abs_le_lem_176 {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.wittSubspaceDef_534 u y z| ≤ Real.log |(u : ℝ)| * (norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) := by
  classical
  set s : Finset Nat.Primes := u.natAbs.primeFactors.subtype Nat.Prime
  have hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s := fun ℓ hℓ =>
    Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd.1 hℓ, Int.natAbs_ne_zero.2 hu⟩)
  set f : Nat.Primes → ℝ := fun ℓ => Real.log ℓ * (padicValInt ℓ u : ℝ)
  have hsum : ∑ ℓ ∈ s, f ℓ = Real.log |(u : ℝ)| := by
    refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (padic_val_has_sum_log_eq_lem u)
    simp [f, padicValInt.eq_zero_of_not_dvd fun h => hℓ (hs ℓ h)]
  have hloc : ∀ ℓ : Nat.Primes, |A.padicValLogPrimeDef ℓ u y z| ≤ f ℓ * (norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) := fun ℓ => by
    have h_mem_hyp_3566 := ((A.pl ℓ).abs_eq_zero_lem_218 z z).2.2.1 (padicValInt ℓ u) 0
    simp only [((A.pl ℓ).abs_eq_zero_lem_218 z z).2.2.2.1] at h_mem_hyp_3566
    have hb := (A.pl ℓ).abs_le_lem_1136 y ((A.pl ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • z))
    rw [h_mem_hyp_3566, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at hb
    rw [MatrixLinearNs110.padicValLogPrimeDef, abs_mul, abs_of_nonneg (log_le_of_prime_lem_32 ℓ)]
    exact (mul_le_mul_of_nonneg_left hb (log_le_of_prime_lem_32 ℓ)).trans_eq (by ring)
  rw [MatrixLinearNs110.sum_mem_of_prime_lem_6 hu y z s hs, ← hsum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => hloc ℓ)

end ConvexMeasureNs62
end PlacedTensorLiouville
