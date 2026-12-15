import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176

namespace CoreArithmeticNs2754
variable {A : ConvexMeasureReductionNs} {q : Nat.Primes}
theorem core_arithmetic_le_lem_6820 (midpoint : CoreArithmeticNs142) {c : ℝ} (absDef_436 : LogPrimeAbsStruct A c) {U T : A.M.F} {h : SchemesCurvesNs400} {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.ConvexMeasureReductionNs2 U) (convexMeasureDef_462 : ConvexMeasureNs2026.ConvexMeasureNs836 U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * norm_integral_eq_of_measurable_lem U.matrix_linear_eq_lem_3254 ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2) (c₁ : A.B.suppSumDef q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.suppSumDef q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.mvpoly_poly_coeff_ne_zero_lem q).b T ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (μ • U)) - ε * B - 2 * θ * B * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 ≤
      (A.mvpoly_poly_coeff_ne_zero_lem q).b T ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((2⁻¹ * μ) • (U ⊞₂ h • U))) := by
  have MatrixLinearNs996 : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * norm_integral_eq_of_measurable_lem U.matrix_linear_eq_lem_3254 := mul_nonneg μ.2 (convex_measure_eq_zero_lem_728 _)
  have constantZero : 0 ≤ B := s0.trans hB
  have IsSumEqZeroPred6 : ∀ y z : A.M.F, (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (h • y) = h • (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 y ∧
      (A.mvpoly_poly_coeff_ne_zero_lem q).b (h • z) (h • (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 y) = (A.mvpoly_poly_coeff_ne_zero_lem q).b z ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 y) := fun y z => A.convex_measure_eq_lem_3856 q h y z _
  have norm : norm_integral_eq_of_measurable_lem (h • U).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem U.matrix_linear_eq_lem_3254 := by
    rw [← (A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_38, ← (A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_38, (IsSumEqZeroPred6 U U).1, ← _root_.dist_smul h ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 U),
      (A.witt_subspace_eq_lem_2598 q h Chain2.o).2]
  have cross : ∀ w Θ : A.M.F, A.ConvexMeasureReductionNs2 w → A.ConvexMeasureReductionNs2 Θ → ConvexMeasureNs2026.ConvexMeasureNs836 w R → ConvexMeasureNs2026.ConvexMeasureNs836 Θ R → norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem U.matrix_linear_eq_lem_3254 →
      A.B.suppSumDef q ((N : ℝ≥0) • w) Θ ≤ η → A.B.primeDef_90 q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 := fun w Θ f f' l l' e hc => by
    refine (absDef_436.cross q w Θ R N μ f f' l l' MatrixLinearNs996).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.mvpoly_poly_coeff_ne_zero_lem q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.matrix_linear_eq_lem_120 h) convexMeasureDef_462 (CoreArithmeticNs1618.convex_measure_le_lem_210 convexMeasureDef_462 h) norm c₁)
    (cross (h • U) U (fin.matrix_linear_eq_lem_120 h) fin (CoreArithmeticNs1618.convex_measure_le_lem_210 convexMeasureDef_462 h) convexMeasureDef_462 rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + norm_integral_eq_of_measurable_lem (μ • U).matrix_linear_eq_lem_3254 * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2)) (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toConvexMeasureNs210.convex_measure_eq_lem_4068 h μ U).symm
  have IsSumZmodLePred8 := (abs_le.1 (((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 T (h • T)).2.2.2.2 ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (μ • h • U)) Chain2.o
    ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 _ T).2.1 (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_570)).1
  rw [(A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_268, (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_268, (A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884, norm] at IsSumZmodLePred8
  have statement_type_bridge : (A.mvpoly_poly_coeff_ne_zero_lem q).b (h • T) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (μ • h • U)) = (A.mvpoly_poly_coeff_ne_zero_lem q).b T ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (μ • U)) := by
    rw [swap, (IsSumEqZeroPred6 (μ • U) T).1, (IsSumEqZeroPred6 (μ • U) T).2]
  have prod := mul_le_mul ((FilteredRingGrading.abs_le_lem_1176 (L := A.M.Sub Unit) A.mass_2 T (h • T)).trans hT) hB s0 (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) constantZero
  have := mul_le_mul_of_nonneg_left err (convex_measure_eq_zero_lem_728 T.matrix_linear_eq_lem_3254)
  rw [mul_smul, convex_measure_eq_lem_5054 μ]
  linarith
end CoreArithmeticNs2754

theorem core_arithmetic_eq_lem_8220 : IsCoreArithmeticEqPred1886 := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, core_arithmetic_eq_of_prime_lem_4⟩ := R.card_eq_lem_300
  have all := (gram K dep τ hN hS).all
  have matrixLinearDef_936 : 0 ≤ tac_step_4 K.S (absDef_20 K dep τ) 0 := Real.sqrt_nonneg _
  generalize tac_step_4 K.S (absDef_20 K dep τ) 0 = g at core_arithmetic_eq_of_prime_lem_4 all matrixLinearDef_936
  have CoreArithmeticNs3418 := hN.core_arithmetic_le_lem_6550
  have artin_galois_eq_lem_1644 := hN.tendsto_eventually_lem_46
  have h_eq_hyp_1962 := hN.convex_measure_lt_lem_126 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.core_arithmetic_lt_lem_774
    rw [← hN.core_arithmetic_eq_lem_2562]
    ring
  have matrix_linear_eq_lem_4016 : 100 * K.coreArithmeticDef_1504 60 ≤ K.lam := (hN.core_arithmetic_le_lem_574 (by norm_num)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
  have h_le_hyp_9178 : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left artin_galois_eq_lem_1644.le (hN.convex_measure_le_lem_26 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem (R.U l).matrix_linear_eq_lem_3254 ≤ m * (g / √2 ^ l + 2 * K.coreArithmeticDef_1504 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (core_arithmetic_eq_of_prime_lem_4 l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have core_arithmetic_exists_lem_50 : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.coreArithmeticDef_1504 29) ^ 2 := by
      rw [hB, hθ, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
      field_simp
    have h₃ : 100 ≤ K.coreArithmeticDef_1504 29 := le_trans (by linarith [hN.core_arithmetic_le_lem_5704 (i := 30) (by norm_num)])
      (hN.core_arithmetic_le_lem_574 (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.core_arithmetic_le_lem_1700 K.S.val_fld_6058.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.mvpoly_poly_coeff_ne_zero_lem q).b T (R.IsConvexMeasureExistsPred2 q m) - l * (ε * B + 2 * θ * B * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254) ≤
      (A.mvpoly_poly_coeff_ne_zero_lem q).b T ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, CoreArithmeticLawsNs.IsConvexMeasureExistsPred2]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem (R.U l).matrix_linear_eq_lem_3254 ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self matrixLinearDef_936 (root l).1]
      have step := CoreArithmeticNs2754.core_arithmetic_le_lem_6820 midpoint K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.twist (core_arithmetic_eq_of_prime_lem_4 l lt.le).1.1 (core_arithmetic_eq_of_prime_lem_4 l lt.le).1.2.1 core_arithmetic_exists_lem_50
        (hθ ▸ (div_le_one (hN.core_arithmetic_le_lem_4584 25)).2 (hN.convex_measure_le_lem_26 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2 (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_le_lem_1136 T ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.coreArithmeticDef_1504 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have MatrixLinearNs2180 := convex_measure_eq_zero_lem_728 T.matrix_linear_eq_lem_3254
  have ideal_zmod_eventually_lem : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have constantZero : 0 ≤ B := hB ▸ by positivity
  have tot : (A.mvpoly_poly_coeff_ne_zero_lem q).b T (R.IsConvexMeasureExistsPred2 q m) ≤ m * ((K.lam + 2 * K.coreArithmeticDef_1504 2) * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) MatrixLinearNs2180
    have h₂ := mul_le_mul_of_nonneg_right ideal_zmod_eventually_lem (show 0 ≤ ε * B + 2 * θ * B * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254) =
        m * (2 * K.coreArithmeticDef_1504 2 * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have artin_galois_le_lem_818 : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.IsSchemesCurvesNeZeroPred10.1]
  have h_eq_hyp_896 := hN.convex_measure_lt_lem_126 2
  have fst : K.L * (K.lam + 2 * K.coreArithmeticDef_1504 2) ≤ K.coreArithmeticDef_1504 11 * K.J := by
    have h₁ : K.L * K.lam = K.coreArithmeticDef_1504 13 * K.J := by rw [← CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6186]
    have h₂ : K.L * K.coreArithmeticDef_1504 2 = K.coreArithmeticDef_1504 15 * K.J := CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6186 2
    have h₃ := mul_le_mul_of_nonneg_right (hN.core_arithmetic_le_lem_574 (i := 11) (j := 13) (by norm_num)) hN.core_arithmetic_le_lem_4924.le
    have h₄ := mul_le_mul_of_nonneg_right (hN.core_arithmetic_le_lem_574 (i := 11) (j := 15) (by norm_num)) hN.core_arithmetic_le_lem_4924.le
    have h₅ := mul_pos (hN.convex_measure_lt_lem_126 11) hN.core_arithmetic_le_lem_4924
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.coreArithmeticDef_1504 2) * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 + (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.coreArithmeticDef_1504 2) * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right artin_galois_le_lem_818 (by positivity)
    _ = K.L * (K.lam + 2 * K.coreArithmeticDef_1504 2) * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.core_arithmetic_eq_lem_2562]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst MatrixLinearNs2180) le_rfl

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
