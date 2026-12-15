import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace CoreArithmeticNs2080

theorem core_arithmetic_le_of_prime_lem_60 {A : ConvexMeasureReductionNs} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • x)) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 _ _).1.trans ?_
  rw [FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (FilteredRingGrading.abs_le_lem_1176 (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_1214 x y) (Nat.cast_nonneg m)

theorem core_arithmetic_eq_lem_21666 {A : ConvexMeasureReductionNs} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, NNReal.coe_natCast]

theorem core_arithmetic_le_lem_3558 {A : ConvexMeasureReductionNs} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [core_arithmetic_eq_lem_21666 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul schemes_curves_mem_lem_272 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem submodule_le_of_witt_mvpoly_lem {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.coreArithmeticDef_1504 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.core_arithmetic_le_lem_702 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.card_eq_lem_318.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.core_arithmetic_le_lem_702 45)) hK.card_eq_lem_318.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have core_arithmetic_eq_lem_23628 := hK.card_eq_lem_318.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith

end CoreArithmeticNs2080

open CoreArithmeticNs2080 in
theorem core_arithmetic_eq_lem_7390 : IsCoreArithmeticEqPred2618 := by
  intro val_fld_2900 core_arithmetic_eq_lem_19088 val_fld_5506 val_fld_6054 val_fld_4644 val_fld_2834 val_fld_1136 A n K hK σ _ _ _ Z z α γ a y hc
    h_eq_hyp_6500 hcard coeff_ne_zero_of_val_lem h_step_hyp_50916 val_fld_2332 h_tendsto_hyp_20 hrp artin_galois_eq_lem_4524
  have hM := val_fld_2900 K.S
  have artin_galois_le_lem_3434 := (val_fld_6054 K).1 σ
  have prod_prop_lem := (val_fld_4644 K hK).2 Z z hc hcard
  have hL := val_fld_5506 K hK Z (K.polynomial_rings_eq_lem_4394 σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, h_step_hyp_40958, -, -⟩ := core_arithmetic_eq_lem_19088 (F := A.F) 0 0
  have schemes_curves_mem_lem_272 : 1 ≤ K.k := le_trans (hK.core_arithmetic_le_lem_702 122) hK.nodes.1
  have core_arithmetic_eq_lem_1694 : 2 ≤ K.k := by
    have := hK.core_arithmetic_le_lem_4868 (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have h_le_hyp_14672 : (0 : ℝ) < K.k := by exact_mod_cast schemes_curves_mem_lem_272
  have he1 : 1 ≤ K.coreArithmeticDef_1504 60 := hK.core_arithmetic_le_lem_5704 le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.normDef_24.1.le (hK.convex_measure_le_lem_26 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.core_arithmetic_le_lem_4868 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have matrix_linear_le_lem_2438 : K.S.ConvexMeasureNs1988 Z ((10 : ℕ) * K.π) := prod_prop_lem.1 h_eq_hyp_6500 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have h_lt_hyp_990 : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have h_inj_hyp_286 : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have h_abs_le_hyp_192 : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have h_abs_hyp_56 : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.val_fld_6270) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.val_fld_6270 := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast h_abs_le_hyp_192 v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.val_fld_6270) ≤ Real.exp K.val_fld_6270 * Real.exp (z γ + K.val_fld_6270) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.val_fld_6270) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 val_fld_2332
  choose g hg using fun v => prod_prop_lem.2.1 α γ (N v) coeff_ne_zero_of_val_lem (h_eq_hyp_6500 γ) (h_abs_hyp_56 v)
  obtain ⟨C, h_sum_hyp_26, h_step_hyp_26934⟩ := val_fld_1136 K hK Z (K.polynomial_rings_eq_lem_4394 σ) (K.polynomial_rings_eq_lem_4394 σ) α γ a y N g
    (fun v => coreArithmeticDef_2408 (coreArithmeticDef_478 α γ (N v))) hloc coeff_ne_zero_of_val_lem artin_galois_eq_lem_4524 h_inj_hyp_286 h_abs_le_hyp_192 h_tendsto_hyp_20 hrp artin_galois_le_lem_3434.frame
    fun v => ⟨le_trans (hg v) hπ, artin_galois_le_lem_3434.add α γ (N v) coeff_ne_zero_of_val_lem h_step_hyp_50916⟩
  obtain ⟨G, h_step_hyp_29896, h_step_hyp_44164⟩ := K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem.step C core_arithmetic_eq_lem_1694 h_lt_hyp_990
  rw [h_sum_hyp_26] at h_step_hyp_29896
  have h_le_hyp_2296 : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.card_eq_lem_318.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.core_arithmetic_le_lem_702 45)) hK.card_eq_lem_318.1)
    exact_mod_cast this
  have h_lt_hyp_2054 : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have h_step_hyp_56812 := hM.of_prime h_step_hyp_29896 h_lt_hyp_2054
  have hX :
      2 * (K.k * A.D y + logDef_84 K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have h_eq_hyp_3386 := hK.core_arithmetic_le_lem_4090
    have h1 : K.k * A.D y + logDef_84 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left h_tendsto_hyp_20.2.2 h_le_hyp_14672.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have h_step_hyp_39216 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have h_le_hyp_11598 : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.witt_subspace_le_of_submodule_lem_4 (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.coreArithmeticDef_1400.2.2
      have hη := hK.core_arithmetic_le_lem_1700
      have hμ := hK.core_arithmetic_le_lem_5734
      have h_step_hyp_48476 : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at h_le_hyp_11598
      nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_39216 h_eq_hyp_3386.le]
    rw [div_le_iff₀ h_lt_hyp_2054, mul_div_assoc', le_div_iff₀ (by positivity)]
    have h_le_hyp_3308 : (1 : ℝ) ≤ K.k := by exact_mod_cast schemes_curves_mem_lem_272
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.core_arithmetic_le_lem_5734 h_le_hyp_3308
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono h_step_hyp_56812 hX fun P _ hP m hm h_card_le_hyp_190 => ?_
  have polynomial_rings_eq_lem_774 : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have diff_on_diff_exists_lem_8 : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg polynomial_rings_eq_lem_774.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have h_abs_hyp_68 : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.val_fld_6270) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := prod_prop_lem.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) coeff_ne_zero_of_val_lem (h_eq_hyp_6500 γ) h_abs_hyp_68
  refine ⟨g', hg', ?_⟩
  have hy : K.CoreArithmeticNs3162 Z (K.polynomial_rings_eq_lem_4394 σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.coreArithmeticDef_1504 60) 100 1 :=
    hL.card_eq_lem_318 a y (K.coreArithmeticDef_1504 60) 100 h_tendsto_hyp_20 hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.CoreArithmeticNs16) ≠ (N v : A.CoreArithmeticNs16) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [h_lt_hyp_990 v]
  have h_step_hyp_2940 : logHeightFinrankDef_2 (0 : A.CoreArithmeticNs16) ≤ 3 * K.J := by
    have := h_step_hyp_40958 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.core_arithmetic_le_lem_4924]
  have h0 := h_step_hyp_26934 0 h_step_hyp_2940 (by simpa using hsN 0 le_rfl)
  have h_ne_zero_hyp_1144 :
      coreArithmeticDef_198 (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.CoreArithmeticNs16)) (K.polynomial_rings_eq_lem_4394 σ) = K.polynomial_rings_eq_lem_4394 σ := by
    funext β l
    simp [coreArithmeticDef_198]
  rw [h_ne_zero_hyp_1144] at h0
  have d0 := val_fld_2834 K hK Z _ _ _ _ _ _ _ 100 99 1 2 matrix_linear_le_lem_2438 hy h0 (by norm_num) (by norm_num) hcc
  have PolynomialRingsNs498 : dist y ((K.k : ℝ≥0)⁻¹ • C.convex_measure_eq_lem_120 0) ≤ 4 * K.coreArithmeticDef_1504 60 := by
    refine core_arithmetic_le_lem_3558 schemes_curves_mem_lem_272 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have h_step_hyp_22282 : logHeightFinrankDef_2 (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.CoreArithmeticNs16) ≤ 3 * K.J := by
    have := h_step_hyp_40958 _ _ diff_on_diff_exists_lem_8 hu.le
    linarith [hK.core_arithmetic_le_lem_4924]
  have hU := h_step_hyp_26934 _ h_step_hyp_22282 (hsN _ (by positivity))
  have hgy := hL.carry Z (coreArithmeticDef_2408 (coreArithmeticDef_478 α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (artin_galois_le_lem_3434.add α γ _ coeff_ne_zero_of_val_lem h_step_hyp_50916) hy
  have d1 := val_fld_2834 K hK Z _ _ _ _ _ _ _ 99 99 1 2 matrix_linear_le_lem_2438 hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toConvexMeasureNs210.convex_measure_eq_lem_4068 g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.convex_measure_eq_lem_120 (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.CoreArithmeticNs16)) ≤ 4 * K.coreArithmeticDef_1504 60 := by
    refine core_arithmetic_le_lem_3558 schemes_curves_mem_lem_272 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have h_eq_hyp_2426 : g' • (A.mvpoly_poly_coeff_ne_zero_lem P.1).nu_2 ((m : ℝ≥0) • y) = (A.mvpoly_poly_coeff_ne_zero_lem P.1).nu_2 ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.convex_measure_eq_lem_3856 P.1 g' ((m : ℝ≥0) • y) 0 Chain2.o).1]
    exact congrArg _ (A.toConvexMeasureNs210.convex_measure_eq_lem_4068 g' _ y)
  have core_arithmetic_exists_lem_630 := (h_step_hyp_44164 P.1 m).trans (submodule_le_of_witt_mvpoly_lem hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.CoreArithmeticNs16) = ((P.1 : ℕ) : A.CoreArithmeticNs16) ^ m := by push_cast; rfl
  have e1 := (core_arithmetic_le_of_prime_lem_60 P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have matrix_linear_eq_lem_9940 := (core_arithmetic_le_of_prime_lem_60 P.1 m y _).trans (mul_le_mul_of_nonneg_left PolynomialRingsNs498 (Nat.cast_nonneg m))
  rw [dist_comm] at matrix_linear_eq_lem_9940 core_arithmetic_exists_lem_630
  rw [hcast] at e1
  have h_lt_hyp_1430 := mul_le_mul_of_nonneg_left (hK.core_arithmetic_le_lem_574 (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have h_step_hyp_3144 : 0 ≤ (m : ℝ) * K.coreArithmeticDef_1504 60 := mul_nonneg (Nat.cast_nonneg m) (hK.convex_measure_lt_lem_126 60).le
  rw [h_eq_hyp_2426]
  calc _ ≤ _ := dist_triangle4 _
        ((A.mvpoly_poly_coeff_ne_zero_lem P.1).nu_2 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.convex_measure_eq_lem_120 (((P.1 : ℕ) : A.CoreArithmeticNs16) ^ m)))
        ((A.mvpoly_poly_coeff_ne_zero_lem P.1).nu_2 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.convex_measure_eq_lem_120 0)) _
    _ ≤ m * (4 * K.coreArithmeticDef_1504 60) + m * K.coreArithmeticDef_1504 60 + m * (4 * K.coreArithmeticDef_1504 60) := add_le_add (add_le_add e1 core_arithmetic_exists_lem_630) matrix_linear_eq_lem_9940
    _ ≤ m * K.coreArithmeticDef_1504 59 := by linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
