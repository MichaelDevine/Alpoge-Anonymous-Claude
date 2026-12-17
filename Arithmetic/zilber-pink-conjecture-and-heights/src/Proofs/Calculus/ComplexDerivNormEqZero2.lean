import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Calculus.ComplexDerivNorm8
import Proofs.Integration.IntegralComplexNorm2
import Proofs.Measure.MeasureIntegrableIntegralMem11
import Proofs.Norm.ComplexNormLogLe3
import Proofs.Calculus.ComplexDerivNormNeZero3
import Proofs.Complex.ComplexLogSum
import Proofs.Norm.ComplexNormLogEq2
import Proofs.Norm.ComplexNormLog2
import Proofs.Integration.IntegralComplexNormLe
import Proofs.Integration.IntegralComplexDerivLe3
import Proofs.Measure.MeasurableMeasureIntegralEqZero8
import Proofs.Norm.ComplexNormLogLe4
import Proofs.Norm.ComplexNorm3
import Proofs.Calculus.ComplexDerivNormLe5

namespace AuxNs288
namespace AuxNs1312

open Complex

private theorem complex_eq_zero_of_deriv_lem_2 (F : ℂ → ℂ) (hd : Differentiable ℂ F) (hG : Core.complexNormExpDef_14 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (g : ℂ → ℝ) (C : ℝ)
    (hg0 : ∀ ρ : ℂ, F ρ = 0 → 0 ≤ g ρ) (hg : ∀ ρ : ℂ, F ρ = 0 → g ρ ≤ C * (1 / (1 + ρ.im ^ 2))) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g ρ) := by
  refine Summable.of_nonneg_of_le (fun ρ => mul_nonneg (by positivity) (hg0 ρ ρ.2)) (fun ρ => ?_)
    ((complex_eq_zero_of_deriv_lem_5 F hd hG hz).mul_left C)
  have h1 := mul_le_mul_of_nonneg_left (hg ρ ρ.2)
    (by positivity : (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ))
  calc _ ≤ _ := h1
    _ = C * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + (ρ : ℂ).im ^ 2))) := by ring

private theorem le_of_complex_lem_109 (F : ℂ → ℂ) (g g' : ℂ → ℝ) (hg0 : ∀ ρ : ℂ, F ρ = 0 → 0 ≤ g ρ)
    (hgg : ∀ ρ : ℂ, F ρ = 0 → g ρ ≤ g' ρ)
    (hs : Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g' ρ)) :
    Core.complexSumDef_42 F g ≤ Core.complexSumDef_42 F g' := by
  have hle : ∀ ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g ρ ≤
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g' ρ :=
    fun ρ => mul_le_mul_of_nonneg_left (hgg ρ ρ.2) (by positivity)
  exact Summable.tsum_le_tsum hle
    (Summable.of_nonneg_of_le (fun ρ => mul_nonneg (by positivity) (hg0 ρ ρ.2)) hle hs) hs

private theorem norm_le_of_complex_lem_137 (ρ : ℂ) (hρ : ρ.re = 1 / 2) : (1 + ρ.im ^ 2) / 4 ≤ ‖ρ‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, hρ]
  nlinarith [sq_nonneg ρ.im]

private theorem aux_le_lem_6671 (ρ : ℂ) : 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2) ≤ 3 / 2 * (1 / (1 + ρ.im ^ 2)) := by
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg ρ.im])

private theorem finset_sum_mem_of_complex_lem_9 {ι : Type*} (S : Finset ι) (w : ι → ℂ) (c : ι → ℕ → ℂ) (N : ℕ) (z : ℂ) :
    ∑ n ∈ Finset.Iic N, (∑ j ∈ S, w j * c j n) * (z - n) =
      ∑ j ∈ S, w j * ∑ n ∈ Finset.Iic N, c j n * (z - n) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun n _ => by ring))

private theorem sum_lem_226 {ι : Type*} (S : Finset ι) (w R R' μ : ι → ℂ) (h t : ℂ) :
    (∑ j ∈ S, w j * R' j - ∑ j ∈ S, w j * R j) - h * (∑ j ∈ S, w j * μ j) * t =
      ∑ j ∈ S, w j * ((R' j - R j) - h * μ j * t) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem norm_log_le_of_complex_lem_17 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.complexDerivNormDef_18 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.auxDef_214 (fun s => ∏ j ∈ S, F j s)) :
    ∑ j ∈ S, Core.complexSumDef_42 (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖) ≤
      (∑ j ∈ S, Real.log (Q j)) + 3 * (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) +
        3 * (∑ j ∈ S, (m j : ℝ)) := by
  have hP := log_sum_le_of_complex_lem S F c m a b Q hF hsym (3 / 2) (by norm_num)
  have hj : ∀ j ∈ S, Core.complexSumDef_42 (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖) ≤
      2 * Core.complexSumDef_42 (F j) (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
    intro j h_step_47315
    obtain ⟨hd, hG, hz, -⟩ := hF j h_step_47315
    have hs := complex_eq_zero_of_deriv_lem_2 (F j) hd hG hz (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) (3 / 2)
      (fun ρ _ => by positivity) (fun ρ _ => aux_le_lem_6671 ρ)
    calc Core.complexSumDef_42 (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖)
        ≤ Core.complexSumDef_42 (F j) (fun ρ => 2 * (3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2))) :=
          le_of_complex_lem_109 _ _ _ (fun ρ _ => by positivity) (fun ρ hρ => Core.norm_le_of_complex_lem_15 ρ (hz ρ hρ))
            ((hs.mul_left 2).congr (fun ρ => by ring))
      _ = 2 * Core.complexSumDef_42 (F j) (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
          unfold Core.complexSumDef_42
          rw [← tsum_mul_left]
          congr 1
          funext ρ
          ring
  have hA : 0 ≤ ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) := Finset.sum_nonneg (fun j _ => by positivity)
  have hM : 0 ≤ ∑ j ∈ S, (m j : ℝ) := Finset.sum_nonneg (fun j _ => by positivity)
  have aux_sym_5417 : Real.log ((3 / 2 + 3 / 2) / (2 * Real.pi)) < 0 :=
    Real.log_neg (by positivity) (by rw [div_lt_one (by positivity)]; linarith [Real.pi_gt_three])
  have aux_sym_6589 : sumDef_158 (1 / 2 + 3 / 2) ≤ 11 / 10 := aux_le_lem_2630 _ (by norm_num)
  have hX := mul_le_mul_of_nonneg_left
    (by linarith : Real.log ((3 / 2 + 3 / 2) / (2 * Real.pi)) / 2 + sumDef_158 (1 / 2 + 3 / 2) ≤ 11 / 10) hA
  have hnum : (1 : ℝ) / (3 / 2 + 1 / 2) + 1 / (3 / 2 - 1 / 2) = 3 / 2 := by norm_num
  rw [hnum] at hP
  calc ∑ j ∈ S, Core.complexSumDef_42 (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖)
      ≤ ∑ j ∈ S, 2 * Core.complexSumDef_42 (F j) (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) :=
        Finset.sum_le_sum hj
    _ = 2 * ∑ j ∈ S, Core.complexSumDef_42 (F j) (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
        rw [Finset.mul_sum]
    _ ≤ _ := by nlinarith [hP, hX]

private theorem complex_norm_le_lem_48 (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ)
    (hF : Core.complexDerivNormDef_18 F c m a b Q) (x h T : ℝ) (hx : 2 ≤ x) (hh : 0 < h) (aux_sym_9572 : 1 ≤ T)
    (hT : 2 * (x + h) / h ≤ T) :
    ‖(∑ n ∈ Finset.Iic ⌊x + h⌋₊, c n * (((x + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Iic ⌊x⌋₊, c n * ((x : ℂ) - n)) -
      (h : ℂ) * (m : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ)‖ ≤
      h * ((m : ℝ) * (Real.log (x + h) + 1) + ((a + b : ℕ) : ℝ) * (Real.log (x + h) + 3 / 2) +
        √(x + h) * Core.complexSumDef_42 F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
        4 * Core.complexSumDef_42 F (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
  obtain ⟨hd, hG, hz, -⟩ := id hF
  have hG' : Core.complexNormExpDef_14 F := hG
  have h2 : F 2 ≠ 0 := fun h0 => by
    have := hz 2 h0
    norm_num at this
  have hxh : 2 ≤ x + h := by linarith
  have hxy : x ≤ x + h := by linarith
  have aux_sym_4786 : 0 ≤ T := by linarith
  rw [Core.complex_finset_mem_lem_7 F c m a b Q hF (x + h) hxh, Core.complex_finset_mem_lem_7 F c m a b Q hF x hx]
  have hS : ∀ z : ℝ, 2 ≤ z → Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℂ) * Core.integralComplexDef_3 z ρ) := fun z hz2 =>
    Core.complex_eq_zero_of_deriv_norm_lem F hd hG' 2 h2 (Core.integralComplexDef_3 z) _
      (fun ρ hρ => Core.ComplexDerivNs2.norm_le_of_complex_lem_91 z hz2 ρ (hz ρ hρ))
  have aux_sym_5944 : Core.complex_sum_aux F (Core.integralComplexDef_3 (x + h)) - Core.complex_sum_aux F (Core.integralComplexDef_3 x) =
      Core.complex_sum_aux F (fun ρ => Core.integralComplexDef_3 (x + h) ρ - Core.integralComplexDef_3 x ρ) := by
    unfold Core.complex_sum_aux
    rw [← (hS _ hxh).tsum_sub (hS _ hx)]
    congr 1
    funext ρ
    ring
  have h1 : Core.integralComplexDef_3 (x + h) 1 - Core.integralComplexDef_3 x 1 = (h : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ) := by
    rw [complex_eq_lem_711 x (x + h) hx hxy]
    push_cast
    ring
  have key : ∀ aux_sym_918 P1' P0 h_step_55758 E E' O O' Z Z' : ℂ, P1' - aux_sym_918 = (h : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ) →
      ((m : ℂ) * (P1' + h_step_55758) - (a : ℂ) * E' - (b : ℂ) * O' - Z') -
        ((m : ℂ) * (aux_sym_918 + P0) - (a : ℂ) * E - (b : ℂ) * O - Z) -
        (h : ℂ) * (m : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ) =
      (m : ℂ) * (h_step_55758 - P0) - (a : ℂ) * (E' - E) - (b : ℂ) * (O' - O) - (Z' - Z) := by
    intro aux_sym_918 P1' P0 h_step_55758 E E' O O' Z Z' H
    linear_combination (m : ℂ) * H
  rw [key _ _ _ _ _ _ _ _ _ _ h1, aux_sym_5944]
  have aux_sym_7333 : ‖Core.integralComplexDef_3 (x + h) 0 - Core.integralComplexDef_3 x 0‖ ≤ h * (Real.log (x + h) + 1) := by
    have := norm_log_le_lem x (x + h) hx hxy
    rwa [add_sub_cancel_left] at this
  have hE : ‖∑' k : ℕ, Core.integralComplexDef_3 (x + h) (-(2 * (k : ℂ))) - ∑' k : ℕ, Core.integralComplexDef_3 x (-(2 * (k : ℂ)))‖ ≤
      h * (Real.log (x + h) + 1) := by
    have := complex_norm_le_lem_8 x (x + h) hx hxy
    rwa [add_sub_cancel_left] at this
  have hO : ‖∑' k : ℕ, Core.integralComplexDef_3 (x + h) (-(2 * (k : ℂ) + 1)) -
      ∑' k : ℕ, Core.integralComplexDef_3 x (-(2 * (k : ℂ) + 1))‖ ≤ 3 / 2 * h := by
    have := complex_norm_le_lem_136 x (x + h) hx hxy
    rwa [add_sub_cancel_left] at this

  have hmn0 : ∀ ρ : ℂ, F ρ = 0 → 0 ≤ min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) :=
    fun ρ _ => le_min (by positivity) (div_nonneg aux_sym_4786 (sq_nonneg _))
  have h_step_17322 : ∀ ρ : ℂ, F ρ = 0 → min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) ≤ 4 * T * (1 / (1 + ρ.im ^ 2)) := by
    intro ρ hρ
    have hq := norm_le_of_complex_lem_137 ρ (hz ρ hρ)
    calc min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) ≤ T / ‖ρ‖ ^ 2 := min_le_right _ _
      _ ≤ T / ((1 + ρ.im ^ 2) / 4) := div_le_div_of_nonneg_left aux_sym_4786 (by positivity) hq
      _ = 4 * T * (1 / (1 + ρ.im ^ 2)) := by field_simp
  have h_step_22404 : ∀ ρ : ℂ, F ρ = 0 → 0 ≤ 1 / ‖ρ * (ρ + 1)‖ := fun ρ _ => by positivity
  have h_step_15242 : ∀ ρ : ℂ, F ρ = 0 → 1 / ‖ρ * (ρ + 1)‖ ≤ 3 * (1 / (1 + ρ.im ^ 2)) := by
    intro ρ hρ
    calc 1 / ‖ρ * (ρ + 1)‖ ≤ 2 * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) := Core.norm_le_of_complex_lem_15 ρ (hz ρ hρ)
      _ ≤ 2 * (3 / 2 * (1 / (1 + ρ.im ^ 2))) := by gcongr; exact aux_le_lem_6671 ρ
      _ = 3 * (1 / (1 + ρ.im ^ 2)) := by ring
  have aux_sym_4595 := complex_eq_zero_of_deriv_lem_2 F hd hG' hz _ _ hmn0 h_step_17322
  have hsi := complex_eq_zero_of_deriv_lem_2 F hd hG' hz _ _ h_step_22404 h_step_15242
  have hΔ : ∀ ρ : ℂ, F ρ = 0 → ‖Core.integralComplexDef_3 (x + h) ρ - Core.integralComplexDef_3 x ρ‖ ≤
      h * (√(x + h) * min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) + 4 / ‖ρ * (ρ + 1)‖) := by
    intro ρ hρ
    refine (norm_le_of_complex_lem_142 x h hx hh ρ (hz ρ hρ)).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
      (min_le_min_left _ (div_le_div_of_nonneg_right hT (sq_nonneg _))) (Real.sqrt_nonneg _)) _) hh.le
  have aux_sym_8385 : Core.complexSumDef_42 F (fun ρ => h * (√(x + h) * min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) + 4 / ‖ρ * (ρ + 1)‖)) =
      h * (√(x + h) * Core.complexSumDef_42 F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
        4 * Core.complexSumDef_42 F (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
    unfold Core.complexSumDef_42
    calc _ = ∑' ρ : {ρ : ℂ // F ρ = 0}, ((h * √(x + h)) * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
          min (1 / ‖(ρ : ℂ)‖) (T / ‖(ρ : ℂ)‖ ^ 2)) + (4 * h) * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
          (1 / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖))) := tsum_congr (fun ρ => by ring)
      _ = _ := by
          rw [(aux_sym_4595.mul_left _).tsum_add (hsi.mul_left _), tsum_mul_left, tsum_mul_left]
          ring
  have aux_sym_8090 : Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
      (h * (√(x + h) * min (1 / ‖(ρ : ℂ)‖) (T / ‖(ρ : ℂ)‖ ^ 2) + 4 / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖))) :=
    ((aux_sym_4595.mul_left (h * √(x + h))).add (hsi.mul_left (4 * h))).congr (fun ρ => by ring)
  have hzb : ‖Core.complex_sum_aux F (fun ρ => Core.integralComplexDef_3 (x + h) ρ - Core.integralComplexDef_3 x ρ)‖ ≤
      h * (√(x + h) * Core.complexSumDef_42 F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
        4 * Core.complexSumDef_42 F (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
    rw [← aux_sym_8385]
    exact (Core.norm_le_of_complex_lem_67 F _).trans (le_of_complex_lem_109 F _ _ (fun ρ _ => norm_nonneg _) hΔ aux_sym_8090)
  have hL : 0 ≤ Real.log (x + h) := Real.log_nonneg (by linarith)
  calc _ ≤ ‖(m : ℂ) * (Core.integralComplexDef_3 (x + h) 0 - Core.integralComplexDef_3 x 0)‖ +
        ‖(a : ℂ) * (∑' k : ℕ, Core.integralComplexDef_3 (x + h) (-(2 * (k : ℂ))) - ∑' k : ℕ, Core.integralComplexDef_3 x (-(2 * (k : ℂ))))‖ +
        ‖(b : ℂ) * (∑' k : ℕ, Core.integralComplexDef_3 (x + h) (-(2 * (k : ℂ) + 1)) -
          ∑' k : ℕ, Core.integralComplexDef_3 x (-(2 * (k : ℂ) + 1)))‖ +
        ‖Core.complex_sum_aux F (fun ρ => Core.integralComplexDef_3 (x + h) ρ - Core.integralComplexDef_3 x ρ)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
          (add_le_add_left (norm_sub_le _ _) _)) _)
    _ ≤ (m : ℝ) * (h * (Real.log (x + h) + 1)) + (a : ℝ) * (h * (Real.log (x + h) + 1)) +
        (b : ℝ) * (3 / 2 * h) + h * (√(x + h) * Core.complexSumDef_42 F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
        4 * Core.complexSumDef_42 F (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
        gcongr
    _ ≤ _ := by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) hh.le,
          mul_nonneg (mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hh.le) hL]

theorem complex_norm_le_of_prod_lem {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.complexDerivNormDef_18 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.auxDef_214 (fun s => ∏ j ∈ S, F j s)) (w : ι → ℂ) (ω : ℝ)
    (hw : ∀ j ∈ S, ‖w j‖ ≤ ω) (x h T : ℝ) (hx : 2 ≤ x) (hh : 0 < h) (aux_sym_9572 : 1 ≤ T)
    (hT : 2 * (x + h) / h ≤ T) :
    ‖(∑ n ∈ Finset.Iic ⌊x + h⌋₊, (∑ j ∈ S, w j * c j n) * (((x + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Iic ⌊x⌋₊, (∑ j ∈ S, w j * c j n) * ((x : ℂ) - n)) -
      (h : ℂ) * (∑ j ∈ S, w j * (m j : ℂ)) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ)‖ ≤
      h * ω * (√(x + h) * aux_sym_5676 (∑ j ∈ S, Real.log (Q j)) (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) (∑ j ∈ S, (m j : ℝ)) T +
        4 * ((∑ j ∈ S, Real.log (Q j)) + 3 * (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) +
          3 * (∑ j ∈ S, (m j : ℝ))) +
        (∑ j ∈ S, (m j : ℝ)) * (Real.log (x + h) + 1) +
        (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) * (Real.log (x + h) + 3 / 2)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨aux_sym_3336, hj0⟩
  · simp [aux_sym_5676]
  have hω : 0 ≤ ω := (norm_nonneg _).trans (hw aux_sym_3336 hj0)
  rw [finset_sum_mem_of_complex_lem_9 S w c _ _, finset_sum_mem_of_complex_lem_9 S w c _ _]
  have e := sum_lem_226 S w (fun j => ∑ n ∈ Finset.Iic ⌊x⌋₊, c j n * ((x : ℂ) - n))
    (fun j => ∑ n ∈ Finset.Iic ⌊x + h⌋₊, c j n * (((x + h : ℝ) : ℂ) - n)) (fun j => (m j : ℂ)) (h : ℂ)
    ((x + h / 2 - 3 / 2 : ℝ) : ℂ)
  beta_reduce at e
  rw [e]
  have hB := fun j (hj : j ∈ S) => complex_norm_le_lem_48 (F j) (c j) (m j) (a j) (b j) (Q j) (hF j hj) x h T hx hh aux_sym_9572 hT
  have aux_sym_1266 := norm_log_le_of_complex_lem_2 S F c m a b Q hF hsym T aux_sym_9572
  have hZ2 := norm_log_le_of_complex_lem_17 S F c m a b Q hF hsym
  calc _ ≤ ∑ j ∈ S, ‖w j * ((∑ n ∈ Finset.Iic ⌊x + h⌋₊, c j n * (((x + h : ℝ) : ℂ) - n) -
          ∑ n ∈ Finset.Iic ⌊x⌋₊, c j n * ((x : ℂ) - n)) - (h : ℂ) * (m j : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ S, ω * (h * ((m j : ℝ) * (Real.log (x + h) + 1) +
          ((a j + b j : ℕ) : ℝ) * (Real.log (x + h) + 3 / 2) +
          √(x + h) * Core.complexSumDef_42 (F j) (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
          4 * Core.complexSumDef_42 (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖))) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [norm_mul]
        exact mul_le_mul (hw j hj) (hB j hj) (norm_nonneg _) hω
    _ = h * ω * ((∑ j ∈ S, (m j : ℝ)) * (Real.log (x + h) + 1) +
          (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) * (Real.log (x + h) + 3 / 2) +
          √(x + h) * ∑ j ∈ S, Core.complexSumDef_42 (F j) (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
          4 * ∑ j ∈ S, Core.complexSumDef_42 (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hh.le hω)
        nlinarith [mul_le_mul_of_nonneg_left aux_sym_1266 (Real.sqrt_nonneg (x + h))]

end AuxNs1312
end AuxNs288
