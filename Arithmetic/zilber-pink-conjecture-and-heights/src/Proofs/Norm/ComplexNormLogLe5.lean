import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Calculus.ComplexDerivNorm8
import Proofs.Integration.IntegralComplexNorm2
import Proofs.Complex.ComplexLogSum
import Proofs.Calculus.ComplexDerivNormEqZero2
import Proofs.Complex.ComplexFinsetSumLe

namespace AuxNs288
namespace AuxNs1312

open Complex

private lemma aux_le_lem_1407 (l A M T : ℝ) (hl : 0 ≤ l) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hT : 10 ≤ T) : 0 ≤ aux_sym_5676 l A M T := by
  unfold aux_sym_5676
  have hL : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_le_four]
  have hq : 0 ≤ Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4 := by
    nlinarith [sq_nonneg (Real.log (2 * T) - 9 / 5)]
  have hr : 0 ≤ 1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2) := by
    have : 0 < 2 * T - 1 / 2 := by linarith
    have : 0 < 2 * T + 1 / 2 := by linarith
    positivity
  have aux_sym_8729 : 0 ≤ l / 2 * Real.log (2 * T) +
      A * (Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4) + 11 / 5 * M := by
    nlinarith [mul_nonneg hl hL, mul_nonneg hA hq]
  have aux_sym_5471 : 0 ≤ l / 2 + 3 / 2 * M + 3 / 2 * A := by linarith
  have aux_sym_5185 : 0 ≤ l / 2 + M * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) +
      A * (Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10) := by
    nlinarith [mul_nonneg hM hr, mul_nonneg hA (by linarith : 0 ≤ Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10)]
  have hp := Real.pi_pos
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) aux_sym_8729) (mul_nonneg (by positivity) aux_sym_5471))
    (mul_nonneg (by positivity) aux_sym_5185)

private lemma complex_norm_mem_lem_3 (aux_sym_1749 : ℕ → ℝ) (μ y h : ℝ) :
    ‖(∑ n ∈ Finset.Iic ⌊y + h⌋₊, ((aux_sym_1749 n : ℝ) : ℂ) * (((y + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Iic ⌊y⌋₊, ((aux_sym_1749 n : ℝ) : ℂ) * ((y : ℂ) - n)) -
      (h : ℂ) * ((μ : ℝ) : ℂ) * ((y + h / 2 - 3 / 2 : ℝ) : ℂ)‖ =
    |(∑ n ∈ Finset.Iic ⌊y + h⌋₊, aux_sym_1749 n * (y + h - n) - ∑ n ∈ Finset.Iic ⌊y⌋₊, aux_sym_1749 n * (y - n)) -
      h * μ * (y + h / 2 - 3 / 2)| := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  push_cast
  ring

theorem complex_log_le_of_norm_lem {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.complexDerivNormDef_18 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.auxDef_214 (fun s => ∏ j ∈ S, F j s)) (w : ι → ℂ) (ω : ℝ)
    (hw : ∀ j ∈ S, ‖w j‖ ≤ ω)
    (hpos : ∀ n : ℕ, 0 ≤ (∑ j ∈ S, w j * c j n).re ∧ (∑ j ∈ S, w j * c j n).im = 0)
    (hM : (∑ j ∈ S, w j * (m j : ℂ)).im = 0) (x : ℝ) (hx : 16 ≤ x) :
    |∑ n ∈ Finset.Iic ⌊x⌋₊, (∑ j ∈ S, w j * c j n).re - (∑ j ∈ S, w j * (m j : ℂ)).re * x| ≤
      ω * logDef_135 (∑ j ∈ S, Real.log (Q j)) (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) (∑ j ∈ S, (m j : ℝ)) x := by
  rcases S.eq_empty_or_nonempty with hS | aux_sym_8036
  · subst hS
    simp [logDef_135, aux_sym_5676]
  obtain ⟨aux_sym_3336, hj0⟩ := aux_sym_8036
  have hω : 0 ≤ ω := le_trans (norm_nonneg _) (hw aux_sym_3336 hj0)
  have hx0 : 0 ≤ x := by linarith
  have h_step_15822 : 4 ≤ √x := by
    rw [show (4 : ℝ) = √16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0
  have hh : 0 < √x := by linarith
  have h_step_5980 : 2 ≤ x - √x := by
    nlinarith [mul_nonneg (sub_nonneg.2 h_step_15822) (by linarith : (0 : ℝ) ≤ √x + 1)]
  have hxh : √x ≤ x := by linarith
  obtain ⟨aux_sym_1749, h_step_27330⟩ : ∃ aux_sym_1749 : ℕ → ℝ, aux_sym_1749 = fun n => (∑ j ∈ S, w j * c j n).re := ⟨_, rfl⟩
  have h_step_51704 : ∀ n, 0 ≤ aux_sym_1749 n := fun n => by rw [h_step_27330]; exact (hpos n).1
  have hc : ∀ n, ∑ j ∈ S, w j * c j n = ((aux_sym_1749 n : ℝ) : ℂ) := fun n => by
    apply Complex.ext
    · rw [Complex.ofReal_re, h_step_27330]
    · rw [Complex.ofReal_im]; exact (hpos n).2
  obtain ⟨μ, h_step_44800⟩ : ∃ μ : ℝ, μ = (∑ j ∈ S, w j * (m j : ℂ)).re := ⟨_, rfl⟩
  have h_step_5761 : ∑ j ∈ S, w j * (m j : ℂ) = ((μ : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, h_step_44800]
    · rw [Complex.ofReal_im]; exact hM
  have h_step_793 : |μ| ≤ ω * ∑ j ∈ S, (m j : ℝ) := by
    rw [h_step_44800]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul]
    have : ‖((m j : ℕ) : ℂ)‖ = (m j : ℝ) := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (hw j hj) (Nat.cast_nonneg _)
  have hl : 0 ≤ ∑ j ∈ S, Real.log (Q j) := Finset.sum_nonneg fun j hj => by
    have := hF j hj
    unfold Core.complexDerivNormDef_18 at this
    exact Real.log_nonneg this.2.2.2.1
  have hA : 0 ≤ ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have h_step_28705 : 0 ≤ ∑ j ∈ S, (m j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have aux_sym_9572 : (1 : ℝ) ≤ 2 * (√x + 1) := by linarith
  have h_step_73 : 2 * (x + √x) / √x ≤ 2 * (√x + 1) := by
    rw [div_le_iff₀ hh]; linarith
  have h_step_16490 : 2 * (x - √x + √x) / √x ≤ 2 * (√x + 1) := by
    rw [div_le_iff₀ hh]; linarith
  have key := complex_norm_le_of_prod_lem S F c m a b Q hF hsym w ω hw x (√x) (2 * (√x + 1))
    (by linarith) hh aux_sym_9572 h_step_73
  simp only [hc, h_step_5761] at key
  rw [complex_norm_mem_lem_3] at key
  have aux_sym_4295 := complex_norm_le_of_prod_lem S F c m a b Q hF hsym w ω hw (x - √x) (√x) (2 * (√x + 1))
    h_step_5980 hh aux_sym_9572 h_step_16490
  simp only [hc, h_step_5761] at aux_sym_4295
  rw [complex_norm_mem_lem_3] at aux_sym_4295
  have hxx : x - √x + √x = x := by ring
  rw [hxx] at aux_sym_4295
  have aux_sym_10764 := finset_sum_le_lem_137 aux_sym_1749 h_step_51704 x (√x) hx0 hh
  have hlo := finset_sum_le_lem_92 aux_sym_1749 h_step_51704 x (√x) hh hxh
  have hg : ∀ n, (∑ j ∈ S, w j * c j n).re = aux_sym_1749 n := fun n => by rw [h_step_27330]
  simp only [hg, ← h_step_44800]
  set l := ∑ j ∈ S, Real.log (Q j) with h_step_249
  set A := ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) with h_step_53407
  set M := ∑ j ∈ S, (m j : ℝ) with h_step_20107
  set Z := aux_sym_5676 l A M (2 * (√x + 1)) with h_step_28647
  set ψ := ∑ n ∈ Finset.Iic ⌊x⌋₊, aux_sym_1749 n with h_step_40154
  have aux_sym_5944 : 0 ≤ Z := aux_le_lem_1407 l A M _ hl hA h_step_28705 (by linarith)
  have aux_sym_4074 : √x ≤ √(x + √x) := Real.sqrt_le_sqrt (by linarith)
  have aux_sym_5417 : Real.log x ≤ Real.log (x + √x) := Real.log_le_log (by linarith) (by linarith)
  set aux_sym_10112 := √(x + √x) * Z + 4 * (l + 3 * A + 3 * M) + M * (Real.log (x + √x) + 1) +
    A * (Real.log (x + √x) + 3 / 2) with h_step_44554
  have aux_sym_6184 : √x * Z + 4 * (l + 3 * A + 3 * M) + M * (Real.log x + 1) +
      A * (Real.log x + 3 / 2) ≤ aux_sym_10112 := by
    nlinarith [mul_le_mul_of_nonneg_right aux_sym_4074 aux_sym_5944, mul_le_mul_of_nonneg_left aux_sym_5417 h_step_28705,
      mul_le_mul_of_nonneg_left aux_sym_5417 hA]
  have h_step_7393 := mul_le_mul_of_nonneg_left aux_sym_6184 hω
  have aux_sym_5336 := abs_le.mp key
  have aux_sym_5555 := abs_le.mp aux_sym_4295
  have hU : ψ ≤ μ * (x + √x / 2 - 3 / 2) + ω * aux_sym_10112 := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [aux_sym_5336.2, aux_sym_10764]
  have hL : μ * (x - √x + √x / 2 - 3 / 2) - ω * (√x * Z + 4 * (l + 3 * A + 3 * M) +
      M * (Real.log x + 1) + A * (Real.log x + 3 / 2)) ≤ ψ := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [aux_sym_5555.1, hlo]
  have h_step_40861 : μ ≤ ω * M := (le_abs_self μ).trans h_step_793
  have hm1 := mul_le_mul_of_nonneg_right h_step_40861 (by linarith : (0 : ℝ) ≤ √x / 2 + 3 / 2)
  have aux_sym_3668 := mul_le_mul_of_nonneg_right h_step_40861 (by linarith : (0 : ℝ) ≤ √x / 2 - 3 / 2)
  have h_step_12372 : 0 ≤ ω * M := mul_nonneg hω h_step_28705
  have hP : aux_sym_10112 + M * (√x / 2 + 3 / 2) ≤ logDef_135 l A M x := by
    unfold logDef_135
    rw [← h_step_28647]
    linarith
  have hP' := mul_le_mul_of_nonneg_left hP hω
  rw [abs_le]
  constructor
  · linarith [hL, hm1, h_step_7393, hP']
  · linarith [hU, aux_sym_3668, h_step_12372, hP']

end AuxNs1312
end AuxNs288
