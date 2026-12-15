import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs3186NormEq232
import Proofs.CoreArithmetic.CoreArithmeticNs1598PolynomialRingsLe

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic2.Hyperbolic

open CoreArithmeticNs1598

variable {N : ℕ}

private def convexMeasureDef_250 (x v p q : Space2 N) (γ : ℂ) : ℂ :=
  2 * (star p ⬝ᵥ (q - γ • x)) / (matrixNormSumDef x : ℂ) - 2 * (matrixNormSumDef p : ℂ) * (star x ⬝ᵥ v) / (matrixNormSumDef x : ℂ) ^ 2

private def convexMeasureDef_98 (x v w p q u : Space2 N) (γ : ℂ) : ℂ :=
  2 * (star p ⬝ᵥ (u - γ • v)) / (matrixNormSumDef x : ℂ) - 2 * (star p ⬝ᵥ (q - γ • x)) * (star x ⬝ᵥ v) / (matrixNormSumDef x : ℂ) ^ 2 +
    2 * (matrixNormSumDef p : ℂ) * (star x ⬝ᵥ v) ^ 2 / (matrixNormSumDef x : ℂ) ^ 3 - 2 * (matrixNormSumDef p : ℂ) * (star x ⬝ᵥ w) / (matrixNormSumDef x : ℂ) ^ 2

private def IsNormLtPred (x v p q : Space2 N) (γ : ℂ) : ℝ :=
  (matrixNormSumDef (q - γ • x - (star x ⬝ᵥ v / (matrixNormSumDef x : ℂ)) • p) - matrixNormDef x v * matrixNormSumDef p) / matrixNormSumDef x

private lemma norm_eq_lem_446 (t α β μ ν : ℂ) (P Q V D : ℝ) (hD : 0 < D) :
    P / D + (2 * (t * α).re / D - P * (2 * (t * β).re) / D ^ 2) +
      ((‖t‖ ^ 2 * Q + 2 * (t ^ 2 * μ).re) / D - 2 * (t * α).re * (2 * (t * β).re) / D ^ 2 +
        P * ((2 * (t * β).re) ^ 2 / D ^ 3 - (‖t‖ ^ 2 * V + 2 * (t ^ 2 * ν).re) / D ^ 2)) =
    P / D + (t * (2 * α / (D : ℂ) - 2 * (P : ℂ) * β / (D : ℂ) ^ 2)).re +
      (t ^ 2 * (2 * μ / (D : ℂ) - 2 * α * β / (D : ℂ) ^ 2 + 2 * (P : ℂ) * β ^ 2 / (D : ℂ) ^ 3 -
        2 * (P : ℂ) * ν / (D : ℂ) ^ 2)).re +
      ‖t‖ ^ 2 * ((Q + ‖β / (D : ℂ)‖ ^ 2 * P - 2 * (β / (D : ℂ) * star α).re - (D * V - ‖β‖ ^ 2) / D ^ 2 * P) / D) := by
  have hD' : D ≠ 0 := hD.ne'
  have polynomial_rings_eq_lem_2624 : ‖t‖ ^ 2 = t.re * t.re + t.im * t.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have h_le_hyp_1730 : ‖β‖ ^ 2 = β.re * β.re + β.im * β.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have h_norm_hyp_2 : ‖β / (D : ℂ)‖ ^ 2 = (β.re * β.re + β.im * β.im) / D ^ 2 := by
    rw [norm_div, div_pow, h_le_hyp_1730, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [polynomial_rings_eq_lem_2624, h_le_hyp_1730, h_norm_hyp_2, show t ^ 2 = t * t by ring, show β ^ 2 = β * β by ring, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
    Complex.im_ofNat]
  field_simp
  ring

private lemma exp_norm_le_lem_48 (N : ℕ) (M m : ℝ) (hm : 0 < m) : ∃ K s₀ : ℝ, 0 ≤ K ∧ 0 < s₀ ∧
    ∀ (x v w r p q u k : Space2 N) (γ t : ℂ), ‖x‖ ≤ M → ‖v‖ ≤ M → ‖w‖ ≤ M → ‖r‖ ≤ M → m ≤ matrixNormSumDef x → ‖t‖ ≤ s₀ →
      matrixNormSumDef (p + t • q + t ^ 2 • u + t ^ 3 • k - (t * γ) • (x + t • v + t ^ 2 • w + t ^ 3 • r)) /
              matrixNormSumDef (x + t • v + t ^ 2 • w + t ^ 3 • r) ≤
        matrixNormSumDef p / matrixNormSumDef x + (t * convexMeasureDef_250 x v p q γ).re + (t ^ 2 * convexMeasureDef_98 x v w p q u γ).re +
          ‖t‖ ^ 2 * IsNormLtPred x v p q γ + K * ‖t‖ ^ 3 * (matrixNormSumDef p + matrixNormSumDef q + matrixNormSumDef u + matrixNormSumDef k + ‖γ‖ ^ 2) := by
  obtain ⟨A, h_step_hyp_60346⟩ : ∃ A : ℝ, A = N * M ^ 2 := ⟨_, rfl⟩
  have h_ne_zero_hyp_1368 : 0 ≤ A := by rw [h_step_hyp_60346]; positivity
  obtain ⟨K', τ₀, hK', h_step_hyp_15398, h_eq_hyp_1326⟩ :=
    CoreArithmeticNs3186.abs_le_lem_296 (K := 8 * (4 + 10 * A) + 32 * A + 1) hm (by positivity)
  refine ⟨K', min τ₀ 1, hK', lt_min h_step_hyp_15398 one_pos, ?_⟩
  intro x v w r p q u k γ t hx core_arithmetic_eq_lem_15176 hw hr h_step_hyp_62116 ht
  have core_arithmetic_eq_lem_1284 : ‖t‖ ≤ 1 := ht.trans (min_le_right _ _)
  have h_step_hyp_47372 : ‖t‖ ≤ τ₀ := ht.trans (min_le_left _ _)
  have matrix_linear_exists_lem_1318 : 0 ≤ ‖t‖ := norm_nonneg t
  have hnx : matrixNormSumDef x ≤ A := h_step_hyp_60346 ▸ norm_sum_le_lem_44 hx
  have h_eq_hyp_8556 : matrixNormSumDef v ≤ A := h_step_hyp_60346 ▸ norm_sum_le_lem_44 core_arithmetic_eq_lem_15176
  have h_step_hyp_41738 : matrixNormSumDef w ≤ A := h_step_hyp_60346 ▸ norm_sum_le_lem_44 hw
  have hnr : matrixNormSumDef r ≤ A := h_step_hyp_60346 ▸ norm_sum_le_lem_44 hr
  have hnum : p + t • q + t ^ 2 • u + t ^ 3 • k - (t * γ) • (x + t • v + t ^ 2 • w + t ^ 3 • r) =
      p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r) := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hnum]
  set G := ‖γ‖ ^ 2 with hG
  set S := matrixNormSumDef p + matrixNormSumDef q + matrixNormSumDef u + matrixNormSumDef k + G with hS
  have h_ne_zero_hyp_1506 : 0 ≤ G := sq_nonneg _
  have hp0 := polynomial_rings_le_lem_1180 p
  have polynomial_rings_eq_lem_1442 := polynomial_rings_le_lem_1180 q
  have hu0 := polynomial_rings_le_lem_1180 u
  have core_arithmetic_exists_lem_758 := polynomial_rings_le_lem_1180 k
  have hS0 : 0 ≤ S := by positivity
  have h_mem_hyp_440 : G * A ≤ A * S := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_1368
  have hγx : matrixNormSumDef (γ • x) ≤ G * A := by rw [norm_le_lem_182]; exact mul_le_mul_of_nonneg_left hnx h_ne_zero_hyp_1506
  have h_eq_hyp_6162 : matrixNormSumDef (γ • v) ≤ G * A := by rw [norm_le_lem_182]; exact mul_le_mul_of_nonneg_left h_eq_hyp_8556 h_ne_zero_hyp_1506
  have h_log_le_hyp_1084 : matrixNormSumDef (γ • w) ≤ G * A := by rw [norm_le_lem_182]; exact mul_le_mul_of_nonneg_left h_step_hyp_41738 h_ne_zero_hyp_1506
  have h_step_hyp_15602 : matrixNormSumDef ((t * γ) • r) ≤ G * A := by
    rw [norm_le_lem_182, norm_mul, mul_pow]
    have : ‖t‖ ^ 2 ≤ 1 := by nlinarith
    calc ‖t‖ ^ 2 * G * matrixNormSumDef r ≤ 1 * G * A :=
          mul_le_mul (mul_le_mul_of_nonneg_right this h_ne_zero_hyp_1506) hnr (polynomial_rings_le_lem_1180 r) (by positivity)
      _ = G * A := by ring
  have h1 : matrixNormSumDef (q - γ • x) ≤ 2 * matrixNormSumDef q + 2 * (G * A) := by linarith [core_arithmetic_le_lem_1090 q (γ • x)]
  have h2 : matrixNormSumDef (u - γ • v) ≤ 2 * matrixNormSumDef u + 2 * (G * A) := by linarith [core_arithmetic_le_lem_1090 u (γ • v)]
  have h3 : matrixNormSumDef (k - γ • w - (t * γ) • r) ≤ 4 * matrixNormSumDef k + 6 * (G * A) := by
    linarith [core_arithmetic_le_lem_1090 (k - γ • w) ((t * γ) • r), core_arithmetic_le_lem_1090 k (γ • w)]
  have h_step_hyp_146 : 0 ≤ A * S := mul_nonneg h_ne_zero_hyp_1368 hS0
  have h_step_hyp_16456 : matrixNormSumDef p + matrixNormSumDef (q - γ • x) + matrixNormSumDef (u - γ • v) + matrixNormSumDef (k - γ • w - (t * γ) • r) ≤ (4 + 10 * A) * S := by
    have e : (4 + 10 * A) * S = 4 * S + 10 * (A * S) := by ring
    rw [e]; linarith
  have h_step_hyp_56508 : matrixNormSumDef p + matrixNormSumDef (q - γ • x) ≤ (4 + 10 * A) * S := by
    linarith [polynomial_rings_le_lem_1180 (u - γ • v), polynomial_rings_le_lem_1180 (k - γ • w - (t * γ) • r)]
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 8 * (4 + 10 * A) + 32 * A + 1 := ⟨_, rfl⟩
  rw [← hK₀] at h_eq_hyp_1326
  have hCS : 0 ≤ (4 + 10 * A) * S := by positivity
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℝ, N₃ = matrixNormSumDef (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) -
      (matrixNormSumDef p + 2 * (t * (star p ⬝ᵥ (q - γ • x))).re +
        (‖t‖ ^ 2 * matrixNormSumDef (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re)) := ⟨_, rfl⟩
  have coreArithmeticDef_782 := CoreArithmeticNs3186.norm_abs_le_lem_110 p (q - γ • x) (u - γ • v) (k - γ • w - (t * γ) • r) t core_arithmetic_eq_lem_1284
  rw [← hN₃] at coreArithmeticDef_782
  obtain ⟨d₃, hd₃⟩ : ∃ d₃ : ℝ, d₃ = matrixNormSumDef (x + t • v + t ^ 2 • w + t ^ 3 • r) -
      (matrixNormSumDef x + 2 * (t * (star x ⬝ᵥ v)).re + (‖t‖ ^ 2 * matrixNormSumDef v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re)) := ⟨_, rfl⟩
  have coreArithmeticDef_430 := CoreArithmeticNs3186.norm_abs_le_lem_110 x v w r t core_arithmetic_eq_lem_1284
  rw [← hd₃] at coreArithmeticDef_430
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ z : ℂ, ∀ a b : Space2 N, ∀ j : ℕ, |2 * (z ^ j * (star a ⬝ᵥ b)).re| ≤ 2 * ‖z‖ ^ j * (matrixNormSumDef a + matrixNormSumDef b) := by
    intro z a b j
    rw [abs_mul, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (norm_le_lem_386 a b) (by positivity)
  have h_eq_hyp_6272 := core_arithmetic_eq_of_has_deriv_lem_2 t p (q - γ • x) 1
  have h_eq_hyp_5738 := core_arithmetic_eq_of_has_deriv_lem_2 t p (u - γ • v) 2
  have h_eq_hyp_5720 := core_arithmetic_eq_of_has_deriv_lem_2 t x v 1
  have h_eq_hyp_2984 := core_arithmetic_eq_of_has_deriv_lem_2 t x w 2
  simp only [pow_one] at h_eq_hyp_6272 h_eq_hyp_5720
  have polynomial_rings_le_lem_24 : 0 ≤ ‖t‖ ^ 3 := by positivity
  have h_ne_hyp_304 : 0 ≤ ‖t‖ ^ 2 := by positivity
  have hx0 := polynomial_rings_le_lem_1180 x
  have abs_sum_le_lem_246 := polynomial_rings_le_lem_1180 v
  obtain ⟨IsTendstoNeZeroPred2, h_step_hyp_21862⟩ : ∃ IsTendstoNeZeroPred2 : ℝ, IsTendstoNeZeroPred2 = (4 + 10 * A) * S := ⟨_, rfl⟩
  rw [← h_step_hyp_21862] at h_step_hyp_16456 h_step_hyp_56508 hCS
  have hK1 : 8 * IsTendstoNeZeroPred2 ≤ K₀ * S := by
    have e : K₀ * S = 8 * IsTendstoNeZeroPred2 + 32 * (A * S) + S := by rw [hK₀, h_step_hyp_21862]; ring
    rw [e]; linarith
  have h_le_hyp_5184 : 2 * IsTendstoNeZeroPred2 ≤ K₀ * S := by linarith
  have hK2 : 4 * A ≤ K₀ := by rw [hK₀]; linarith
  have hp1 : matrixNormSumDef p ≤ K₀ * S := by linarith
  have h_step_hyp_20410 : matrixNormSumDef p + matrixNormSumDef (q - γ • x) + matrixNormSumDef (u - γ • v) ≤ IsTendstoNeZeroPred2 := by
    linarith [polynomial_rings_le_lem_1180 (k - γ • w - (t * γ) • r)]
  have hm1 := mul_le_mul_of_nonneg_left h_step_hyp_56508 matrix_linear_exists_lem_1318
  have h_le_hyp_4530 := mul_le_mul_of_nonneg_left h_le_hyp_5184 matrix_linear_exists_lem_1318
  have matrix_linear_eq_zero_lem_508 := mul_le_mul_of_nonneg_left h_step_hyp_20410 h_ne_hyp_304
  have h_eq_hyp_7292 := mul_le_mul_of_nonneg_left h_le_hyp_5184 h_ne_hyp_304
  have prop_fld_212 := mul_le_mul_of_nonneg_left h_step_hyp_16456 polynomial_rings_le_lem_24
  have h_eq_hyp_744 := mul_le_mul_of_nonneg_left hK1 polynomial_rings_le_lem_24
  have hxv : matrixNormSumDef x + matrixNormSumDef v ≤ 2 * A := by linarith
  have core_arithmetic_eq_lem_3242 := mul_le_mul_of_nonneg_left hxv matrix_linear_exists_lem_1318
  have h_le_hyp_13298 := mul_le_mul_of_nonneg_left hK2 matrix_linear_exists_lem_1318
  have hxw : matrixNormSumDef v + 2 * (matrixNormSumDef x + matrixNormSumDef w) ≤ 5 * A := by linarith
  have has_deriv_eq_lem_62 := mul_le_mul_of_nonneg_left hxw h_ne_hyp_304
  have h_deriv_le_hyp_2 : 5 * A * ‖t‖ ^ 2 ≤ K₀ * ‖t‖ ^ 2 := mul_le_mul_of_nonneg_right (by rw [hK₀]; linarith) h_ne_hyp_304
  have h_le_hyp_13408 : matrixNormSumDef x + matrixNormSumDef v + matrixNormSumDef w + matrixNormSumDef r ≤ 4 * A := by linarith
  have h_poly_hyp_102 := mul_le_mul_of_nonneg_left h_le_hyp_13408 polynomial_rings_le_lem_24
  have h_le_hyp_5160 : 32 * A * ‖t‖ ^ 3 ≤ K₀ * ‖t‖ ^ 3 := mul_le_mul_of_nonneg_right (by rw [hK₀]; linarith) polynomial_rings_le_lem_24
  obtain ⟨hpos, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := h_eq_hyp_1326 (matrixNormSumDef p) (2 * (t * (star p ⬝ᵥ (q - γ • x))).re)
    (‖t‖ ^ 2 * matrixNormSumDef (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) N₃
    (matrixNormSumDef x) (2 * (t * (star x ⬝ᵥ v)).re) (‖t‖ ^ 2 * matrixNormSumDef v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) d₃ S ‖t‖ hS0 matrix_linear_exists_lem_1318 h_step_hyp_47372 h_step_hyp_62116
    (by rw [abs_of_nonneg hp0]; exact hp1)
    (by refine h_eq_hyp_6272.trans ?_; linarith)
    (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h_ne_hyp_304, abs_of_nonneg (polynomial_rings_le_lem_1180 _)]
      have := mul_nonneg h_ne_hyp_304 hp0
      have := mul_nonneg h_ne_hyp_304 (polynomial_rings_le_lem_1180 (q - γ • x))
      linarith)
    (by refine coreArithmeticDef_782.trans ?_; linarith)
    (by refine h_eq_hyp_5720.trans ?_; linarith)
    (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h_ne_hyp_304, abs_of_nonneg abs_sum_le_lem_246]
      linarith)
    (by refine coreArithmeticDef_430.trans ?_; linarith)
  have hsum : matrixNormSumDef p + 2 * (t * (star p ⬝ᵥ (q - γ • x))).re +
      (‖t‖ ^ 2 * matrixNormSumDef (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) + N₃ =
      matrixNormSumDef (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) := by
    rw [hN₃]; ring
  have h_sum_hyp_326 : matrixNormSumDef x + 2 * (t * (star x ⬝ᵥ v)).re + (‖t‖ ^ 2 * matrixNormSumDef v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) + d₃ =
      matrixNormSumDef (x + t • v + t ^ 2 • w + t ^ 3 • r) := by
    rw [hd₃]; ring
  rw [hsum, h_sum_hyp_326] at supp_coeff_le_of_mvpoly_poly_lem_80
  have hx' : 0 < matrixNormSumDef x := hm.trans_le h_step_hyp_62116
  have h_step_hyp_24042 : IsNormLtPred x v p q γ = (matrixNormSumDef (q - γ • x) + ‖star x ⬝ᵥ v / (matrixNormSumDef x : ℂ)‖ ^ 2 * matrixNormSumDef p -
      2 * (star x ⬝ᵥ v / (matrixNormSumDef x : ℂ) * star (star p ⬝ᵥ (q - γ • x))).re -
      (matrixNormSumDef x * matrixNormSumDef v - ‖star x ⬝ᵥ v‖ ^ 2) / matrixNormSumDef x ^ 2 * matrixNormSumDef p) / matrixNormSumDef x := by
    rw [IsNormLtPred, norm_eq_lem_260]; rfl
  rw [convexMeasureDef_250, convexMeasureDef_98, h_step_hyp_24042, ← norm_eq_lem_446 t _ _ _ _ _ _ _ _ hx']
  have := le_abs_self (matrixNormSumDef (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) /
      matrixNormSumDef (x + t • v + t ^ 2 • w + t ^ 3 • r) -
      (matrixNormSumDef p / matrixNormSumDef x + (2 * (t * (star p ⬝ᵥ (q - γ • x))).re / matrixNormSumDef x - matrixNormSumDef p * (2 * (t * (star x ⬝ᵥ v)).re) / matrixNormSumDef x ^ 2) +
        ((‖t‖ ^ 2 * matrixNormSumDef (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) / matrixNormSumDef x -
          2 * (t * (star p ⬝ᵥ (q - γ • x))).re * (2 * (t * (star x ⬝ᵥ v)).re) / matrixNormSumDef x ^ 2 +
          matrixNormSumDef p * ((2 * (t * (star x ⬝ᵥ v)).re) ^ 2 / matrixNormSumDef x ^ 3 -
            (‖t‖ ^ 2 * matrixNormSumDef v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) / matrixNormSumDef x ^ 2))))
  linarith


private lemma norm_sum_le_lem_82 (v : Space2 N) : matrixNormSumDef v ≤ N * ‖v‖ ^ 2 := by
  unfold matrixNormSumDef
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 := by
        gcongr with i; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private lemma convex_measure_le_lem_820 {n : ℕ} {C : Cone N n} {T : ℝ} {X : ℂ → Space2 N} {B L}
    (h : C.IsMatrixLinearEqPred736 T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 / ((N + 1) * max T 1) ^ 2 ≤ matrixNormSumDef (X z) := by
  have h1 : L z 0 ⬝ᵥ X z = 1 := by simpa using (h.1 z hz).2 0 0
  have hL : ‖L z‖ ≤ T := h.2.2.2.2.1 z hz
  have h_le_hyp_4022 : ∀ i, ‖L z 0 i‖ ≤ T := fun i => ((norm_le_pi_norm (L z 0) i).trans (norm_le_pi_norm (L z) 0)).trans hL
  have hle : 1 ≤ N * T * ‖X z‖ := by
    calc (1 : ℝ) = ‖L z 0 ⬝ᵥ X z‖ := by simp [h1]
      _ ≤ ∑ i, ‖L z 0 i * X z i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, T * ‖X z‖ := by
          gcongr with i
          rw [norm_mul]
          exact mul_le_mul (h_le_hyp_4022 i) (norm_le_pi_norm (X z) i) (norm_nonneg _) ((norm_nonneg _).trans (h_le_hyp_4022 i))
      _ = N * T * ‖X z‖ := by simp [mul_assoc]
  have hc : 0 < ((N : ℝ) + 1) * max T 1 := by positivity
  have h_step_hyp_44056 : (N : ℝ) * T ≤ (N + 1) * max T 1 := by
    have : T ≤ max T 1 := le_max_left _ _
    have : (1 : ℝ) ≤ max T 1 := le_max_right _ _
    nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  have hX : 1 ≤ (N + 1) * max T 1 * ‖X z‖ := by
    nlinarith [norm_nonneg (X z)]
  have hX' : 1 / ((N + 1) * max T 1) ≤ ‖X z‖ := by
    rw [div_le_iff₀ hc]; linarith
  calc 1 / ((N + 1) * max T 1) ^ 2 = (1 / ((N + 1) * max T 1)) ^ 2 := by rw [one_div_pow]
    _ ≤ ‖X z‖ ^ 2 := by gcongr
    _ ≤ matrixNormSumDef (X z) := sqrt_norm_le_lem_6 _

private lemma cont_eq_lem_202 {f : ℂ → Space2 N} {z : ℂ} (hf : ContinuousAt f z) :
    ContinuousAt (fun x => matrixNormSumDef (f x)) z :=
  cont_eq_lem_56.continuousAt.comp hf

private lemma cont_eq_lem_294 {f g : ℂ → Space2 N} {z : ℂ} (hf : ContinuousAt f z)
    (hg : ContinuousAt g z) : ContinuousAt (fun x => star (f x) ⬝ᵥ g x) z := by
  unfold dotProduct
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (((continuous_apply i).continuousAt.comp hf).star).mul ((continuous_apply i).continuousAt.comp hg)

private lemma cont_deriv_eq_of_analytic_lem_4 {X V W : ℂ → Space2 N} {a : ℂ → ℂ} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hW : AnalyticOnNhd ℂ W (closedBall 0 1))
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (h_step_hyp_61424 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < matrixNormSumDef (X z)) :
    ContinuousOn (fun z => convexMeasureDef_250 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (closedBall 0 1) ∧
    ContinuousOn (fun z => convexMeasureDef_98 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z))
      (closedBall 0 1) ∧
    ContinuousOn (fun z => IsNormLtPred (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (closedBall 0 1) ∧
    ContinuousOn (fun z => matrixNormSumDef (deriv X z) / matrixNormSumDef (X z)) (closedBall 0 1) := by
  have key : ∀ z ∈ closedBall (0 : ℂ) 1,
      ContinuousAt (fun z => convexMeasureDef_250 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) z ∧
      ContinuousAt (fun z => convexMeasureDef_98 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)) z ∧
      ContinuousAt (fun z => IsNormLtPred (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) z ∧
      ContinuousAt (fun z => matrixNormSumDef (deriv X z) / matrixNormSumDef (X z)) z := by
    intro z hz
    have h0 : matrixNormSumDef (X z) ≠ 0 := (h_step_hyp_61424 z hz).ne'
    have h_deriv_hyp_28 : (matrixNormSumDef (X z) : ℂ) ≠ 0 := by exact_mod_cast h0
    have mvpoly_poly_coeff_le_lem_128 : ContinuousAt X z := (hX z hz).continuousAt
    have coreArithmeticDef_800 : ContinuousAt V z := (hV z hz).continuousAt
    have coreArithmeticDef_1054 : ContinuousAt W z := (hW z hz).continuousAt
    have h_cont_hyp_70 : ContinuousAt (deriv X) z := (hX z hz).deriv.continuousAt
    have h_cont_hyp_24 : ContinuousAt (deriv V) z := (hV z hz).deriv.continuousAt
    have h_cont_hyp_58 : ContinuousAt (deriv W) z := (hW z hz).deriv.continuousAt
    have ca' : ContinuousAt (deriv a) z := (ha z hz).deriv.continuousAt
    have prop_fld_2348 := cont_eq_lem_202 mvpoly_poly_coeff_le_lem_128
    have h_eq_hyp_3230 := cont_eq_lem_202 h_cont_hyp_70
    have h_eq_hyp_5834 := cont_eq_lem_294 mvpoly_poly_coeff_le_lem_128 coreArithmeticDef_800
    have h_eq_hyp_9714 := cont_eq_lem_294 mvpoly_poly_coeff_le_lem_128 coreArithmeticDef_1054
    have d1 := cont_eq_lem_294 h_cont_hyp_70 (h_cont_hyp_24.sub (ca'.smul mvpoly_poly_coeff_le_lem_128))
    have d2 := cont_eq_lem_294 h_cont_hyp_70 (h_cont_hyp_58.sub (ca'.smul coreArithmeticDef_800))
    have cn : ContinuousAt (fun x => (matrixNormSumDef (X x) : ℂ)) z := Complex.continuous_ofReal.continuousAt.comp prop_fld_2348
    have cp : ContinuousAt (fun x => (matrixNormSumDef (deriv X x) : ℂ)) z := Complex.continuous_ofReal.continuousAt.comp h_eq_hyp_3230
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold convexMeasureDef_250
      exact ((continuousAt_const.mul d1).div cn h_deriv_hyp_28).sub
        (((continuousAt_const.mul cp).mul h_eq_hyp_5834).div (cn.pow 2) (pow_ne_zero 2 h_deriv_hyp_28))
    · unfold convexMeasureDef_98
      exact ((((continuousAt_const.mul d2).div cn h_deriv_hyp_28).sub
        (((continuousAt_const.mul d1).mul h_eq_hyp_5834).div (cn.pow 2) (pow_ne_zero 2 h_deriv_hyp_28))).add
        (((continuousAt_const.mul cp).mul (h_eq_hyp_5834.pow 2)).div (cn.pow 3) (pow_ne_zero 3 h_deriv_hyp_28))).sub
        (((continuousAt_const.mul cp).mul h_eq_hyp_9714).div (cn.pow 2) (pow_ne_zero 2 h_deriv_hyp_28))
    · unfold IsNormLtPred matrixNormDef
      refine ContinuousAt.div ?_ prop_fld_2348 h0
      refine ContinuousAt.sub ?_ (ContinuousAt.mul ?_ h_eq_hyp_3230)
      · exact cont_eq_lem_202 ((h_cont_hyp_24.sub (ca'.smul mvpoly_poly_coeff_le_lem_128)).sub ((h_eq_hyp_5834.div cn h_deriv_hyp_28).smul h_cont_hyp_70))
      · exact ((prop_fld_2348.mul (cont_eq_lem_202 coreArithmeticDef_800)).sub (h_eq_hyp_5834.norm.pow 2)).div (prop_fld_2348.pow 2) (pow_ne_zero 2 h0)
    · exact h_eq_hyp_3230.div prop_fld_2348 h0
  exact ⟨fun z hz => (key z hz).1.continuousWithinAt, fun z hz => (key z hz).2.1.continuousWithinAt,
    fun z hz => (key z hz).2.2.1.continuousWithinAt, fun z hz => (key z hz).2.2.2.continuousWithinAt⟩

private lemma integrable_prop_of_cont_lem_6 {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ContinuousOn f (closedBall 0 1)) : IntegrableOn f (ball 0 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma integrable_deriv_eq_of_analytic_lem_10 {f : ℂ → Space2 N} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => matrixNormSumDef (deriv f z)) (ball 0 1) ∧ IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) := by
  have c : ContinuousOn (deriv f) (closedBall 0 1) := hf.deriv.continuousOn
  exact ⟨integrable_prop_of_cont_lem_6 (cont_eq_lem_56.comp_continuousOn c),
    integrable_prop_of_cont_lem_6 ((continuous_norm.comp_continuousOn c).pow 2)⟩

private lemma deriv_integral_le_lem {T : ℝ} {f : ℂ → Space2 N} (hf : IsAnalyticDerivNormLePred T f) :
    ∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv f z) ≤ N * T := by
  obtain ⟨h1, h2⟩ := integrable_deriv_eq_of_analytic_lem_10 hf.1
  calc ∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv f z) ≤ ∫ z in ball (0 : ℂ) 1, (N : ℝ) * ‖deriv f z‖ ^ 2 :=
        integral_mono h1 (h2.const_mul _) fun z => norm_sum_le_lem_82 _
    _ = N * ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 := integral_const_mul _ _
    _ ≤ N * T := mul_le_mul_of_nonneg_left hf.2.2 (Nat.cast_nonneg _)

private lemma convex_measure_eq_of_integrable_lem_10 (b : ℝ) (h_step_hyp_39910 h_step_hyp_44876 : ℂ) (s : ℝ) :
    Real.circleAverage (fun t => b + (t * h_step_hyp_39910).re + (t ^ 2 * h_step_hyp_44876).re) 0 s = b := by
  set g : ℂ → ℂ := fun t => (b : ℂ) + t * h_step_hyp_39910 + t ^ 2 * h_step_hyp_44876 with hg
  have hd : Differentiable ℂ g := by fun_prop
  have e : (fun t : ℂ => b + (t * h_step_hyp_39910).re + (t ^ 2 * h_step_hyp_44876).re) = Complex.reCLM ∘ g := by
    funext t; simp [g]
  rw [e, ContinuousLinearMap.circleAverage_comp_comm _ (hd.continuous.continuousOn.circleIntegrable'),
    hd.diffContOnCl.circleAverage]
  simp [g]

private lemma deriv_eq_of_analytic_lem_2 {X V W R Y : ℂ → Space2 N} (t : ℂ) (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hW : AnalyticOnNhd ℂ W (closedBall 0 1))
    (hR : AnalyticOnNhd ℂ R (closedBall 0 1))
    (hY : ∀ z ∈ closedBall (0 : ℂ) 1, Y z = X z + t • V z + t ^ 2 • W z + t ^ 3 • R z) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv Y z = deriv X z + t • deriv V z + t ^ 2 • deriv W z + t ^ 3 • deriv R z := by
  have deriv_card_coeff_prop_lem : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have heq : Y =ᶠ[𝓝 z] fun z => X z + t • V z + t ^ 2 • W z + t ^ 3 • R z := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hY w (ball_subset_closedBall hw)
  rw [heq.deriv_eq]
  exact ((((hX z deriv_card_coeff_prop_lem).differentiableAt.hasDerivAt.add ((hV z deriv_card_coeff_prop_lem).differentiableAt.hasDerivAt.const_smul t)).add
    ((hW z deriv_card_coeff_prop_lem).differentiableAt.hasDerivAt.const_smul (t ^ 2))).add
      ((hR z deriv_card_coeff_prop_lem).differentiableAt.hasDerivAt.const_smul (t ^ 3))).deriv

private lemma deriv_integral_eq_of_diff_lem (a : ℂ → ℂ) (Y : ℂ → Space2 N) (t : ℂ)
    (hY : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ Y z) (ha : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ a z) :
    derivIntegralDef (fun z => exp (-t * a z) • Y z) =
      ∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv Y z - (t * deriv a z) • Y z) / matrixNormSumDef (Y z) := by
  unfold derivIntegralDef
  refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
  have h1 : HasDerivAt (fun z => exp (-t * a z)) (exp (-t * a z) * (-t * deriv a z)) z :=
    ((ha z hz).hasDerivAt.const_mul (-t)).cexp
  have hd : HasDerivAt (fun z => exp (-t * a z) • Y z) (exp (-t * a z) • (deriv Y z - (t * deriv a z) • Y z)) z := by
    convert h1.smul (hY z hz).hasDerivAt using 1
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  simp only [hd.deriv, norm_le_lem_182]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (exp_ne_zero _)))

private lemma cont_eq_of_analytic_lem_2 {ρ s : ℝ} {Y : ℂ → ℂ → Space2 N} {a : ℂ → ℂ}
    (hY : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) ∧ Y t z ≠ 0)
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (h_lt_hyp_108 : s < ρ) :
    ContinuousOn (fun t => derivIntegralDef fun z => exp (-t * a z) • Y t z) (sphere 0 s) := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [sphere_eq_empty_of_neg hs]
    exact continuousOn_empty _
  set F : ℂ × ℂ → Space2 N := fun p => Y p.1 p.2 with h_step_hyp_33128
  have hsub : ∀ t ∈ sphere (0 : ℂ) s, t ∈ ball (0 : ℂ) ρ := fun t ht => by
    rw [mem_sphere_zero_iff_norm] at ht
    rw [mem_ball_zero_iff]
    linarith
  have diff_deriv_eq_lem_12 : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      HasDerivAt (Y t) (fderiv ℂ F (t, z) (0, 1)) z := by
    intro t ht z hz
    have h1 : HasDerivAt (fun z : ℂ => (t, z)) ((0 : ℂ), (1 : ℂ)) z :=
      (hasDerivAt_const z t).prodMk (hasDerivAt_id z)
    exact (hY t ht z hz).1.differentiableAt.hasFDerivAt.comp_hasDerivAt z h1
  have hda : ContinuousOn (deriv a) (closedBall 0 1) := ha.deriv.continuousOn
  set G : ℂ × ℂ → ℝ := fun q => matrixNormSumDef (fderiv ℂ F q (0, 1) - (q.1 * deriv a q.2) • F q) / matrixNormSumDef (F q) with h_step_hyp_17858
  have hG : ContinuousOn G (sphere (0 : ℂ) s ×ˢ closedBall (0 : ℂ) 1) := by
    intro q hq
    have h1 : q.1 ∈ ball (0 : ℂ) ρ := hsub _ hq.1
    have h2 : q.2 ∈ closedBall (0 : ℂ) 1 := hq.2
    have hA : AnalyticAt ℂ F q := (hY q.1 h1 q.2 h2).1
    have hFc : ContinuousAt F q := hA.continuousAt
    have h_cont_hyp_196 : ContinuousAt (fun q => fderiv ℂ F q (0, 1)) q :=
      hA.fderiv.continuousAt.clm_apply continuousAt_const
    have hac : ContinuousWithinAt (fun q : ℂ × ℂ => deriv a q.2) (sphere (0 : ℂ) s ×ˢ closedBall (0 : ℂ) 1) q :=
      (hda q.2 h2).comp continuousAt_snd.continuousWithinAt (fun q hq => hq.2)
    exact (cont_eq_lem_56.continuousAt.comp_continuousWithinAt (h_cont_hyp_196.continuousWithinAt.sub
      ((continuousAt_fst.continuousWithinAt.mul hac).smul hFc.continuousWithinAt))).div
      (cont_eq_lem_56.continuousAt.comp_continuousWithinAt hFc.continuousWithinAt)
      (norm_ne_zero_lem_18 (hY q.1 h1 q.2 h2).2)
  obtain ⟨Cb, h_step_hyp_9860⟩ := ((isCompact_sphere (0 : ℂ) s).prod (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn hG
  have heq : EqOn (fun t => derivIntegralDef fun z => exp (-t * a z) • Y t z) (fun t => ∫ z in ball (0 : ℂ) 1, G (t, z))
      (sphere 0 s) := by
    intro t ht
    have h_norm_lt_hyp_54 := hsub t ht
    simp only
    rw [deriv_integral_eq_of_diff_lem a (Y t) t (fun z hz => (diff_deriv_eq_lem_12 t h_norm_lt_hyp_54 z (ball_subset_closedBall hz)).differentiableAt)
      (fun z hz => (ha z (ball_subset_closedBall hz)).differentiableAt)]
    refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
    simp only [h_step_hyp_17858, h_step_hyp_33128, (diff_deriv_eq_lem_12 t h_norm_lt_hyp_54 z (ball_subset_closedBall hz)).deriv]
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_of_dominated (bound := fun _ => Cb) (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
  · exact (hG.comp (by fun_prop : Continuous fun z : ℂ => (t, z)).continuousOn
      (fun z hz => ⟨ht, ball_subset_closedBall hz⟩)).aestronglyMeasurable measurableSet_ball
  · exact ae_restrict_of_forall_mem measurableSet_ball (fun z hz => h_step_hyp_9860 (t, z) ⟨ht, ball_subset_closedBall hz⟩)
  · exact integrableOn_const
  · exact ae_restrict_of_forall_mem measurableSet_ball (fun z hz =>
      hG.comp (by fun_prop : Continuous fun t : ℂ => (t, z)).continuousOn
        (fun t ht => ⟨ht, ball_subset_closedBall hz⟩))

theorem convex_measure_eq_lem_7296 : IsAnalyticIntegrableDerivEventuallyPred := by
  intro N n C ρ T hρ η hη
  set m : ℝ := 1 / ((N + 1) * max T 1) ^ 2 with h_eq_hyp_2040
  have hm : 0 < m := by
    have : 0 < ((N : ℝ) + 1) * max T 1 := mul_pos (by positivity) (lt_max_of_lt_right one_pos)
    positivity
  obtain ⟨K, s₀, hK, hs₀, h_eq_hyp_8974⟩ := exp_norm_le_lem_48 N T m hm
  set Q : ℝ := K * (4 * N * T + T) with hQ
  have hε : 0 < min ρ (min s₀ (η / (|Q| + 1))) := lt_min hρ (lt_min hs₀ (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs
  obtain ⟨hs0, h_norm_lt_hyp_12⟩ := hs
  have h_lt_hyp_108 : s < ρ := lt_of_lt_of_le h_norm_lt_hyp_12 (min_le_left _ _)
  have h_lt_hyp_476 : s ≤ s₀ := (lt_of_lt_of_le h_norm_lt_hyp_12 ((min_le_right _ _).trans (min_le_left _ _))).le
  have h_le_hyp_532 : s * Q ≤ η := by
    have h1 : s < η / (|Q| + 1) := lt_of_lt_of_le h_norm_lt_hyp_12 ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : s * (|Q| + 1) < η := (lt_div_iff₀ (by positivity)).1 h1
    nlinarith [le_abs_self Q, abs_nonneg Q]
  intro X B L V Y a hF hV hY ha h_step_hyp_25766
  obtain ⟨h_step_hyp_39358, h_le_hyp_11880, h_step_hyp_18248, h_ne_zero_hyp_1758⟩ := hF
  obtain ⟨h_step_hyp_52078, W, R, h_step_hyp_44912, hR⟩ := hY
  have h_step_hyp_61424 : ∀ z ∈ closedBall (0 : ℂ) 1, m ≤ matrixNormSumDef (X z) := fun z hz =>
    convex_measure_le_lem_820 ⟨h_step_hyp_39358, h_le_hyp_11880, h_step_hyp_18248, h_ne_zero_hyp_1758⟩ hz
  have h_norm_lt_hyp_42 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < matrixNormSumDef (X z) := fun z hz => hm.trans_le (h_step_hyp_61424 z hz)
  have hcont : ContinuousOn (fun t => derivIntegralDef fun z => exp (-t * a z) • Y t z) (sphere 0 s) :=
    cont_eq_of_analytic_lem_2 (fun t ht z hz => ⟨(h_step_hyp_52078 t ht z hz).1, (h_step_hyp_52078 t ht z hz).2.1⟩) ha h_lt_hyp_108
  have hint : CircleIntegrable (fun t => derivIntegralDef fun z => exp (-t * a z) • Y t z) 0 s :=
    hcont.circleIntegrable hs0.le
  refine ⟨hint, ?_⟩
  obtain ⟨hc₁, hc₂, hc₃, hc₀⟩ := cont_deriv_eq_of_analytic_lem_4 h_le_hyp_11880.1 hV.1 h_step_hyp_44912.1 ha h_norm_lt_hyp_42
  set h_step_hyp_39910 : ℂ := ∫ z in ball (0 : ℂ) 1, convexMeasureDef_250 (X z) (V z) (deriv X z) (deriv V z) (deriv a z) with hℓ₁
  set h_step_hyp_44876 : ℂ := ∫ z in ball (0 : ℂ) 1,
    convexMeasureDef_98 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z) with hℓ₂
  set b : ℝ := derivIntegralDef X + s ^ 2 * (derivIntegralDef_2 X V a + η) with hb
  have matrix_det_le_of_cont_lem : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ a z := fun z hz =>
    (ha z (ball_subset_closedBall hz)).differentiableAt
  have hI₁ : IntegrableOn (fun z => convexMeasureDef_250 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (ball 0 1) :=
    integrable_prop_of_cont_lem_6 hc₁
  have hI₂ : IntegrableOn
      (fun z => convexMeasureDef_98 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)) (ball 0 1) :=
    integrable_prop_of_cont_lem_6 hc₂
  have hI₃ : IntegrableOn (fun z => IsNormLtPred (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (ball 0 1) :=
    integrable_prop_of_cont_lem_6 hc₃
  have hI₀ : IntegrableOn (fun z => matrixNormSumDef (deriv X z) / matrixNormSumDef (X z)) (ball 0 1) :=
    integrable_prop_of_cont_lem_6 hc₀
  have h_integrable_hyp_130 : IntegrableOn (fun z => ‖deriv a z‖ ^ 2) (ball 0 1) :=
    integrable_prop_of_cont_lem_6 ((ha.deriv.continuousOn).norm.pow 2)
  have key : ∀ t ∈ sphere (0 : ℂ) |s|, (derivIntegralDef fun z => exp (-t * a z) • Y t z) ≤
      b + (t * h_step_hyp_39910).re + (t ^ 2 * h_step_hyp_44876).re := by
    intro t ht
    have primeSpectrumIdealPrimeDef : ‖t‖ = s := by rwa [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
    have h_norm_lt_hyp_54 : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff, primeSpectrumIdealPrimeDef]; exact h_lt_hyp_108
    obtain ⟨hRb, h_step_hyp_6808, -, -⟩ := hR t h_norm_lt_hyp_54
    have h_tot_deg_le_hyp_96 : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (Y t) z := fun z hz =>
      ((h_step_hyp_52078 t h_norm_lt_hyp_54 z (ball_subset_closedBall hz)).1.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
    rw [deriv_integral_eq_of_diff_lem a (Y t) t h_tot_deg_le_hyp_96 matrix_det_le_of_cont_lem]
    have hIS := integrable_deriv_eq_of_analytic_lem_10 h_le_hyp_11880.1
    have h_eq_hyp_6096 := integrable_deriv_eq_of_analytic_lem_10 hV.1
    have h_le_hyp_7218 := integrable_deriv_eq_of_analytic_lem_10 h_step_hyp_44912.1
    have hIR := integrable_deriv_eq_of_analytic_lem_10 hRb.1
    have matrix_linear_exists_lem_288 : ∀ z ∈ ball (0 : ℂ) 1, matrixNormSumDef (deriv (Y t) z - (t * deriv a z) • Y t z) / matrixNormSumDef (Y t z) ≤
        matrixNormSumDef (deriv X z) / matrixNormSumDef (X z) + (t * convexMeasureDef_250 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)).re +
          (t ^ 2 * convexMeasureDef_98 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)).re +
          ‖t‖ ^ 2 * IsNormLtPred (X z) (V z) (deriv X z) (deriv V z) (deriv a z) +
          K * ‖t‖ ^ 3 * (matrixNormSumDef (deriv X z) + matrixNormSumDef (deriv V z) + matrixNormSumDef (deriv W z) + matrixNormSumDef (deriv (R t) z) +
            ‖deriv a z‖ ^ 2) := by
      intro z hz
      have deriv_card_coeff_prop_lem := ball_subset_closedBall hz
      rw [deriv_eq_of_analytic_lem_2 t h_le_hyp_11880.1 hV.1 h_step_hyp_44912.1 hRb.1 h_step_hyp_6808 hz, h_step_hyp_6808 z deriv_card_coeff_prop_lem]
      exact h_eq_hyp_8974 _ _ _ _ _ _ _ _ _ _ (h_le_hyp_11880.2.1 z deriv_card_coeff_prop_lem) (hV.2.1 z deriv_card_coeff_prop_lem) (h_step_hyp_44912.2.1 z deriv_card_coeff_prop_lem) (hRb.2.1 z deriv_card_coeff_prop_lem)
        (h_step_hyp_61424 z deriv_card_coeff_prop_lem) (primeSpectrumIdealPrimeDef ▸ h_lt_hyp_476)
    have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ (c : ℂ) (f : ℂ → ℂ), IntegrableOn f (ball 0 1) →
        ∫ z in ball (0 : ℂ) 1, (c * f z).re = (c * ∫ z in ball (0 : ℂ) 1, f z).re := by
      intro c f hf
      rw [← integral_const_mul]
      exact integral_re (hf.const_mul c)
    calc (∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv (Y t) z - (t * deriv a z) • Y t z) / matrixNormSumDef (Y t z))
        ≤ ∫ z in ball (0 : ℂ) 1, (matrixNormSumDef (deriv X z) / matrixNormSumDef (X z) +
            (t * convexMeasureDef_250 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)).re +
            (t ^ 2 * convexMeasureDef_98 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)).re +
            ‖t‖ ^ 2 * IsNormLtPred (X z) (V z) (deriv X z) (deriv V z) (deriv a z) +
            K * ‖t‖ ^ 3 * (matrixNormSumDef (deriv X z) + matrixNormSumDef (deriv V z) + matrixNormSumDef (deriv W z) + matrixNormSumDef (deriv (R t) z) +
              ‖deriv a z‖ ^ 2)) := by
          refine integral_mono_of_nonneg ?_ ?_ ?_
          · exact ae_restrict_of_forall_mem measurableSet_ball fun z _ =>
              div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (Finset.sum_nonneg fun i _ => by positivity)
          · exact ((((hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re).add
              (hI₃.const_mul _)).add ((((((hIS.1.add h_eq_hyp_6096.1).add h_le_hyp_7218.1).add hIR.1).add h_integrable_hyp_130)).const_mul _))
          · exact ae_restrict_of_forall_mem measurableSet_ball matrix_linear_exists_lem_288
      _ = derivIntegralDef X + (t * h_step_hyp_39910).re + (t ^ 2 * h_step_hyp_44876).re + ‖t‖ ^ 2 * derivIntegralDef_2 X V a +
            K * ‖t‖ ^ 3 * ((∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv X z)) + (∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv V z)) +
              (∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv W z)) + (∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv (R t) z)) +
              ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2) := by
          rw [integral_add, integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
            integral_add, integral_add, integral_add, integral_add, core_arithmetic_eq_of_has_deriv_lem_2 t _ hI₁, core_arithmetic_eq_of_has_deriv_lem_2 (t ^ 2) _ hI₂]
          · rfl
          all_goals first
            | exact hI₀ | exact (hI₁.const_mul t).re | exact (hI₂.const_mul (t ^ 2)).re
            | exact hI₃.const_mul _ | exact hIS.1 | exact h_eq_hyp_6096.1 | exact h_le_hyp_7218.1 | exact hIR.1 | exact h_integrable_hyp_130
            | exact hIS.1.add h_eq_hyp_6096.1 | exact (hIS.1.add h_eq_hyp_6096.1).add h_le_hyp_7218.1 | exact ((hIS.1.add h_eq_hyp_6096.1).add h_le_hyp_7218.1).add hIR.1
            | exact (((((hIS.1.add h_eq_hyp_6096.1).add h_le_hyp_7218.1).add hIR.1).add h_integrable_hyp_130)).const_mul _
            | exact hI₀.add (hI₁.const_mul t).re | exact (hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re
            | exact ((hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re).add (hI₃.const_mul _)
      _ ≤ b + (t * h_step_hyp_39910).re + (t ^ 2 * h_step_hyp_44876).re := by
          have h1 := deriv_integral_le_lem h_le_hyp_11880
          have h2 := deriv_integral_le_lem hV
          have h3 := deriv_integral_le_lem h_step_hyp_44912
          have h4 := deriv_integral_le_lem hRb
          rw [primeSpectrumIdealPrimeDef, hb]
          have h5 : K * s ^ 3 * ((∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv X z)) + (∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv V z)) +
              (∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv W z)) + (∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv (R t) z)) +
              ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2) ≤ K * s ^ 3 * (4 * N * T + T) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have core_arithmetic_eq_lem_23628 : K * s ^ 3 * (4 * N * T + T) ≤ s ^ 2 * η := by
            have : K * s ^ 3 * (4 * N * T + T) = s ^ 2 * (s * Q) := by rw [hQ]; ring
            rw [this]; exact mul_le_mul_of_nonneg_left h_le_hyp_532 (by positivity)
          nlinarith
  calc Real.circleAverage (fun t => derivIntegralDef fun z => exp (-t * a z) • Y t z) 0 s
      ≤ Real.circleAverage (fun t => b + (t * h_step_hyp_39910).re + (t ^ 2 * h_step_hyp_44876).re) 0 s :=
        Real.circleAverage_mono hint (ContinuousOn.circleIntegrable' (by fun_prop)) key
    _ = b := convex_measure_eq_of_integrable_lem_10 b h_step_hyp_39910 h_step_hyp_44876 s

end Arithmetic2.Hyperbolic
