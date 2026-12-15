import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmetic472
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleAbsEq
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmeticNs3616
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearMemPart2
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearMatrix
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart12
import Proofs.CombinatoricsGraph.MatrixLinearNs2372BaseMvpolyPolyEq
import Proofs.CoreArithmetic.CoreArithmeticNs3682NormLeDiff
import Proofs.MatrixLinear.MatrixLinearNs934DetNormExists
import Proofs.MatrixLinear.MatrixLinearNs1562DiffDetEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex
variable {g : ℕ}

private lemma matrix_eq_lem_772 (a b : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (a * b) = combinatoricsGraphDef_32 a * combinatoricsGraphDef_32 b := by
  simp only [combinatoricsGraphDef_32]
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma matrix_eq_lem_1702 : combinatoricsGraphDef_32 (1 : AbelianHeightsNs14 g ℤ) = 1 := by
  simp [combinatoricsGraphDef_32]

private lemma core_arithmetic_eq_lem_24950 (a b : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (a * b).1 τ = arithmeticAction a.1 (arithmeticAction b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := abelian_heights_eq_lem_1568 g
  rw [h1, h1, h1, Submonoid.coe_mul, matrix_eq_lem_772]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1

private lemma polynomial_rings_mem_lem_578 (a : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : arithmeticAction a.1 τ ∈ absDef_314 g := by
  obtain ⟨h1, h2, -, h4⟩ := abelian_heights_eq_lem_1568 g
  rw [h1]
  exact ((h4 _ (h2 a).1).2 τ hτ).1

private lemma core_arithmetic_eq_lem_248 {τ : ArtinGaloisNs1088 g} : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := abelian_heights_eq_lem_1568 g
  rw [h1, OneMemClass.coe_one, matrix_eq_lem_1702]
  exact (h3 τ).1

private lemma core_arithmetic_eq_lem_17706 (a : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : arithmeticAction a⁻¹.1 (arithmeticAction a.1 τ) = τ := by
  rw [← core_arithmetic_eq_lem_24950 _ _ hτ, inv_mul_cancel, core_arithmetic_eq_lem_248]

private lemma core_arithmetic_eq_lem_540 (a : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : arithmeticAction a.1 (arithmeticAction a⁻¹.1 τ) = τ := by
  rw [← core_arithmetic_eq_lem_24950 _ _ hτ, mul_inv_cancel, core_arithmetic_eq_lem_248]

private lemma cont_eq_lem_394 (a : IsMultiplicativeSpectrumPoint g) : ContinuousOn (arithmeticAction a.1) (absDef_314 g) := by
  obtain ⟨h1, h2, -, h4⟩ := abelian_heights_eq_lem_1568 g
  rw [show arithmeticAction a.1 = artinGaloisDef_1512 (combinatoricsGraphDef_32 a.1) from funext (h1 a.1)]
  exact (h4 _ (h2 a).1).1

private lemma core_arithmetic_eq_of_matrix_lem_784 (σ : ArtinGaloisNs1088 g) (S : Matrix (Fin g) (Fin g) ℝ) (z : ℂ)
    (B : Matrix (Fin g) (Fin g) ℤ) :
    sumDef_590 (σ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ)) = sumDef_590 σ + z.im * S.trace := by
  simp [sumDef_590, Matrix.trace, Finset.sum_add_distrib, Finset.mul_sum]

private lemma exp_le_of_log_lem_12 {δ C₁ η t τS : ℝ} (m k : ℕ) (hδ : 0 < δ) (hC : δ ≤ C₁) (hη : 0 < η)
    (ht : Real.log (4 * (C₁ / δ) ^ (2 * (m + 1))) / (δ * η ^ 2) ≤ t) (hS : η * t ≤ τS) :
    C₁ ^ (2 * (m * (k + 1) + k)) * Real.exp (-(δ * (k + 1) * τS * η)) ≤
      δ ^ (2 * (m * (k + 1) + k)) / 4 := by
  set q := C₁ / δ with hq
  have polynomial_rings_eq_lem_774 : 1 ≤ q := by rw [hq, le_div_iff₀ hδ]; linarith
  set a := q ^ (2 * (m + 1)) with ha
  have polynomial_rings_lt_lem_106 : 1 ≤ a := one_le_pow₀ polynomial_rings_eq_lem_774
  have hC₁ : C₁ = δ * q := by rw [hq]; field_simp
  have diff_on_diff_exists_lem_8 : (k + 1 : ℝ) * Real.log (4 * a) ≤ δ * (k + 1) * τS * η := by
    have h1 : Real.log (4 * a) ≤ δ * η ^ 2 * t := by
      rw [div_le_iff₀ (by positivity)] at ht; linarith
    have h2 : δ * η ^ 2 * t ≤ δ * η * τS := by
      have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ δ * η)
      nlinarith
    have h3 : (0 : ℝ) ≤ k + 1 := by positivity
    nlinarith
  have matrix_linear_eq_lem_5150 : Real.exp (-(δ * (k + 1) * τS * η)) ≤ ((4 * a) ^ (k + 1))⁻¹ := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * a), ← Real.exp_nat_mul, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have deriv_coeff_nat_deg_le_lem_6 : q ^ (2 * (m * (k + 1) + k)) ≤ a ^ (k + 1) := by
    rw [ha, ← pow_mul]
    exact pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by nlinarith)
  rw [hC₁, mul_pow]
  have h_le_hyp_3512 : 0 < δ ^ (2 * (m * (k + 1) + k)) := by positivity
  calc δ ^ (2 * (m * (k + 1) + k)) * q ^ (2 * (m * (k + 1) + k)) *
        Real.exp (-(δ * (k + 1) * τS * η))
      ≤ δ ^ (2 * (m * (k + 1) + k)) * a ^ (k + 1) * ((4 * a) ^ (k + 1))⁻¹ := by
        gcongr
    _ = δ ^ (2 * (m * (k + 1) + k)) * (1 / 4) ^ (k + 1) := by
        have : a ^ (k + 1) ≠ 0 := by positivity
        rw [mul_pow, one_div, inv_pow]
        field_simp
    _ ≤ δ ^ (2 * (m * (k + 1) + k)) * (1 / 4) :=
        mul_le_mul_of_nonneg_left (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)) h_le_hyp_3512.le
    _ = δ ^ (2 * (m * (k + 1) + k)) / 4 := by ring

private lemma core_arithmetic_le_lem_2376 {D X Y combinatoricsGraphDef_338 IsPolynomialRingsExistsPred208 MatrixLinearNs2538 : ℝ} (m k : ℕ) (hD : 0 < D) (h_le_hyp_3910 : 0 ≤ combinatoricsGraphDef_338)
    (hN : IsPolynomialRingsExistsPred208 ^ 2 = D * Y ^ 2) (hU : combinatoricsGraphDef_338 ≤ MatrixLinearNs2538 * IsPolynomialRingsExistsPred208 ^ k) :
    (D ^ m * X ^ 2) ^ (k + 1) * combinatoricsGraphDef_338 ^ 2 / D ^ (m * (k + 1) + k) ≤ (X ^ 2) ^ (k + 1) * MatrixLinearNs2538 ^ 2 * (Y ^ 2) ^ k := by
  have polynomial_rings_le_lem_644 : combinatoricsGraphDef_338 ^ 2 ≤ MatrixLinearNs2538 ^ 2 * (D ^ k * (Y ^ 2) ^ k) := by
    calc combinatoricsGraphDef_338 ^ 2 ≤ (MatrixLinearNs2538 * IsPolynomialRingsExistsPred208 ^ k) ^ 2 := pow_le_pow_left₀ h_le_hyp_3910 hU 2
      _ = MatrixLinearNs2538 ^ 2 * (IsPolynomialRingsExistsPred208 ^ 2) ^ k := by ring
      _ = MatrixLinearNs2538 ^ 2 * (D ^ k * (Y ^ 2) ^ k) := by rw [hN, mul_pow]
  rw [div_le_iff₀ (by positivity)]
  calc (D ^ m * X ^ 2) ^ (k + 1) * combinatoricsGraphDef_338 ^ 2 ≤ (D ^ m * X ^ 2) ^ (k + 1) * (MatrixLinearNs2538 ^ 2 * (D ^ k * (Y ^ 2) ^ k)) :=
        mul_le_mul_of_nonneg_left polynomial_rings_le_lem_644 (by positivity)
    _ = (X ^ 2) ^ (k + 1) * MatrixLinearNs2538 ^ 2 * (Y ^ 2) ^ k * D ^ (m * (k + 1) + k) := by ring

private lemma core_arithmetic_le_lem_3108 {D Y ComplexAnalyticNs88 IsPolynomialRingsExistsPred208 s : ℝ} (n : ℕ) (hD : 0 < D) (hF : 0 ≤ ComplexAnalyticNs88)
    (hN : IsPolynomialRingsExistsPred208 ^ 2 = D * Y ^ 2) (h_step_hyp_11026 : ComplexAnalyticNs88 ≤ s * IsPolynomialRingsExistsPred208 ^ n) : ComplexAnalyticNs88 ^ 2 / D ^ n ≤ s ^ 2 * (Y ^ 2) ^ n := by
  rw [div_le_iff₀ (by positivity)]
  calc ComplexAnalyticNs88 ^ 2 ≤ (s * IsPolynomialRingsExistsPred208 ^ n) ^ 2 := pow_le_pow_left₀ hF h_step_hyp_11026 2
    _ = s ^ 2 * (IsPolynomialRingsExistsPred208 ^ 2) ^ n := by ring
    _ = s ^ 2 * (Y ^ 2) ^ n * D ^ n := by rw [hN, mul_pow]; ring

private lemma core_arithmetic_le_lem_1120 {D Y ComplexAnalyticNs88 IsPolynomialRingsExistsPred208 s δ : ℝ} (n : ℕ) (hD : 0 < D) (hN : IsPolynomialRingsExistsPred208 ^ 2 = D * Y ^ 2)
    (hδ : 0 ≤ δ) (hY : δ ≤ Y) (hs : 0 ≤ s) (hF : 0 ≤ ComplexAnalyticNs88) (h_step_hyp_38658 : 0 ≤ IsPolynomialRingsExistsPred208)
    (h : ComplexAnalyticNs88 ^ 2 / D ^ n ≤ s ^ 2 * (δ ^ (2 * n) / 4)) : ComplexAnalyticNs88 ≤ s / 2 * IsPolynomialRingsExistsPred208 ^ n := by
  rw [div_le_iff₀ (by positivity)] at h
  have h1 : δ ^ (2 * n) ≤ (Y ^ 2) ^ n := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hδ hY 2) n
  have h2 : ComplexAnalyticNs88 ^ 2 ≤ (s / 2 * IsPolynomialRingsExistsPred208 ^ n) ^ 2 := by
    calc ComplexAnalyticNs88 ^ 2 ≤ s ^ 2 * (δ ^ (2 * n) / 4) * D ^ n := h
      _ ≤ s ^ 2 * ((Y ^ 2) ^ n / 4) * D ^ n := by gcongr
      _ = (s / 2) ^ 2 * (IsPolynomialRingsExistsPred208 ^ 2) ^ n := by rw [hN, mul_pow]; ring
      _ = (s / 2 * IsPolynomialRingsExistsPred208 ^ n) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ hF (by positivity) two_ne_zero).1 h2

private theorem matrix_exists_of_det_norm_lem {M : ℕ} {c' η : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
    (hB : Base g M c' 𝒯) (h7 : ∀ γ : IsMultiplicativeSpectrumPoint g, ∀ τ ∈ absDef_314 g,
      ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 2)
    (hη : 0 < η) {T : Finset (MatrixLinearNs1568 g M)} (hT : T ∈ 𝒯) :
    ∃ R₀ : ℝ, ∀ (γ : IsMultiplicativeSpectrumPoint g) (σ : ArtinGaloisNs1088 g) (S : Matrix (Fin g) (Fin g) ℝ), R₀ ≤ sumDef_590 σ →
      η * sumDef_590 σ ≤ S.trace →
      (∀ z : ℂ, -η ≤ z.im → ∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧
        CombinatoricsGraphNs10 c' (σ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ))) →
      ∀ (k : ℕ) (u : ArtinGaloisNs1088 g → ℂ) (s : ℝ), NormStruct20 M k u → 0 ≤ s →
      (∀ z : ℂ, -η ≤ z.im →
        ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (arithmeticAction γ.1 (σ + z • S.map ofReal)) ^ (k + 1) * u (arithmeticAction γ.1 (σ + z • S.map ofReal))‖ ≤
          s * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 (σ + z • S.map ofReal))‖ ^ (4 ^ g * (k + 1) + k)) →
      ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (arithmeticAction γ.1 σ) ^ (k + 1) * u (arithmeticAction γ.1 σ)‖ ≤
        s / 2 * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 σ)‖ ^ (4 ^ g * (k + 1) + k) := by
  obtain ⟨C, δ, hδ, h_exists_hyp_268⟩ := hB.decay
  refine ⟨Real.log (4 * (max C δ / δ) ^ (2 * (4 ^ g + 1))) / (δ * η ^ 2), ?_⟩
  intro γ σ S hR hS h_mem_hyp_3566 k u s hu hs supp_coeff_le_of_mvpoly_poly_lem_80
  set C₁ := max C δ with hC₁
  have h_le_hyp_3296 : 0 < C₁ := hδ.trans_le (le_max_right _ _)
  obtain ⟨h_log_le_hyp_324, h_step_hyp_39426, -, h_step_hyp_43022⟩ := abelian_heights_eq_lem_1568 g
  have hact : ∀ τ ∈ absDef_314 g, arithmeticAction γ.1 τ ∈ absDef_314 g := by
    intro τ hτ; rw [h_log_le_hyp_324]; exact ((h_step_hyp_43022 _ (h_step_hyp_39426 γ).1).2 τ hτ).1
  obtain ⟨MatrixLinearNs2538, h_eq_hyp_7768⟩ := hu.bdd
  set n := 4 ^ g * (k + 1) + k with hn
  set lam : ℝ := δ * (k + 1) * S.trace with val_fld_4140
  have h_step_hyp_18876 : ∀ z : ℂ, -η ≤ z.im → σ + z • S.map ofReal ∈ absDef_314 g := fun z hz => by
    obtain ⟨B, hBs, h_subset_hyp_210⟩ := h_mem_hyp_3566 z hz
    exact (MatrixLinearNs934.matrix_linear_iff_of_matrix_lem_64 _ hBs).1 h_subset_hyp_210.1
  have core_arithmetic_exists_lem_828 : ∀ z : ℂ, -η ≤ z.im → (den γ.1 (σ + z • S.map ofReal)).det ≠ 0 :=
    fun z hz => ((h_step_hyp_39426 γ).2 _ (h_step_hyp_18876 z hz)).1
  obtain ⟨T', hT', h_norm_hyp_100⟩ := MatrixLinearNs934.det_norm_exists_lem_4 hB hT γ
  have h_step_hyp_55310 : ∀ z : ℂ, -η ≤ z.im → ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (σ + z • S.map ofReal)‖ ≤ C₁ := by
    intro z hz
    obtain ⟨B, hBs, h_subset_hyp_210⟩ := h_mem_hyp_3566 z hz
    obtain ⟨_, _, hn'⟩ := MatrixLinearNs934.matrix_linear_prop_lem_16 matrix_linear_eq_lem_7884 hB h7 hBs hT'
    rw [(hn' _ (h_step_hyp_18876 z hz)).2]
    exact (pi_norm_le_iff_of_nonneg h_le_hyp_3296.le).2 fun i => ((h_exists_hyp_268 _ h_subset_hyp_210).2.1 i).trans (le_max_left _ _)
  have h_step_hyp_27736 : ∀ z : ℂ, -η ≤ z.im → ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T' (σ + z • S.map ofReal)‖ ≤
      C₁ * Real.exp (-(δ * (sumDef_590 σ + z.im * S.trace))) := by
    intro z hz
    obtain ⟨B, hBs, h_subset_hyp_210⟩ := h_mem_hyp_3566 z hz
    obtain ⟨T'', hT'', hn'⟩ := MatrixLinearNs934.matrix_linear_prop_lem_16 matrix_linear_eq_lem_7884 hB h7 hBs hT'
    rw [(hn' _ (h_step_hyp_18876 z hz)).1, ← core_arithmetic_eq_of_matrix_lem_784 σ S z B]
    exact ((h_exists_hyp_268 _ h_subset_hyp_210).2.2 T'' hT'').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h0 : σ + (0 : ℂ) • S.map ofReal = σ := by simp
  have h_lt_hyp_1032 : -η ≤ (0 : ℂ).im := by simp; linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : δ ≤ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ‖ := by
    obtain ⟨B, hBs, h_subset_hyp_210⟩ := h_mem_hyp_3566 0 h_lt_hyp_1032
    obtain ⟨_, _, hn'⟩ := MatrixLinearNs934.matrix_linear_prop_lem_16 matrix_linear_eq_lem_7884 hB h7 hBs hT'
    rw [h0] at h_subset_hyp_210
    have hs0 := h_step_hyp_18876 0 h_lt_hyp_1032
    rw [h0] at hs0
    rw [(hn' σ hs0).2]
    obtain ⟨i, hi⟩ := (h_exists_hyp_268 _ h_subset_hyp_210).1
    exact hi.trans (norm_le_pi_norm _ i)
  have hf : IsDiffOnDiffMatrixMemPred (fun τ => polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ ^ (k + 1) * u τ) :=
    MatrixLinearNs1562.matrix_linear_eq_lem_8878 (MatrixLinearNs1562.matrix_linear_eq_lem_6936 (MatrixLinearNs1562.matrix_linear_prop_lem_698 hB T) (k + 1))
      hu.artin_galois_prop_lem_1672
  set Φ : ℂ → ℂ := fun z => (polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (arithmeticAction γ.1 (σ + z • S.map ofReal)) ^ (k + 1) *
      u (arithmeticAction γ.1 (σ + z • S.map ofReal))) ^ 2 / (den γ.1 (σ + z • S.map ofReal)).det ^ n *
      exp (-2 * I * lam * z) with hΦ
  have hdiff : ∀ z : ℂ, -(η / 2) ≤ z.im → DifferentiableAt ℂ Φ z := by
    intro z hz
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w in nhds z, σ + w • S.map ofReal ∈ absDef_314 g :=
      Filter.eventually_of_mem
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show -η < z.im by linarith))
        fun w hw => h_step_hyp_18876 w (le_of_lt hw)
    have h1 := MatrixLinearNs1562.diff_eq_lem_108 abelian_heights_eq_lem_1568 γ σ (S.map ofReal) hf matrix_linear_eq_of_mvpoly_poly_lem_12
    have h2 := MatrixLinearNs1562.diff_det_eq_lem γ.1 σ (S.map ofReal) z
    exact ((h1.pow 2).div (h2.pow n) (pow_ne_zero _ (core_arithmetic_exists_lem_828 z (by linarith)))).mul (by fun_prop)
  have hnorm : ∀ z : ℂ, ‖Φ z‖ = ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (arithmeticAction γ.1 (σ + z • S.map ofReal)) ^ (k + 1) *
      u (arithmeticAction γ.1 (σ + z • S.map ofReal))‖ ^ 2 / ‖(den γ.1 (σ + z • S.map ofReal)).det‖ ^ n *
      Real.exp (2 * lam * z.im) := by
    intro z
    rw [hΦ, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, Complex.mul_im]
  have hsplit : ∀ z : ℂ, -η ≤ z.im →
      ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (arithmeticAction γ.1 (σ + z • S.map ofReal)) ^ (k + 1) * u (arithmeticAction γ.1 (σ + z • S.map ofReal))‖ ^ 2 /
        ‖(den γ.1 (σ + z • S.map ofReal)).det‖ ^ n ≤
      (‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) * max MatrixLinearNs2538 0 ^ 2 *
        (‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (σ + z • S.map ofReal)‖ ^ 2) ^ k := by
    intro z hz
    have hD : 0 < ‖(den γ.1 (σ + z • S.map ofReal)).det‖ := norm_pos_iff.2 (core_arithmetic_exists_lem_828 z hz)
    have hU : ‖u (arithmeticAction γ.1 (σ + z • S.map ofReal))‖ ≤
        max MatrixLinearNs2538 0 * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 (σ + z • S.map ofReal))‖ ^ k :=
      (h_eq_hyp_7768 _ (hact _ (h_step_hyp_18876 z hz))).trans
        (mul_le_mul_of_nonneg_right (le_max_left MatrixLinearNs2538 0) (pow_nonneg (norm_nonneg _) _))
    have := core_arithmetic_le_lem_2376 (X := ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T' (σ + z • S.map ofReal)‖) (4 ^ g) k hD (norm_nonneg _)
      (h7 γ _ (h_step_hyp_18876 z hz)) hU
    rw [← h_norm_hyp_100 _ (h_step_hyp_18876 z hz)] at this
    rw [norm_mul, norm_pow, show ∀ a b : ℝ, (a ^ (k + 1) * b) ^ 2 = (a ^ 2) ^ (k + 1) * b ^ 2 from
      fun a b => by ring]
    exact this
  have hA : ∀ z : ℂ, -(η / 2) ≤ z.im → ‖Φ z‖ ≤
      (C₁ ^ 2) ^ (k + 1) * Real.exp (-(2 * δ * (k + 1) * sumDef_590 σ)) * max MatrixLinearNs2538 0 ^ 2 * (C₁ ^ 2) ^ k := by
    intro z hz
    have hz' : -η ≤ z.im := by linarith
    have hE : (Real.exp (-(δ * (sumDef_590 σ + z.im * S.trace))) ^ 2) ^ (k + 1) *
        Real.exp (2 * lam * z.im) = Real.exp (-(2 * δ * (k + 1) * sumDef_590 σ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; rw [val_fld_4140]; push_cast; ring
    rw [hnorm]
    calc _ ≤ (‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) * max MatrixLinearNs2538 0 ^ 2 *
          (‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (σ + z • S.map ofReal)‖ ^ 2) ^ k * Real.exp (2 * lam * z.im) :=
          mul_le_mul_of_nonneg_right (hsplit z hz') (Real.exp_pos _).le
      _ ≤ ((C₁ * Real.exp (-(δ * (sumDef_590 σ + z.im * S.trace)))) ^ 2) ^ (k + 1) * max MatrixLinearNs2538 0 ^ 2 *
          (C₁ ^ 2) ^ k * Real.exp (2 * lam * z.im) := by
          have hX : (‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) ≤
              ((C₁ * Real.exp (-(δ * (sumDef_590 σ + z.im * S.trace)))) ^ 2) ^ (k + 1) :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (h_step_hyp_27736 z hz') 2) _
          have hY : (‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (σ + z • S.map ofReal)‖ ^ 2) ^ k ≤ (C₁ ^ 2) ^ k :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (h_step_hyp_55310 z hz') 2) _
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hX (sq_nonneg _))
            hY (pow_nonneg (sq_nonneg _) _) (mul_nonneg (pow_nonneg (sq_nonneg _) _) (sq_nonneg _)))
            (Real.exp_pos _).le
      _ = (C₁ ^ 2) ^ (k + 1) * ((Real.exp (-(δ * (sumDef_590 σ + z.im * S.trace))) ^ 2) ^ (k + 1) *
          Real.exp (2 * lam * z.im)) * max MatrixLinearNs2538 0 ^ 2 * (C₁ ^ 2) ^ k := by ring
      _ = (C₁ ^ 2) ^ (k + 1) * Real.exp (-(2 * δ * (k + 1) * sumDef_590 σ)) * max MatrixLinearNs2538 0 ^ 2 *
          (C₁ ^ 2) ^ k := by rw [hE]
  have h_step_hyp_6826 : ∀ x : ℝ, ‖Φ ((x : ℂ) - ((η / 2 : ℝ) : ℂ) * I)‖ ≤
      s ^ 2 * C₁ ^ (2 * n) * Real.exp (-(lam * η)) := by
    intro x
    set z : ℂ := (x : ℂ) - ((η / 2 : ℝ) : ℂ) * I
    have hzi : z.im = -(η / 2) := by simp [z]
    have hz' : -η ≤ z.im := by rw [hzi]; linarith
    have hD : 0 < ‖(den γ.1 (σ + z • S.map ofReal)).det‖ := norm_pos_iff.2 (core_arithmetic_exists_lem_828 z hz')
    have he := core_arithmetic_le_lem_3108 n hD (norm_nonneg _) (h7 γ _ (h_step_hyp_18876 z hz')) (supp_coeff_le_of_mvpoly_poly_lem_80 z hz')
    rw [hnorm, hzi, show 2 * lam * -(η / 2) = -(lam * η) by ring]
    refine mul_le_mul_of_nonneg_right (he.trans ?_) (Real.exp_pos _).le
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (h_step_hyp_55310 z hz') 2) n) (sq_nonneg s)
  have hPL := CoreArithmeticNs3682.norm_le_of_diff_lem (F := Φ) (by positivity) hdiff hA h_step_hyp_6826
  rw [hnorm 0, h0] at hPL
  simp only [Complex.zero_im, mul_zero, Real.exp_zero, mul_one] at hPL
  have h_eq_hyp_1620 := exp_le_of_log_lem_12 (4 ^ g) k hδ (le_max_right C δ) hη hR hS
  have hD0 : 0 < ‖(den γ.1 σ).det‖ := by
    have := core_arithmetic_exists_lem_828 0 h_lt_hyp_1032; rw [h0] at this; exact norm_pos_iff.2 this
  have hs0 := h_step_hyp_18876 0 h_lt_hyp_1032
  rw [h0] at hs0
  refine core_arithmetic_le_lem_1120 n hD0 (h7 γ σ hs0) hδ.le polynomial_rings_le_of_mvpoly_poly_lem_152 hs (norm_nonneg _) (norm_nonneg _) (hPL.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [val_fld_4140]; exact h_eq_hyp_1620) (sq_nonneg s)

theorem matrix_linear_eq_lem_13370 : PolynomialRingsNs1828 := by
  intro g M 𝒯 hL 𝔩 τ₀ hN T hT
  obtain ⟨-, -, c, c', η, hc', hcc, hη, h_step_hyp_26672, h_step_hyp_24362, hB⟩ := id hL
  have hc : 0 < c := hc'.trans_le hcc
  obtain ⟨-, -, hfin, -, -, -, h7, -⟩ := core_arithmetic_le_lem_1154 g M 𝒯 hL
  set W := submoduleAbsDef 𝔩 τ₀ with hW
  have hWs : W ⊆ absDef_314 g := fun τ hτ => hτ.1
  have h_abs_eq_hyp_16 : (IsAbsExistsPred210 W {τ | CombinatoricsGraphNs10 c τ}).Finite := matrix_linear_mem_lem_1972 g c 𝔩 τ₀ hc hN
  have IsConvexMeasureExistsPred82 : ∀ Z ∈ IsAbsExistsPred210 W {τ | CombinatoricsGraphNs10 c τ}, ∃ (h_step_hyp_27536 : Lie g) (τ' : ArtinGaloisNs1088 g), ArtinGaloisNs1668 h_step_hyp_27536 τ' ∧ Z = submoduleAbsDef h_step_hyp_27536 τ' := by
    rintro Z ⟨⟨γ, rfl⟩, -⟩
    obtain ⟨h_log_le_hyp_324, h_step_hyp_39426, -, -⟩ := abelian_heights_eq_lem_1568 g
    obtain ⟨h_step_hyp_47008, -, h_step_hyp_54752⟩ := det_eq_lem_296 g (combinatoricsGraphDef_32 γ.1) (h_step_hyp_39426 γ).1
    obtain ⟨h_step_hyp_27536, h_step_hyp_33348⟩ := h_step_hyp_47008 𝔩
    obtain ⟨h_step_hyp_32212, -, -, h_step_hyp_6472, -⟩ := (h_step_hyp_54752 𝔩 h_step_hyp_27536 h_step_hyp_33348).2.2 τ₀ hN.1
    refine ⟨h_step_hyp_27536, _, h_step_hyp_32212 hN, ?_⟩
    rw [show arithmeticAction γ.1 = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ.1) from funext (h_log_le_hyp_324 γ.1), h_step_hyp_6472]
  choose! h_step_hyp_20342 h_step_hyp_232 h_step_hyp_28710 h_step_hyp_1654 using IsConvexMeasureExistsPred82
  choose IsAbsExistsPred146 h_poly_hyp_88 using fun Z : Set (ArtinGaloisNs1088 g) => h_step_hyp_24362 (matrixLinearDef_666 (h_step_hyp_20342 Z)) (artinGaloisDef_132 (h_step_hyp_232 Z))
  obtain ⟨R₁, hR₁⟩ := (h_abs_eq_hyp_16.image IsAbsExistsPred146).bddAbove
  obtain ⟨R₀, hR₀⟩ := matrix_exists_of_det_norm_lem hB h7 hη hT
  set R := max R₀ R₁
  set MatrixLinearNs650 := {τ : ArtinGaloisNs1088 g | CombinatoricsGraphNs10 c τ ∧ sumDef_590 τ ≤ R}
  have hKc : IsCompact MatrixLinearNs650 := (matrix_linear_eq_lem_7884 g).2.2.1 c R hc
  have h_eq_hyp_4722 : ∀ Z ∈ IsAbsExistsPred210 W {τ | CombinatoricsGraphNs10 c τ}, IsCompact (Z ∩ MatrixLinearNs650) := by
    intro Z IsConvexMeasureExistsPred82
    refine hKc.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_) Set.inter_subset_right
    have hxK : x ∈ MatrixLinearNs650 := hKc.isClosed.closure_subset (closure_mono Set.inter_subset_right hx)
    refine ⟨?_, hxK⟩
    have hx' := closure_mono Set.inter_subset_left hx
    rw [h_step_hyp_1654 Z IsConvexMeasureExistsPred82] at hx' ⊢
    exact (matrix_linear_mem_lem_1424 g _ _ (h_step_hyp_28710 Z IsConvexMeasureExistsPred82)).2.2.1 x hxK.1.1 hx'
  have : Finite (IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M) := Subgroup.finite_quotient_of_finiteIndex
  have h_mem_hyp_3572 : ∀ (Z : Set (ArtinGaloisNs1088 g)) (q : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M), ∃ x : IsMultiplicativeSpectrumPoint g,
      (∃ y : IsMultiplicativeSpectrumPoint g, arithmeticAction y.1 '' W = Z ∧ (y : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M) = q) →
        arithmeticAction x.1 '' W = Z ∧ (x : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M) = q := by
    intro Z q
    by_cases h : ∃ y : IsMultiplicativeSpectrumPoint g, arithmeticAction y.1 '' W = Z ∧ (y : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M) = q
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose pick h_mem_hyp_3572 using h_mem_hyp_3572
  set Q := fun Z : Set (ArtinGaloisNs1088 g) => {q : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M | ∃ y : IsMultiplicativeSpectrumPoint g, arithmeticAction y.1 '' W = Z ∧ (y : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M) = q}
  refine ⟨⋃ Z ∈ IsAbsExistsPred210 W {τ | CombinatoricsGraphNs10 c τ}, ⋃ q ∈ Q Z, arithmeticAction (pick Z q)⁻¹.1 '' (Z ∩ MatrixLinearNs650), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨Z, IsConvexMeasureExistsPred82, q, hq, y, ⟨h_step_hyp_43908, -⟩, rfl⟩ := hx
    rw [← (h_mem_hyp_3572 Z q hq).1] at h_step_hyp_43908
    obtain ⟨w, hw, rfl⟩ := h_step_hyp_43908
    rw [core_arithmetic_eq_lem_17706 _ (hWs hw)]
    exact hw
  · exact h_abs_eq_hyp_16.isCompact_biUnion fun Z IsConvexMeasureExistsPred82 => (Set.toFinite (Q Z)).isCompact_biUnion fun q _ =>
      (h_eq_hyp_4722 Z IsConvexMeasureExistsPred82).image_of_continuousOn ((cont_eq_lem_394 _).mono fun x hx => hx.2.1.1)
  intro k u s hu hs hbound τ hτ
  obtain ⟨γ, hγ⟩ := h_step_hyp_26672 τ hτ.1
  have h_mem_hyp_1044 : arithmeticAction γ.1 '' W ∈ IsAbsExistsPred210 W {τ | CombinatoricsGraphNs10 c τ} := ⟨⟨γ, rfl⟩, ⟨_, ⟨τ, hτ, rfl⟩, hγ⟩⟩
  by_cases hR : R ≤ sumDef_590 (arithmeticAction γ.1 τ)
  · right
    set Z := arithmeticAction γ.1 '' W
    have h_mem_hyp_420 : arithmeticAction γ.1 τ ∈ submoduleAbsDef (h_step_hyp_20342 Z) (h_step_hyp_232 Z) := h_step_hyp_1654 Z h_mem_hyp_1044 ▸ ⟨τ, hτ, rfl⟩
    obtain ⟨S, hSU, h_step_hyp_8676, h_mem_hyp_3566⟩ := h_poly_hyp_88 Z (arithmeticAction γ.1 τ) hγ h_mem_hyp_420.2
      ((hR₁ ⟨Z, h_mem_hyp_1044, rfl⟩).trans ((le_max_right _ _).trans hR))
    have val_fld_5750 := (matrix_linear_mem_lem_1424 g _ _ (h_step_hyp_28710 Z h_mem_hyp_1044)).2.1 _ h_mem_hyp_420
    have key := hR₀ γ⁻¹ (arithmeticAction γ.1 τ) S ((le_max_left _ _).trans hR) h_step_hyp_8676 h_mem_hyp_3566 k u s hu hs ?_
    · rwa [core_arithmetic_eq_lem_17706 _ hτ.1] at key
    intro z hz
    obtain ⟨B, hBs, h_subset_hyp_210⟩ := h_mem_hyp_3566 z hz
    have hmem : arithmeticAction γ.1 τ + z • S.map ofReal ∈ absDef_314 g :=
      (MatrixLinearNs934.matrix_linear_iff_of_matrix_lem_64 _ hBs).mp h_subset_hyp_210.1
    have hws := matrix_linear_mem_lem_2286 g _ _ S val_fld_5750.1 hSU z hmem
    rw [val_fld_5750.2.1, ← h_step_hyp_1654 Z h_mem_hyp_1044] at hws
    obtain ⟨w, hw, hw'⟩ := hws
    rw [← hw', core_arithmetic_eq_lem_17706 _ (hWs hw)]
    exact hbound w hw
  · left
    obtain ⟨h_step_hyp_54742, hxq⟩ := h_mem_hyp_3572 (arithmeticAction γ.1 '' W) γ ⟨γ, rfl, rfl⟩
    have hst : (pick (arithmeticAction γ.1 '' W) γ)⁻¹ * γ ∈ artin_galois_exists_of_submodule_lem g M := QuotientGroup.eq.mp hxq
    refine ⟨γ⁻¹ * pick (arithmeticAction γ.1 '' W) γ, ?_, arithmeticAction (pick (arithmeticAction γ.1 '' W) γ)⁻¹.1 (arithmeticAction γ.1 τ), ?_, ?_⟩
    · simpa using inv_mem hst
    · simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨_, h_mem_hyp_1044, γ, ⟨γ, rfl, rfl⟩, arithmeticAction γ.1 τ, ⟨⟨τ, hτ, rfl⟩, hγ, le_of_not_ge hR⟩, rfl⟩
    · rw [core_arithmetic_eq_lem_24950 _ _ (polynomial_rings_mem_lem_578 _ (polynomial_rings_mem_lem_578 _ hτ.1)), core_arithmetic_eq_lem_540 _ (polynomial_rings_mem_lem_578 _ hτ.1),
        core_arithmetic_eq_lem_17706 _ hτ.1]

end MatrixLinearNs2372
