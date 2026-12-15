import Mathlib
import Proofs.MatrixLinear.CombinatoricsGraphNs744DiffOnDiff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.A.CombinatoricsGraphNs744

open Complex Metric

theorem combinatorics_graph_prop_of_diff_on_diff_lem_2 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (K : ℕ) (K0 : ℝ) (hK0 : 1 ≤ K0)
    (hS : ∀ c : Fin N → ℂ,
      ((∀ l ≤ K, artinGaloisDef_152 l (fun q => ∑ j, c j * g j q) 0 = 0) →
          ∀ q ∈ ball (0 : ℂ) 1, ∑ j, c j * g j q = 0) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ l ≤ K, ‖artinGaloisDef_152 l (fun q => ∑ j, c j * g j q) 0‖ ≤ M) →
        ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
          ‖(∑ j, c j * g j q) -
              ∑ k ∈ Finset.range (K + 1), artinGaloisDef_152 k (fun q => ∑ j, c j * g j q) 0 * q ^ k‖ ≤
            2 * (K0 * M) * (2 * ‖q‖) ^ (K + 1))
    (μ1 : ℕ) (h_mem_hyp_2270 : ℝ)
    (hB : ∀ v : Fin ((δ + 1) * (K + 1)) → ℂ, ∀ ζ ∈ ({0} : Set ℂ),
      (v ≠ 0 → IsDiffOnDiffNormExistsPred μ1 h_mem_hyp_2270 (1 / 4) (fun u => ∑ j, v j * matrixMatrixDef_114 δ K j u) ζ) ∧
        ∃ l ≤ μ1, ‖v‖ ≤ h_mem_hyp_2270 * ‖artinGaloisDef_152 l (fun u => ∑ j, v j * matrixMatrixDef_114 δ K j u) ζ‖)
    (w : Fin (δ + 1) → Fin N → ℂ) (hw : ∃ u ∈ MatrixLinearNs4, sumDef_542 g w u ≠ 0)
    (ζ : ℂ) (hζ : 3 / 4 ≤ ζ.im)
    (polynomial_rings_eq_lem_774 : Real.exp 2 * ‖complexAnalyticDef_42 ζ‖ ≤ 1 / 4)
    (norm_le_lem_540 : (δ + 1) * (2 * K0 * (2 * Real.exp 2) ^ (K + 1)) * ‖complexAnalyticDef_42 ζ‖ * |h_mem_hyp_2270| * 4 ^ μ1 ≤ 1 / 2) :
    IsDiffOnDiffNormExistsPred μ1 (2 * h_mem_hyp_2270 + 1) (1 / 4) (sumDef_542 g w) ζ := by
  obtain ⟨w', hw'⟩ := matrix_linear_prop_of_sum_lem_100 g w ζ
  set q0 := complexAnalyticDef_42 ζ with polynomial_rings_eq_lem_1442
  set Q := Real.exp 2 with hQ
  set C1 : ℝ := (δ + 1) * (2 * K0 * (2 * Q) ^ (K + 1)) with val_fld_5610
  have h_ne_zero_hyp_1410 : q0 ≠ 0 := Complex.exp_ne_zero _
  have h_norm_lt_hyp_98 : 0 < ‖q0‖ := norm_pos_iff.2 h_ne_zero_hyp_1410
  have h_step_hyp_9322 : 1 ≤ Q := Real.one_le_exp (by norm_num)
  have h_norm_le_hyp_142 : ‖q0‖ ≤ 1 := by nlinarith
  have h_le_hyp_7288 : 0 ≤ K0 := by linarith
  have h_le_hyp_5040 : 0 ≤ C1 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two h_le_hyp_7288)
    (by positivity))
  set x' : Fin ((δ + 1) * (K + 1)) → ℂ := fun i =>
    artinGaloisDef_152 ((finProdFinEquiv.symm i).2 : ℕ) (coreArithmeticDef_2214 g w' (finProdFinEquiv.symm i).1) 0 with hx'
  set x : Fin ((δ + 1) * (K + 1)) → ℂ := fun i => x' i * q0 ^ ((finProdFinEquiv.symm i).2 : ℕ)
    with hx
  set H : ℂ → ℂ := fun v => sumDef_542 g w (ζ + v) with hH
  set E : ℂ → ℂ := fun v => ∑ i, x i * matrixMatrixDef_114 δ K i v with hE
  set M := ‖x'‖ with hM
  have h_step_hyp_480 : M * ‖q0‖ ^ K ≤ ‖x‖ := by
    have hp : 0 < ‖q0‖ ^ K := pow_pos h_norm_lt_hyp_98 K
    have h : M ≤ ‖x‖ / ‖q0‖ ^ K := by
      refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hp.le)).2 (fun i => ?_)
      rw [le_div_iff₀ hp]
      calc ‖x' i‖ * ‖q0‖ ^ K ≤ ‖x' i‖ * ‖q0‖ ^ ((finProdFinEquiv.symm i).2 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) h_norm_le_hyp_142
              (Fin.is_le _)) (norm_nonneg _)
        _ = ‖x i‖ := by simp only [x, norm_mul, norm_pow]
        _ ≤ ‖x‖ := norm_le_pi_norm x i
    rwa [le_div_iff₀ hp] at h
  have h_step_hyp_40776 : ∀ j : Fin (δ + 1), ∀ l ≤ K, ‖artinGaloisDef_152 l (fun q => ∑ k, w' j k * g k q) 0‖ ≤ M := by
    intro j l hl
    have h := norm_le_pi_norm x' (finProdFinEquiv (j, ⟨l, by omega⟩))
    simp only [x', Equiv.symm_apply_apply] at h
    exact h
  have h_step_hyp_18298 : x ≠ 0 := by
    intro hx0
    obtain ⟨u, hu, hfu⟩ := hw
    apply hfu
    have h_step_hyp_25648 : ∀ j, ∀ q ∈ ball (0 : ℂ) 1, ∑ k, w' j k * g k q = 0 := by
      intro j
      refine (hS (w' j)).1 (fun l hl => ?_)
      have h := congrFun hx0 (finProdFinEquiv (j, ⟨l, by omega⟩))
      simp only [x, x', Pi.zero_apply, Equiv.symm_apply_apply] at h
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ h_ne_zero_hyp_1410)
    have hu2 : ζ + (u - ζ) = u := by ring
    have h := hw' (u - ζ)
    rw [hu2] at h
    rw [h]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hmem : q0 * complexAnalyticDef_42 (u - ζ) ∈ ball (0 : ℂ) 1 := by
      rw [polynomial_rings_eq_lem_1442, ← tensor_liouville_eq_lem_242, hu2]
      exact core_arithmetic_lt_lem_606 hu
    simp only [coreArithmeticDef_2214]
    rw [h_step_hyp_25648 j _ hmem, mul_zero]
  obtain ⟨h_step_hyp_1568, sqrtNormIntegralDef, polynomial_rings_mem_of_mvpoly_poly_lem_170, hxb⟩ := hB x 0 rfl
  obtain ⟨h_le_hyp_2576, -, l1, val_fld_1682, -, h_log_le_hyp_634⟩ := h_step_hyp_1568 h_step_hyp_18298
  have h_step_hyp_52890 : DifferentiableOn ℂ H (ball 0 (1 / 2)) :=
    (diff_on_diff_prop_lem_26 g hg w).comp (s := ball 0 (1 / 2)) (f := fun v => ζ + v) (by fun_prop)
      (fun v core_arithmetic_eq_lem_15176 => norm_lt_lem_14 hζ core_arithmetic_eq_lem_15176)
  have h_tot_deg_le_hyp_34 : Differentiable ℂ E := by
    simp only [E, matrixMatrixDef_114, complexAnalyticDef_42]
    fun_prop
  have hT : ∀ t ∈ closedBall (0 : ℂ) (1 / 4), ‖H t - E t‖ ≤ C1 * ‖q0‖ * ‖x‖ := by
    intro t ht
    have ht' : ‖t‖ ≤ 1 / 4 := by simpa using ht
    have hee : ‖complexAnalyticDef_42 t‖ ≤ Q := by
      rw [PolynomialRingsNs360.exp_norm_eq_lem_42]
      apply Real.exp_le_exp.2
      have h1 := abs_le.1 (Complex.abs_im_le_norm t)
      have hpi := Real.pi_pos
      have h_eq_hyp_8776 := Real.pi_le_four
      nlinarith
    have hq : ‖q0 * complexAnalyticDef_42 t‖ ≤ Q * ‖q0‖ := by
      rw [norm_mul]
      nlinarith [norm_nonneg q0, norm_nonneg (complexAnalyticDef_42 t)]
    have hq4 : ‖q0 * complexAnalyticDef_42 t‖ ≤ 1 / 4 := by linarith
    have h_step_hyp_35400 : E t = ∑ j : Fin (δ + 1), t ^ (j : ℕ) * ∑ k ∈ Finset.range (K + 1),
        artinGaloisDef_152 k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * complexAnalyticDef_42 t) ^ k := by
      simp only [E, matrix_linear_prop_of_sum_lem_74]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun k => artinGaloisDef_152 k (fun q => ∑ k', w' j k' * g k' q) 0 *
        (q0 * complexAnalyticDef_42 t) ^ k) (K + 1)]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [x, x', Equiv.symm_apply_apply, mul_pow]
      rw [show coreArithmeticDef_2214 g w' j = fun q => ∑ k', w' j k' * g k' q from rfl]
      ring
    have h_eq_hyp_7448 : H t = ∑ j : Fin (δ + 1), t ^ (j : ℕ) * ∑ k', w' j k' * g k' (q0 * complexAnalyticDef_42 t) := by
      simp only [H]
      rw [hw' t]
      rfl
    rw [h_eq_hyp_7448, h_step_hyp_35400, ← Finset.sum_sub_distrib]
    have hj : ∀ j : Fin (δ + 1), ‖t ^ (j : ℕ) * ∑ k', w' j k' * g k' (q0 * complexAnalyticDef_42 t) -
        t ^ (j : ℕ) * ∑ k ∈ Finset.range (K + 1),
          artinGaloisDef_152 k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * complexAnalyticDef_42 t) ^ k‖ ≤
        2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) := by
      intro j
      rw [← mul_sub, norm_mul, norm_pow]
      have h1 : ‖t‖ ^ (j : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      have hr := (hS (w' j)).2 M (norm_nonneg _) (h_step_hyp_40776 j) (q0 * complexAnalyticDef_42 t) hq4
      have hKM : 0 ≤ 2 * (K0 * M) := mul_nonneg zero_le_two (mul_nonneg h_le_hyp_7288 (norm_nonneg _))
      calc ‖t‖ ^ (j : ℕ) * ‖∑ k', w' j k' * g k' (q0 * complexAnalyticDef_42 t) - ∑ k ∈ Finset.range (K + 1),
            artinGaloisDef_152 k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * complexAnalyticDef_42 t) ^ k‖
          ≤ 1 * (2 * (K0 * M) * (2 * ‖q0 * complexAnalyticDef_42 t‖) ^ (K + 1)) :=
            mul_le_mul h1 hr (norm_nonneg _) zero_le_one
        _ ≤ 2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith) _) hKM
    calc _ ≤ ∑ j : Fin (δ + 1), 2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j _ => hj j))
      _ = C1 * ‖q0‖ * (M * ‖q0‖ ^ K) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, val_fld_5610]
          push_cast
          ring
      _ ≤ C1 * ‖q0‖ * ‖x‖ := mul_le_mul_of_nonneg_left h_step_hyp_480 (mul_nonneg h_le_hyp_5040 (norm_nonneg _))
  have h_step_hyp_26526 : DifferentiableOn ℂ (fun v => H v - E v) (ball 0 (1 / 2)) :=
    h_step_hyp_52890.sub h_tot_deg_le_hyp_34.differentiableOn
  have hsplit : ∀ l, artinGaloisDef_152 l H 0 = artinGaloisDef_152 l E 0 + artinGaloisDef_152 l (fun v => H v - E v) 0 := by
    intro l
    calc artinGaloisDef_152 l H 0 = artinGaloisDef_152 l (fun v => E v + (H v - E v)) 0 := by
          congr 1
          funext v
          ring
      _ = _ := matrix_linear_eq_of_diff_on_diff_lem_2 isOpen_ball (mem_ball_self (by norm_num)) h_tot_deg_le_hyp_34.differentiableOn h_step_hyp_26526 l
  set τ := C1 * ‖q0‖ * ‖x‖ with hτ
  have h_mem_hyp_1064 : ∀ l, ‖artinGaloisDef_152 l (fun v => H v - E v) 0‖ * (1 / 4) ^ l ≤ τ := by
    intro l
    refine PolynomialRingsNs360.A.complex_analytic_eq_lem_20 _ 0 (1 / 4) _ (by norm_num) ?_ hT l
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    exact h_step_hyp_26526.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨artin_galois_le_lem_820, hls, hmax⟩ := Finset.exists_max_image (Finset.range (μ1 + 1))
    (fun l => ‖artinGaloisDef_152 l H 0‖ * (1 / 4 : ℝ) ^ l) ⟨0, by simp⟩
  set m := ‖artinGaloisDef_152 artin_galois_le_lem_820 H 0‖ * (1 / 4 : ℝ) ^ artin_galois_le_lem_820 with hm
  have h_step_hyp_4898 : ∀ l ≤ μ1, ‖artinGaloisDef_152 l E 0‖ * (1 / 4 : ℝ) ^ l ≤ m + τ := by
    intro l hl
    have h1 : artinGaloisDef_152 l E 0 = artinGaloisDef_152 l H 0 - artinGaloisDef_152 l (fun v => H v - E v) 0 := by
      rw [hsplit l]
      ring
    rw [h1]
    have hp : 0 ≤ (1 / 4 : ℝ) ^ l := by positivity
    calc ‖artinGaloisDef_152 l H 0 - artinGaloisDef_152 l (fun v => H v - E v) 0‖ * (1 / 4) ^ l
        ≤ (‖artinGaloisDef_152 l H 0‖ + ‖artinGaloisDef_152 l (fun v => H v - E v) 0‖) * (1 / 4) ^ l :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) hp
      _ = ‖artinGaloisDef_152 l H 0‖ * (1 / 4) ^ l + ‖artinGaloisDef_152 l (fun v => H v - E v) 0‖ * (1 / 4) ^ l := by ring
      _ ≤ m + τ := add_le_add (hmax l (Finset.mem_range.2 (by omega))) (h_mem_hyp_1064 l)
  have hmt : 0 ≤ m + τ := le_trans (by positivity) (h_step_hyp_4898 0 (Nat.zero_le _))
  have hx2 : ‖x‖ ≤ h_mem_hyp_2270 * 4 ^ μ1 * (m + τ) := by
    have h4 : ‖artinGaloisDef_152 sqrtNormIntegralDef E 0‖ ≤ (m + τ) * 4 ^ μ1 := by
      have ha := h_step_hyp_4898 sqrtNormIntegralDef polynomial_rings_mem_of_mvpoly_poly_lem_170
      have deriv_coeff_nat_deg_le_lem_6 : (4 : ℝ) ^ sqrtNormIntegralDef ≤ 4 ^ μ1 := pow_le_pow_right₀ (by norm_num) polynomial_rings_mem_of_mvpoly_poly_lem_170
      calc ‖artinGaloisDef_152 sqrtNormIntegralDef E 0‖ = ‖artinGaloisDef_152 sqrtNormIntegralDef E 0‖ * (1 / 4 : ℝ) ^ sqrtNormIntegralDef * 4 ^ sqrtNormIntegralDef := by
            rw [mul_assoc, ← mul_pow]
            norm_num
        _ ≤ (m + τ) * 4 ^ sqrtNormIntegralDef := mul_le_mul_of_nonneg_right ha (by positivity)
        _ ≤ (m + τ) * 4 ^ μ1 := mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 hmt
    calc ‖x‖ ≤ h_mem_hyp_2270 * ‖artinGaloisDef_152 sqrtNormIntegralDef E 0‖ := hxb
      _ ≤ h_mem_hyp_2270 * ((m + τ) * 4 ^ μ1) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = h_mem_hyp_2270 * 4 ^ μ1 * (m + τ) := by ring
  have h_step_hyp_49116 : τ ≤ m := by
    have h1 : τ ≤ C1 * ‖q0‖ * (h_mem_hyp_2270 * 4 ^ μ1 * (m + τ)) :=
      mul_le_mul_of_nonneg_left hx2 (mul_nonneg h_le_hyp_5040 (norm_nonneg _))
    rw [abs_of_pos (by linarith : (0 : ℝ) < h_mem_hyp_2270)] at norm_le_lem_540
    have h3 : (C1 * ‖q0‖ * h_mem_hyp_2270 * 4 ^ μ1) * (m + τ) ≤ 1 / 2 * (m + τ) :=
      mul_le_mul_of_nonneg_right norm_le_lem_540 hmt
    have h2 : C1 * ‖q0‖ * (h_mem_hyp_2270 * 4 ^ μ1 * (m + τ)) = (C1 * ‖q0‖ * h_mem_hyp_2270 * 4 ^ μ1) * (m + τ) := by ring
    linarith
  have h_lt_hyp_344 : 0 < m := by
    by_contra hle
    have hle' : m ≤ 0 := not_lt.1 hle
    have hx0 : ‖x‖ ≤ 0 := le_trans hx2 (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith) (by positivity)) (by linarith))
    exact h_step_hyp_18298 (norm_le_zero_iff.1 hx0)
  have coeff_ne_zero_of_val_lem : artinGaloisDef_152 artin_galois_le_lem_820 H 0 ≠ 0 := by
    intro h0
    rw [hm, h0, norm_zero, zero_mul] at h_lt_hyp_344
    exact lt_irrefl _ h_lt_hyp_344
  have val_fld_256 : IsDiffOnDiffNormExistsPred μ1 (2 * h_mem_hyp_2270 + 1) (1 / 4) H 0 := by
    refine ⟨by linarith, ?_, artin_galois_le_lem_820, by simpa [Nat.lt_succ_iff] using hls, coeff_ne_zero_of_val_lem, fun t ht => ?_⟩
    · rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
      exact h_step_hyp_52890
    · have h_step_hyp_35400 : ‖E t‖ ≤ h_mem_hyp_2270 * (m + τ) := by
        calc ‖E t‖ ≤ h_mem_hyp_2270 * ‖artinGaloisDef_152 l1 E 0‖ * (1 / 4) ^ l1 := h_log_le_hyp_634 t ht
          _ = h_mem_hyp_2270 * (‖artinGaloisDef_152 l1 E 0‖ * (1 / 4) ^ l1) := by ring
          _ ≤ h_mem_hyp_2270 * (m + τ) := mul_le_mul_of_nonneg_left (h_step_hyp_4898 l1 val_fld_1682) (by linarith)
      have hsum : ‖H t‖ ≤ ‖E t‖ + ‖H t - E t‖ := by
        calc ‖H t‖ = ‖E t + (H t - E t)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have h3 : h_mem_hyp_2270 * (m + τ) ≤ h_mem_hyp_2270 * (2 * m) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 := hT t ht
      calc ‖H t‖ ≤ (2 * h_mem_hyp_2270 + 1) * m := by nlinarith
        _ = (2 * h_mem_hyp_2270 + 1) * ‖artinGaloisDef_152 artin_galois_le_lem_820 H 0‖ * (1 / 4) ^ artin_galois_le_lem_820 := by rw [hm]; ring
  exact matrix_linear_prop_lem_646 val_fld_256

end PolynomialRingsNs360.A.CombinatoricsGraphNs744

namespace PolynomialRingsNs360.A

open Complex Metric PolynomialRingsNs360.A.CombinatoricsGraphNs744

theorem combinatorics_graph_eq_lem_1042 : PolynomialRingsNs360.A.IsDiffOnDiffExistsPred4 := by
  intro N δ g hg
  obtain ⟨K, K0, hK0, hS⟩ := norm_sum_le_of_diff_on_diff_lem_2 g hg
  obtain ⟨μ1, h_mem_hyp_2270, hB⟩ := PolynomialRingsNs360.A.submodule_sum_exists_lem_4 ((δ + 1) * (K + 1)) (matrixMatrixDef_114 δ K) {v : ℂ | -1 < v.im} {0}
    (1 / 4) abs_lt_lem_326 abs_lt_lem_10 (fun i => (diff_sum_eq_lem δ K i).differentiableOn) isCompact_singleton
    (by norm_num) (by norm_num)
    (fun ζ hζ => by rw [Set.mem_singleton_iff.1 hζ]; exact norm_abs_lt_lem) (lin_indep_abs_lt_lem δ K)
  set Q : ℝ := Real.exp 2 with hQ
  set C1 : ℝ := (δ + 1) * (2 * K0 * (2 * Q) ^ (K + 1)) with val_fld_5610
  set D : ℝ := 4 * Q + 2 * C1 * |h_mem_hyp_2270| * 4 ^ μ1 + 1 with hD
  have h_le_hyp_7288 : 0 ≤ K0 := by linarith
  have h_le_hyp_5040 : 0 ≤ C1 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two h_le_hyp_7288)
    (by positivity))
  have h_ne_zero_hyp_604 : 0 < Q := Real.exp_pos _
  have hX : 0 ≤ 2 * C1 * |h_mem_hyp_2270| * 4 ^ μ1 := by positivity
  have h_lt_hyp_780 : 0 < D := by linarith
  set r1 : ℝ := D⁻¹ with hr1
  have h_lt_hyp_1070 : 0 < r1 := inv_pos.2 h_lt_hyp_780
  set S : ℝ := -Real.log r1 / (2 * Real.pi) with h_step_hyp_43226
  obtain ⟨μ2, h_le_hyp_9606, hC⟩ := PolynomialRingsNs360.A.matrix_linear_subset_lem_72 ((δ + 1) * N) (sumDef_588 (δ := δ) g) MatrixLinearNs4 (MatrixLinearNs650 S) (1 / 4)
    PolynomialRingsNs360.A.ComplexAnalyticNs116.complex_analytic_eq_lem_792 matrix_linear_eq_lem_6564 (diff_on_diff_prop_lem_6 g hg) (compact_abs_eq_lem_8 S) (by norm_num) (by norm_num)
    (fun ζ hζ => matrix_linear_subset_lem_2 S hζ)
  refine ⟨max μ1 μ2, max (2 * h_mem_hyp_2270 + 1) h_le_hyp_9606, fun w hw ζ hζ => ?_⟩
  obtain ⟨h_eq_hyp_6272, h_eq_hyp_5738, core_arithmetic_eq_of_has_deriv_lem⟩ := hζ
  by_cases h_step_hyp_47216 : ‖complexAnalyticDef_42 ζ‖ ≤ r1
  · have h_le_hyp_12776 : ‖complexAnalyticDef_42 ζ‖ * D ≤ 1 := by
      calc ‖complexAnalyticDef_42 ζ‖ * D ≤ r1 * D := mul_le_mul_of_nonneg_right h_step_hyp_47216 h_lt_hyp_780.le
        _ = 1 := inv_mul_cancel₀ h_lt_hyp_780.ne'
    have hn := norm_nonneg (complexAnalyticDef_42 ζ)
    have polynomial_rings_eq_lem_774 : Real.exp 2 * ‖complexAnalyticDef_42 ζ‖ ≤ 1 / 4 := by
      have : ‖complexAnalyticDef_42 ζ‖ * (4 * Q) ≤ ‖complexAnalyticDef_42 ζ‖ * D := mul_le_mul_of_nonneg_left (by linarith) hn
      rw [← hQ]
      linarith
    have norm_le_lem_540 : (δ + 1) * (2 * K0 * (2 * Real.exp 2) ^ (K + 1)) * ‖complexAnalyticDef_42 ζ‖ * |h_mem_hyp_2270| * 4 ^ μ1 ≤ 1 / 2 := by
      have : ‖complexAnalyticDef_42 ζ‖ * (2 * C1 * |h_mem_hyp_2270| * 4 ^ μ1) ≤ ‖complexAnalyticDef_42 ζ‖ * D :=
        mul_le_mul_of_nonneg_left (by linarith) hn
      rw [← hQ, ← val_fld_5610]
      nlinarith
    exact PolynomialRingsNs360.A.core_arithmetic_eq_lem_1468 _ _ _ _ _ _ _
      (combinatorics_graph_prop_of_diff_on_diff_lem_2 g hg K K0 hK0 hS μ1 h_mem_hyp_2270 hB w hw ζ core_arithmetic_eq_of_has_deriv_lem polynomial_rings_eq_lem_774 norm_le_lem_540) (le_max_left _ _)
      (le_max_left _ _)
  · have hlt : r1 < Real.exp (-2 * Real.pi * ζ.im) := by
      rw [← PolynomialRingsNs360.exp_norm_eq_lem_42]
      exact lt_of_not_ge h_step_hyp_47216
    have diff_on_diff_exists_lem_8 : Real.log r1 < -2 * Real.pi * ζ.im := by
      have := Real.log_lt_log h_lt_hyp_1070 hlt
      rwa [Real.log_exp] at this
    have hpi := Real.pi_pos
    have hK : ζ ∈ MatrixLinearNs650 S := by
      refine ⟨h_eq_hyp_6272, h_eq_hyp_5738, core_arithmetic_eq_of_has_deriv_lem, ?_⟩
      rw [h_step_hyp_43226, le_div_iff₀ (by positivity)]
      linarith
    have hw' : ∃ u ∈ MatrixLinearNs4, ∑ p, w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
        sumDef_588 (δ := δ) g p u ≠ 0 := by
      obtain ⟨u, hu, h⟩ := hw
      exact ⟨u, hu, by rwa [sum_prop_lem]⟩
    have h := hC _ hw' ζ hK
    simp only [sum_prop_lem] at h
    exact PolynomialRingsNs360.A.core_arithmetic_eq_lem_1468 _ _ _ _ _ _ _ h (le_max_right _ _) (le_max_right _ _)

end PolynomialRingsNs360.A
