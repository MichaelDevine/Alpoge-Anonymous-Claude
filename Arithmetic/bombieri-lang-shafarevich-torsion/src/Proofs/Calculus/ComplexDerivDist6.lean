import Mathlib
import Proofs.Polynomial.PolyLinIndepComplex

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.A.AuxNs4696

open Complex Metric

theorem aux_lem_20873 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (K : ℕ) (K0 : ℝ) (hK0 : 1 ≤ K0)
    (hS : ∀ c : Fin N → ℂ,
      ((∀ l ≤ K, aux_sym_905 l (fun q => ∑ j, c j * g j q) 0 = 0) →
          ∀ q ∈ ball (0 : ℂ) 1, ∑ j, c j * g j q = 0) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ l ≤ K, ‖aux_sym_905 l (fun q => ∑ j, c j * g j q) 0‖ ≤ M) →
        ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
          ‖(∑ j, c j * g j q) -
              ∑ k ∈ Finset.range (K + 1), aux_sym_905 k (fun q => ∑ j, c j * g j q) 0 * q ^ k‖ ≤
            2 * (K0 * M) * (2 * ‖q‖) ^ (K + 1))
    (μ1 : ℕ) (h_step_29649 : ℝ)
    (hB : ∀ v : Fin ((δ + 1) * (K + 1)) → ℂ, ∀ ζ ∈ ({0} : Set ℂ),
      (v ≠ 0 → aux_sym_2685 μ1 h_step_29649 (1 / 4) (fun u => ∑ j, v j * aux_sym_3597 δ K j u) ζ) ∧
        ∃ l ≤ μ1, ‖v‖ ≤ h_step_29649 * ‖aux_sym_905 l (fun u => ∑ j, v j * aux_sym_3597 δ K j u) ζ‖)
    (w : Fin (δ + 1) → Fin N → ℂ) (hw : ∃ u ∈ AuxNs14, complexSumDef_57 g w u ≠ 0)
    (ζ : ℂ) (hζ : 3 / 4 ≤ ζ.im)
    (aux_sym_1386 : Real.exp 2 * ‖aux_sym_2758 ζ‖ ≤ 1 / 4)
    (aux_sym_5010 : (δ + 1) * (2 * K0 * (2 * Real.exp 2) ^ (K + 1)) * ‖aux_sym_2758 ζ‖ * |h_step_29649| * 4 ^ μ1 ≤ 1 / 2) :
    aux_sym_2685 μ1 (2 * h_step_29649 + 1) (1 / 4) (complexSumDef_57 g w) ζ := by
  obtain ⟨w', hw'⟩ := complex_sum_eq_lem_73 g w ζ
  set q0 := aux_sym_2758 ζ with aux_sym_2439
  set Q := Real.exp 2 with hQ
  set C1 : ℝ := (δ + 1) * (2 * K0 * (2 * Q) ^ (K + 1)) with aux_sym_9197
  have h_step_39356 : q0 ≠ 0 := Complex.exp_ne_zero _
  have h_step_54865 : 0 < ‖q0‖ := norm_pos_iff.2 h_step_39356
  have h_step_8187 : 1 ≤ Q := Real.one_le_exp (by norm_num)
  have h_step_47540 : ‖q0‖ ≤ 1 := by nlinarith
  have h_step_26103 : 0 ≤ K0 := by linarith
  have h_step_18134 : 0 ≤ C1 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two h_step_26103)
    (by positivity))
  set x' : Fin ((δ + 1) * (K + 1)) → ℂ := fun i =>
    aux_sym_905 ((finProdFinEquiv.symm i).2 : ℕ) (complexSumDef_53 g w' (finProdFinEquiv.symm i).1) 0 with hx'
  set x : Fin ((δ + 1) * (K + 1)) → ℂ := fun i => x' i * q0 ^ ((finProdFinEquiv.symm i).2 : ℕ)
    with hx
  set H : ℂ → ℂ := fun v => complexSumDef_57 g w (ζ + v) with hH
  set E : ℂ → ℂ := fun v => ∑ i, x i * aux_sym_3597 δ K i v with hE
  set M := ‖x'‖ with hM
  have h_step_388 : M * ‖q0‖ ^ K ≤ ‖x‖ := by
    have hp : 0 < ‖q0‖ ^ K := pow_pos h_step_54865 K
    have h : M ≤ ‖x‖ / ‖q0‖ ^ K := by
      refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hp.le)).2 (fun i => ?_)
      rw [le_div_iff₀ hp]
      calc ‖x' i‖ * ‖q0‖ ^ K ≤ ‖x' i‖ * ‖q0‖ ^ ((finProdFinEquiv.symm i).2 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) h_step_47540
              (Fin.is_le _)) (norm_nonneg _)
        _ = ‖x i‖ := by simp only [x, norm_mul, norm_pow]
        _ ≤ ‖x‖ := norm_le_pi_norm x i
    rwa [le_div_iff₀ hp] at h
  have h_step_36023 : ∀ j : Fin (δ + 1), ∀ l ≤ K, ‖aux_sym_905 l (fun q => ∑ k, w' j k * g k q) 0‖ ≤ M := by
    intro j l hl
    have h := norm_le_pi_norm x' (finProdFinEquiv (j, ⟨l, by omega⟩))
    simp only [x', Equiv.symm_apply_apply] at h
    exact h
  have h_step_16173 : x ≠ 0 := by
    intro hx0
    obtain ⟨u, hu, hfu⟩ := hw
    apply hfu
    have h_step_22666 : ∀ j, ∀ q ∈ ball (0 : ℂ) 1, ∑ k, w' j k * g k q = 0 := by
      intro j
      refine (hS (w' j)).1 (fun l hl => ?_)
      have h := congrFun hx0 (finProdFinEquiv (j, ⟨l, by omega⟩))
      simp only [x, x', Pi.zero_apply, Equiv.symm_apply_apply] at h
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ h_step_39356)
    have hu2 : ζ + (u - ζ) = u := by ring
    have h := hw' (u - ζ)
    rw [hu2] at h
    rw [h]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hmem : q0 * aux_sym_2758 (u - ζ) ∈ ball (0 : ℂ) 1 := by
      rw [aux_sym_2439, ← aux_eq_lem_4171, hu2]
      exact complex_dist_mem_lem_9 hu
    simp only [complexSumDef_53]
    rw [h_step_22666 j _ hmem, mul_zero]
  obtain ⟨h_step_1341, aux_sym_1247, aux_sym_7560, hxb⟩ := hB x 0 rfl
  obtain ⟨h_step_9480, -, l1, aux_sym_2961, -, h_step_33091⟩ := h_step_1341 h_step_16173
  have h_step_46829 : DifferentiableOn ℂ H (ball 0 (1 / 2)) :=
    (complex_deriv_of_dist_lem_7 g hg w).comp (s := ball 0 (1 / 2)) (f := fun v => ζ + v) (by fun_prop)
      (fun v aux_sym_6589 => mem_of_complex_dist_lem hζ aux_sym_6589)
  have h_step_24047 : Differentiable ℂ E := by
    simp only [E, aux_sym_3597, aux_sym_2758]
    fun_prop
  have hT : ∀ t ∈ closedBall (0 : ℂ) (1 / 4), ‖H t - E t‖ ≤ C1 * ‖q0‖ * ‖x‖ := by
    intro t ht
    have ht' : ‖t‖ ≤ 1 / 4 := by simpa using ht
    have hee : ‖aux_sym_2758 t‖ ≤ Q := by
      rw [aux_sym_1422.norm_eq_lem_101]
      apply Real.exp_le_exp.2
      have h1 := abs_le.1 (Complex.abs_im_le_norm t)
      have hpi := Real.pi_pos
      have h_step_50108 := Real.pi_le_four
      nlinarith
    have hq : ‖q0 * aux_sym_2758 t‖ ≤ Q * ‖q0‖ := by
      rw [norm_mul]
      nlinarith [norm_nonneg q0, norm_nonneg (aux_sym_2758 t)]
    have hq4 : ‖q0 * aux_sym_2758 t‖ ≤ 1 / 4 := by linarith
    have h_step_31211 : E t = ∑ j : Fin (δ + 1), t ^ (j : ℕ) * ∑ k ∈ Finset.range (K + 1),
        aux_sym_905 k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * aux_sym_2758 t) ^ k := by
      simp only [E, sum_lem_159]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun k => aux_sym_905 k (fun q => ∑ k', w' j k' * g k' q) 0 *
        (q0 * aux_sym_2758 t) ^ k) (K + 1)]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [x, x', Equiv.symm_apply_apply, mul_pow]
      rw [show complexSumDef_53 g w' j = fun q => ∑ k', w' j k' * g k' q from rfl]
      ring
    have h_step_42719 : H t = ∑ j : Fin (δ + 1), t ^ (j : ℕ) * ∑ k', w' j k' * g k' (q0 * aux_sym_2758 t) := by
      simp only [H]
      rw [hw' t]
      rfl
    rw [h_step_42719, h_step_31211, ← Finset.sum_sub_distrib]
    have hj : ∀ j : Fin (δ + 1), ‖t ^ (j : ℕ) * ∑ k', w' j k' * g k' (q0 * aux_sym_2758 t) -
        t ^ (j : ℕ) * ∑ k ∈ Finset.range (K + 1),
          aux_sym_905 k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * aux_sym_2758 t) ^ k‖ ≤
        2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) := by
      intro j
      rw [← mul_sub, norm_mul, norm_pow]
      have h1 : ‖t‖ ^ (j : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      have hr := (hS (w' j)).2 M (norm_nonneg _) (h_step_36023 j) (q0 * aux_sym_2758 t) hq4
      have hKM : 0 ≤ 2 * (K0 * M) := mul_nonneg zero_le_two (mul_nonneg h_step_26103 (norm_nonneg _))
      calc ‖t‖ ^ (j : ℕ) * ‖∑ k', w' j k' * g k' (q0 * aux_sym_2758 t) - ∑ k ∈ Finset.range (K + 1),
            aux_sym_905 k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * aux_sym_2758 t) ^ k‖
          ≤ 1 * (2 * (K0 * M) * (2 * ‖q0 * aux_sym_2758 t‖) ^ (K + 1)) :=
            mul_le_mul h1 hr (norm_nonneg _) zero_le_one
        _ ≤ 2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith) _) hKM
    calc _ ≤ ∑ j : Fin (δ + 1), 2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j _ => hj j))
      _ = C1 * ‖q0‖ * (M * ‖q0‖ ^ K) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, aux_sym_9197]
          push_cast
          ring
      _ ≤ C1 * ‖q0‖ * ‖x‖ := mul_le_mul_of_nonneg_left h_step_388 (mul_nonneg h_step_18134 (norm_nonneg _))
  have h_step_23456 : DifferentiableOn ℂ (fun v => H v - E v) (ball 0 (1 / 2)) :=
    h_step_46829.sub h_step_24047.differentiableOn
  have hsplit : ∀ l, aux_sym_905 l H 0 = aux_sym_905 l E 0 + aux_sym_905 l (fun v => H v - E v) 0 := by
    intro l
    calc aux_sym_905 l H 0 = aux_sym_905 l (fun v => E v + (H v - E v)) 0 := by
          congr 1
          funext v
          ring
      _ = _ := eq_of_complex_deriv_lem_10 isOpen_ball (mem_ball_self (by norm_num)) h_step_24047.differentiableOn h_step_23456 l
  set τ := C1 * ‖q0‖ * ‖x‖ with hτ
  have h_step_13241 : ∀ l, ‖aux_sym_905 l (fun v => H v - E v) 0‖ * (1 / 4) ^ l ≤ τ := by
    intro l
    refine aux_sym_1422.A.aux_lem_941 _ 0 (1 / 4) _ (by norm_num) ?_ hT l
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    exact h_step_23456.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨aux_sym_2767, hls, hmax⟩ := Finset.exists_max_image (Finset.range (μ1 + 1))
    (fun l => ‖aux_sym_905 l H 0‖ * (1 / 4 : ℝ) ^ l) ⟨0, by simp⟩
  set m := ‖aux_sym_905 aux_sym_2767 H 0‖ * (1 / 4 : ℝ) ^ aux_sym_2767 with hm
  have h_step_4305 : ∀ l ≤ μ1, ‖aux_sym_905 l E 0‖ * (1 / 4 : ℝ) ^ l ≤ m + τ := by
    intro l hl
    have h1 : aux_sym_905 l E 0 = aux_sym_905 l H 0 - aux_sym_905 l (fun v => H v - E v) 0 := by
      rw [hsplit l]
      ring
    rw [h1]
    have hp : 0 ≤ (1 / 4 : ℝ) ^ l := by positivity
    calc ‖aux_sym_905 l H 0 - aux_sym_905 l (fun v => H v - E v) 0‖ * (1 / 4) ^ l
        ≤ (‖aux_sym_905 l H 0‖ + ‖aux_sym_905 l (fun v => H v - E v) 0‖) * (1 / 4) ^ l :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) hp
      _ = ‖aux_sym_905 l H 0‖ * (1 / 4) ^ l + ‖aux_sym_905 l (fun v => H v - E v) 0‖ * (1 / 4) ^ l := by ring
      _ ≤ m + τ := add_le_add (hmax l (Finset.mem_range.2 (by omega))) (h_step_13241 l)
  have hmt : 0 ≤ m + τ := le_trans (by positivity) (h_step_4305 0 (Nat.zero_le _))
  have hx2 : ‖x‖ ≤ h_step_29649 * 4 ^ μ1 * (m + τ) := by
    have h4 : ‖aux_sym_905 aux_sym_1247 E 0‖ ≤ (m + τ) * 4 ^ μ1 := by
      have ha := h_step_4305 aux_sym_1247 aux_sym_7560
      have aux_sym_5406 : (4 : ℝ) ^ aux_sym_1247 ≤ 4 ^ μ1 := pow_le_pow_right₀ (by norm_num) aux_sym_7560
      calc ‖aux_sym_905 aux_sym_1247 E 0‖ = ‖aux_sym_905 aux_sym_1247 E 0‖ * (1 / 4 : ℝ) ^ aux_sym_1247 * 4 ^ aux_sym_1247 := by
            rw [mul_assoc, ← mul_pow]
            norm_num
        _ ≤ (m + τ) * 4 ^ aux_sym_1247 := mul_le_mul_of_nonneg_right ha (by positivity)
        _ ≤ (m + τ) * 4 ^ μ1 := mul_le_mul_of_nonneg_left aux_sym_5406 hmt
    calc ‖x‖ ≤ h_step_29649 * ‖aux_sym_905 aux_sym_1247 E 0‖ := hxb
      _ ≤ h_step_29649 * ((m + τ) * 4 ^ μ1) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = h_step_29649 * 4 ^ μ1 * (m + τ) := by ring
  have h_step_43447 : τ ≤ m := by
    have h1 : τ ≤ C1 * ‖q0‖ * (h_step_29649 * 4 ^ μ1 * (m + τ)) :=
      mul_le_mul_of_nonneg_left hx2 (mul_nonneg h_step_18134 (norm_nonneg _))
    rw [abs_of_pos (by linarith : (0 : ℝ) < h_step_29649)] at aux_sym_5010
    have h3 : (C1 * ‖q0‖ * h_step_29649 * 4 ^ μ1) * (m + τ) ≤ 1 / 2 * (m + τ) :=
      mul_le_mul_of_nonneg_right aux_sym_5010 hmt
    have h2 : C1 * ‖q0‖ * (h_step_29649 * 4 ^ μ1 * (m + τ)) = (C1 * ‖q0‖ * h_step_29649 * 4 ^ μ1) * (m + τ) := by ring
    linarith
  have h_step_8699 : 0 < m := by
    by_contra hle
    have hle' : m ≤ 0 := not_lt.1 hle
    have hx0 : ‖x‖ ≤ 0 := le_trans hx2 (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith) (by positivity)) (by linarith))
    exact h_step_16173 (norm_le_zero_iff.1 hx0)
  have aux_sym_8036 : aux_sym_905 aux_sym_2767 H 0 ≠ 0 := by
    intro h0
    rw [hm, h0, norm_zero, zero_mul] at h_step_8699
    exact lt_irrefl _ h_step_8699
  have aux_sym_812 : aux_sym_2685 μ1 (2 * h_step_29649 + 1) (1 / 4) H 0 := by
    refine ⟨by linarith, ?_, aux_sym_2767, by simpa [Nat.lt_succ_iff] using hls, aux_sym_8036, fun t ht => ?_⟩
    · rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
      exact h_step_46829
    · have h_step_31211 : ‖E t‖ ≤ h_step_29649 * (m + τ) := by
        calc ‖E t‖ ≤ h_step_29649 * ‖aux_sym_905 l1 E 0‖ * (1 / 4) ^ l1 := h_step_33091 t ht
          _ = h_step_29649 * (‖aux_sym_905 l1 E 0‖ * (1 / 4) ^ l1) := by ring
          _ ≤ h_step_29649 * (m + τ) := mul_le_mul_of_nonneg_left (h_step_4305 l1 aux_sym_2961) (by linarith)
      have hsum : ‖H t‖ ≤ ‖E t‖ + ‖H t - E t‖ := by
        calc ‖H t‖ = ‖E t + (H t - E t)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have h3 : h_step_29649 * (m + τ) ≤ h_step_29649 * (2 * m) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 := hT t ht
      calc ‖H t‖ ≤ (2 * h_step_29649 + 1) * m := by nlinarith
        _ = (2 * h_step_29649 + 1) * ‖aux_sym_905 aux_sym_2767 H 0‖ * (1 / 4) ^ aux_sym_2767 := by rw [hm]; ring
  exact of_complex_lem_235 aux_sym_812

end aux_sym_1422.A.AuxNs4696

namespace aux_sym_1422.A

open Complex Metric aux_sym_1422.A.AuxNs4696

theorem aux_lem_6126 : aux_sym_1422.A.complexDerivDistDef_17 := by
  intro N δ g hg
  obtain ⟨K, K0, hK0, hS⟩ := complex_dist_eq_zero_of_deriv_lem g hg
  obtain ⟨μ1, h_step_29649, hB⟩ := aux_sym_1422.A.aux_lem_14269 ((δ + 1) * (K + 1)) (aux_sym_3597 δ K) {v : ℂ | -1 < v.im} {0}
    (1 / 4) complex_lt_lem_18 complex_lt_lem (fun i => (complex_deriv_lem_93 δ K i).differentiableOn) isCompact_singleton
    (by norm_num) (by norm_num)
    (fun ζ hζ => by rw [Set.mem_singleton_iff.1 hζ]; exact complex_dist_lt_lem) (lin_indep_complex_lt_lem δ K)
  set Q : ℝ := Real.exp 2 with hQ
  set C1 : ℝ := (δ + 1) * (2 * K0 * (2 * Q) ^ (K + 1)) with aux_sym_9197
  set D : ℝ := 4 * Q + 2 * C1 * |h_step_29649| * 4 ^ μ1 + 1 with hD
  have h_step_26103 : 0 ≤ K0 := by linarith
  have h_step_18134 : 0 ≤ C1 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two h_step_26103)
    (by positivity))
  have h_step_17208 : 0 < Q := Real.exp_pos _
  have hX : 0 ≤ 2 * C1 * |h_step_29649| * 4 ^ μ1 := by positivity
  have h_step_19598 : 0 < D := by linarith
  set r1 : ℝ := D⁻¹ with hr1
  have h_step_26353 : 0 < r1 := inv_pos.2 h_step_19598
  set S : ℝ := -Real.log r1 / (2 * Real.pi) with h_step_38171
  obtain ⟨μ2, h_step_34223, hC⟩ := aux_sym_1422.A.aux_lem_22564 ((δ + 1) * N) (aux_sym_9871 (δ := δ) g) AuxNs14 (aux_sym_2312 S) (1 / 4)
    aux_sym_1422.A.AuxNs4138.aux_lem_25555 aux_lem_15448 (complex_deriv_of_dist_lem g hg) (compact_lem_7 S) (by norm_num) (by norm_num)
    (fun ζ hζ => dist_subset_of_complex_lem_2 S hζ)
  refine ⟨max μ1 μ2, max (2 * h_step_29649 + 1) h_step_34223, fun w hw ζ hζ => ?_⟩
  obtain ⟨h_step_36103, h_step_32956, aux_sym_6739⟩ := hζ
  by_cases h_step_41736 : ‖aux_sym_2758 ζ‖ ≤ r1
  · have h_step_45902 : ‖aux_sym_2758 ζ‖ * D ≤ 1 := by
      calc ‖aux_sym_2758 ζ‖ * D ≤ r1 * D := mul_le_mul_of_nonneg_right h_step_41736 h_step_19598.le
        _ = 1 := inv_mul_cancel₀ h_step_19598.ne'
    have hn := norm_nonneg (aux_sym_2758 ζ)
    have aux_sym_1386 : Real.exp 2 * ‖aux_sym_2758 ζ‖ ≤ 1 / 4 := by
      have : ‖aux_sym_2758 ζ‖ * (4 * Q) ≤ ‖aux_sym_2758 ζ‖ * D := mul_le_mul_of_nonneg_left (by linarith) hn
      rw [← hQ]
      linarith
    have aux_sym_5010 : (δ + 1) * (2 * K0 * (2 * Real.exp 2) ^ (K + 1)) * ‖aux_sym_2758 ζ‖ * |h_step_29649| * 4 ^ μ1 ≤ 1 / 2 := by
      have : ‖aux_sym_2758 ζ‖ * (2 * C1 * |h_step_29649| * 4 ^ μ1) ≤ ‖aux_sym_2758 ζ‖ * D :=
        mul_le_mul_of_nonneg_left (by linarith) hn
      rw [← hQ, ← aux_sym_9197]
      nlinarith
    exact aux_sym_1422.A.aux_lem_2062 _ _ _ _ _ _ _
      (aux_lem_20873 g hg K K0 hK0 hS μ1 h_step_29649 hB w hw ζ aux_sym_6739 aux_sym_1386 aux_sym_5010) (le_max_left _ _)
      (le_max_left _ _)
  · have hlt : r1 < Real.exp (-2 * Real.pi * ζ.im) := by
      rw [← aux_sym_1422.norm_eq_lem_101]
      exact lt_of_not_ge h_step_41736
    have aux_sym_5417 : Real.log r1 < -2 * Real.pi * ζ.im := by
      have := Real.log_lt_log h_step_26353 hlt
      rwa [Real.log_exp] at this
    have hpi := Real.pi_pos
    have hK : ζ ∈ aux_sym_2312 S := by
      refine ⟨h_step_36103, h_step_32956, aux_sym_6739, ?_⟩
      rw [h_step_38171, le_div_iff₀ (by positivity)]
      linarith
    have hw' : ∃ u ∈ AuxNs14, ∑ p, w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
        aux_sym_9871 (δ := δ) g p u ≠ 0 := by
      obtain ⟨u, hu, h⟩ := hw
      exact ⟨u, hu, by rwa [sum_of_complex_lem_2]⟩
    have h := hC _ hw' ζ hK
    simp only [sum_of_complex_lem_2] at h
    exact aux_sym_1422.A.aux_lem_2062 _ _ _ _ _ _ _ h (le_max_right _ _) (le_max_right _ _)

end aux_sym_1422.A
