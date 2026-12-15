import Mathlib
import Proofs.MatrixLinear.HProd94
import Proofs.CoreArithmetic.ComplexAnalyticNs116LogAbsExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.H.CombinatoricsGraphNs906

open Metric Finset


theorem matrix_linear_eq_lem_192 {κ : Type} [Fintype κ] (m : ℕ) (hm : Fintype.card κ ≤ m) (ch : ℂ → κ → ℂ)
    (hd : DifferentiableOn ℂ ch (ball 0 1)) (hb : ∀ q ∈ ball (0 : ℂ) 1, ‖ch q‖ ≤ 2)
    (h0 : ‖ch 0‖ = 1) (wt : κ → ℝ) (W : ℝ) (hw1 : ∀ α, 1 ≤ wt α) (h_le_hyp_4532 : ∀ α, wt α ≤ W)
    (α0 : κ)
    (hdom : ∀ α, α ≠ α0 → 8 * ((m : ℝ) + 1) * ‖ch 0 α‖ * wt α ≤ ‖ch 0 α0‖ * wt α0)
    (ρ : ℝ) (hρ : ρ ≤ 1 / (80 * ((m : ℝ) + 1) * W)) :
    ∃ ψ : κ → ℂ → ℂ, (∀ α, DifferentiableOn ℂ (ψ α) (ball 0 ρ)) ∧
      (∀ q ∈ ball (0 : ℂ) ρ, ∑ α, ‖ψ α q‖ ≤ 1 / 2) ∧
      ∀ q ∈ ball (0 : ℂ) ρ, ∀ Y : κ → ℂ,
        ‖Y α0 - ∑ α, ψ α q * Y α‖ ≤ 2 * ‖∑ α, ch q α * (wt α : ℂ) * Y α‖ := by
  classical
  set m' : ℝ := (m : ℝ) + 1 with hm'
  have h_le_hyp_5130 : 1 ≤ m' := by rw [hm']; have := m.cast_nonneg (α := ℝ); linarith
  have val_fld_3716 : 1 ≤ W := (hw1 α0).trans (h_le_hyp_4532 α0)
  have h_eq_hyp_5340 : 0 < W := by linarith
  have h_le_hyp_10326 : ρ ≤ 1 := by
    refine hρ.trans ?_
    rw [div_le_one (by positivity)]
    nlinarith
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball h_le_hyp_10326
  set M : ℝ := ‖ch 0 α0‖ * wt α0 with hM
  have h_step_hyp_47216 : ∀ α, α ≠ α0 → ‖ch 0 α‖ * wt α ≤ M / (8 * m') := by
    intro α hα
    rw [le_div_iff₀ (by positivity)]
    have := hdom α hα
    linarith
  have prop_fld_1538 : 0 ≤ M := by rw [hM]; exact mul_nonneg (norm_nonneg _) (by linarith [hw1 α0])
  have hM1 : 1 ≤ M := by
    rw [← h0]
    refine (pi_norm_le_iff_of_nonneg prop_fld_1538).2 fun α => ?_
    by_cases hα : α = α0
    · subst hα
      rw [hM]
      exact le_mul_of_one_le_right (norm_nonneg _) (hw1 _)
    · have h1 := h_step_hyp_47216 α hα
      have h2 : ‖ch 0 α‖ ≤ ‖ch 0 α‖ * wt α := le_mul_of_one_le_right (norm_nonneg _) (hw1 _)
      have h3 : M / (8 * m') ≤ M := div_le_self prop_fld_1538 (by nlinarith)
      linarith
  have h_mem_hyp_3682 : ∀ q ∈ ball (0 : ℂ) 1, ∀ α, ‖ch q α - ch 0 α‖ ≤ 3 * ‖q‖ := by
    intro q hq α
    have hmaps : Set.MapsTo ch (ball (0 : ℂ) 1) (closedBall (ch 0) 3) := by
      intro q' hq'
      rw [mem_closedBall, dist_eq_norm]
      have h1 := hb q' hq'
      have h2 := hb 0 (mem_ball_self one_pos)
      calc ‖ch q' - ch 0‖ ≤ ‖ch q'‖ + ‖ch 0‖ := norm_sub_le _ _
        _ ≤ 3 := by rw [h0]; linarith
    have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps hq
    rw [dist_eq_norm, dist_eq_norm, sub_zero, div_one] at hs
    calc ‖ch q α - ch 0 α‖ = ‖(ch q - ch 0) α‖ := by rw [Pi.sub_apply]
      _ ≤ ‖ch q - ch 0‖ := norm_le_pi_norm _ α
      _ ≤ 3 * ‖q‖ := hs
  have h_eq_hyp_3334 : ∀ q ∈ ball (0 : ℂ) ρ, ∀ α,
      ‖ch q α * (wt α : ℂ) - ch 0 α * (wt α : ℂ)‖ ≤ 1 / (20 * m') := by
    intro q hq α
    have polynomial_rings_eq_lem_774 := hsub hq
    have h_norm_lt_hyp_88 : ‖q‖ < ρ := by simpa using hq
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hw1 α])]
    have h1 := h_mem_hyp_3682 q polynomial_rings_eq_lem_774 α
    calc ‖ch q α - ch 0 α‖ * wt α ≤ (3 * ‖q‖) * W :=
          mul_le_mul h1 (h_le_hyp_4532 α) (by linarith [hw1 α]) (by positivity)
      _ ≤ (3 * ρ) * W := by gcongr
      _ ≤ (3 * (1 / (80 * m' * W))) * W := by gcongr
      _ = 3 / (80 * m') := by field_simp
      _ ≤ 1 / (20 * m') := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h_eq_hyp_6070 : ∀ q ∈ ball (0 : ℂ) ρ, 19 * M / 20 ≤ ‖ch q α0 * (wt α0 : ℂ)‖ := by
    intro q hq
    have h1 := h_eq_hyp_3334 q hq α0
    have h2 : ‖ch 0 α0 * (wt α0 : ℂ)‖ = M := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hw1 α0])]
    have h3 := norm_sub_norm_le (ch 0 α0 * (wt α0 : ℂ)) (ch q α0 * (wt α0 : ℂ))
    rw [norm_sub_rev] at h3
    have h4 : 1 / (20 * m') ≤ M / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ q ∈ ball (0 : ℂ) ρ, ∀ α, α ≠ α0 →
      ‖ch q α * (wt α : ℂ)‖ ≤ 7 * M / (40 * m') := by
    intro q hq α hα
    have h1 := h_eq_hyp_3334 q hq α
    have h2 : ‖ch 0 α * (wt α : ℂ)‖ ≤ M / (8 * m') := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hw1 α])]
      exact h_step_hyp_47216 α hα
    have h3 := norm_le_norm_add_norm_sub' (ch q α * (wt α : ℂ)) (ch 0 α * (wt α : ℂ))
    have h4 : 1 / (20 * m') ≤ M / (20 * m') := by gcongr
    have h5 : M / (8 * m') + M / (20 * m') = 7 * M / (40 * m') := by field_simp; ring
    linarith
  have coeff_ne_zero_of_val_lem : ∀ q ∈ ball (0 : ℂ) ρ, ch q α0 * (wt α0 : ℂ) ≠ 0 := by
    intro q hq h
    have := h_eq_hyp_6070 q hq
    rw [h, norm_zero] at this
    linarith
  refine ⟨fun α q => if α = α0 then 0 else -(ch q α * (wt α : ℂ)) / (ch q α0 * (wt α0 : ℂ)),
    ?_, ?_, ?_⟩
  · intro α
    by_cases hα : α = α0
    · simp only [hα, if_true]; exact differentiableOn_const 0
    · simp only [hα, if_false]
      have hc : ∀ β, DifferentiableOn ℂ (fun q => ch q β * (wt β : ℂ)) (ball 0 ρ) := fun β =>
        ((differentiableOn_pi.1 hd β).mono hsub).mul_const _
      exact ((hc α).neg).div (hc α0) (fun q hq => coeff_ne_zero_of_val_lem q hq)
  · intro q hq
    have h_abs_hyp_36 : ∀ α, ‖(if α = α0 then (0 : ℂ) else
        -(ch q α * (wt α : ℂ)) / (ch q α0 * (wt α0 : ℂ)))‖ ≤ 1 / (2 * m') := by
      intro α
      by_cases hα : α = α0
      · simp only [hα, if_true, norm_zero]; positivity
      · simp only [hα, if_false]
        rw [norm_div, norm_neg, div_le_iff₀ (by linarith [h_eq_hyp_6070 q hq])]
        have h1 := polynomial_rings_le_of_mvpoly_poly_lem_152 q hq α hα
        have h2 := h_eq_hyp_6070 q hq
        calc ‖ch q α * (wt α : ℂ)‖ ≤ 7 * M / (40 * m') := h1
          _ ≤ 1 / (2 * m') * (19 * M / 20) := by
              rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          _ ≤ 1 / (2 * m') * ‖ch q α0 * (wt α0 : ℂ)‖ := by gcongr
    calc ∑ α, ‖(if α = α0 then (0 : ℂ) else
          -(ch q α * (wt α : ℂ)) / (ch q α0 * (wt α0 : ℂ)))‖
        ≤ ∑ _α : κ, 1 / (2 * m') := Finset.sum_le_sum fun α _ => h_abs_hyp_36 α
      _ = Fintype.card κ * (1 / (2 * m')) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ m' * (1 / (2 * m')) := by
          gcongr
          have : (Fintype.card κ : ℝ) ≤ m := by exact_mod_cast hm
          linarith
      _ = 1 / 2 := by field_simp
  · intro q hq Y
    set d0 := ch q α0 * (wt α0 : ℂ) with core_arithmetic_exists_lem_828
    have h_ne_zero_hyp_536 : d0 ≠ 0 := coeff_ne_zero_of_val_lem q hq
    have h_eq_hyp_322 : d0 * (Y α0 - ∑ α, (if α = α0 then (0 : ℂ) else
        -(ch q α * (wt α : ℂ)) / d0) * Y α) = ∑ α, ch q α * (wt α : ℂ) * Y α := by
      have h_eq_hyp_9734 : ∀ α, d0 * ((if α = α0 then (0 : ℂ) else -(ch q α * (wt α : ℂ)) / d0) * Y α)
          = (if α = α0 then d0 * Y α else 0) - ch q α * (wt α : ℂ) * Y α := by
        intro α
        by_cases hα : α = α0
        · subst hα; simp [core_arithmetic_exists_lem_828]
        · simp only [hα, if_false]; field_simp; ring
      rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl (fun α _ => h_eq_hyp_9734 α),
        Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ α0, if_pos (Finset.mem_univ _)]
      ring
    have hnorm : ‖d0‖ * ‖Y α0 - ∑ α, (if α = α0 then (0 : ℂ) else
        -(ch q α * (wt α : ℂ)) / d0) * Y α‖ = ‖∑ α, ch q α * (wt α : ℂ) * Y α‖ := by
      rw [← norm_mul, h_eq_hyp_322]
    have h1 := h_eq_hyp_6070 q hq
    have h2 : (1 : ℝ) / 2 ≤ ‖d0‖ := by rw [← core_arithmetic_exists_lem_828] at h1; linarith
    set E := ‖Y α0 - ∑ α, (if α = α0 then (0 : ℂ) else
        -(ch q α * (wt α : ℂ)) / d0) * Y α‖
    have h_step_hyp_4904 : 0 ≤ E := norm_nonneg _
    nlinarith

theorem combinatorics_graph_eq_lem_3582 (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (u : ℂ) (a b : Fin 8 → ℕ) :
    prodDef_112 x lam u (a + b) = prodDef_112 x lam u a * prodDef_112 x lam u b := by
  simp only [prodDef_112, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem norm_sum_prod_le_lem_2 (a : Fin 8 → ℂ) (T : ℝ) (h : ∀ j, ‖a j‖ ≤ T) (β : Fin 8 → ℕ) :
    ‖∏ j, a j ^ β j‖ ≤ T ^ (∑ j, β j) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h j) _

theorem propIndicator (z δ' m : ℕ) (hz : 3 ≤ z) (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (T η ρ : ℝ)
    (U : Set ℂ) (t : ℂ → ℂ)
    (α0 : (J' : CardStruct152 (z - 1)) → MatrixLinearStruct356 J'.1 δ') (ψ : (J' : CardStruct152 (z - 1)) → MatrixLinearStruct356 J'.1 δ' → ℂ → ℂ)
    (h_diff_on_diff_hyp_28 : ∀ J' α, DifferentiableOn ℂ (ψ J' α) (ball 0 ρ))
    (h_eq_hyp_188 : ∀ J', ∀ w ∈ ball (0 : ℂ) ρ, ∑ α, ‖ψ J' α w‖ ≤ 1 / 2)
    (h_norm_mem_hyp_6 : ∀ J', ∀ u ∈ U, ‖prodDef_112 x lam u (α0 J').1 - ∑ α, ψ J' α (t u) * prodDef_112 x lam u α.1‖ ≤
      2 * m * η * T ^ δ')
    (ht : ∀ u ∈ U, t u ∈ ball (0 : ℂ) ρ) (hT : ∀ u ∈ U, 0 ≤ T) (hη : ∀ u ∈ U, 0 ≤ η)
    (hy : ∀ u ∈ U, ∀ β, ‖prodDef_112 x lam u β‖ ≤ T ^ (∑ j, β j)) (D : ℕ) :
    ∀ n' : ℕ, ∀ β ∈ Finset.Nat.antidiagonalTuple 8 D, ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
      (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 ρ)) ∧
      (∀ w ∈ ball (0 : ℂ) ρ, ∑ γ ∈ PolynomialRingsNs6 (z - 2) δ' D, ‖φ γ w‖ ≤ 1) ∧
      ∀ u ∈ U, ‖prodDef_112 x lam u β - ∑ γ ∈ PolynomialRingsNs6 (z - 2) δ' D, φ γ (t u) * prodDef_112 x lam u γ‖ ≤
        ((1 / 2 : ℝ) ^ n' + 4 * m * η) * T ^ D := by
  classical
  have h_lt_hyp_346 : ∀ u ∈ U, ∀ n : ℕ, 0 ≤ ((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D := fun u hu n =>
    mul_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (hη u hu)))
      (pow_nonneg (hT u hu) _)
  intro n'
  induction n' with
  | zero =>
    intro β hβ
    refine ⟨fun _ _ => 0, fun _ => differentiableOn_const 0, fun w _ => by simp, fun u hu => ?_⟩
    simp only [zero_mul, Finset.sum_const_zero, sub_zero, pow_zero]
    have h1 := hy u hu β
    rw [Finset.Nat.mem_antidiagonalTuple.1 hβ] at h1
    have h2 : 0 ≤ 4 * (m : ℝ) * η * T ^ D :=
      mul_nonneg (mul_nonneg (by positivity) (hη u hu)) (pow_nonneg (hT u hu) _)
    nlinarith
  | succ n ih =>
    intro β hβ
    by_cases h_step_hyp_26672 : β ∈ PolynomialRingsNs6 (z - 2) δ' D
    · refine ⟨fun γ _ => if γ = β then 1 else 0, fun γ => differentiableOn_const _,
        fun w _ => ?_, fun u hu => ?_⟩
      · have h1 : ∀ γ, ‖(if γ = β then (1 : ℂ) else 0)‖ = if γ = β then (1 : ℝ) else 0 := by
          intro γ; split_ifs <;> simp
        rw [Finset.sum_congr rfl (fun γ _ => h1 γ), Finset.sum_ite_eq', if_pos h_step_hyp_26672]
      · simp only [ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq', if_pos h_step_hyp_26672, sub_self, norm_zero]
        exact h_lt_hyp_346 u hu _
    · have hcard : z - 1 ≤ (Finset.univ.filter (fun j => δ' ≤ β j)).card := by
        simp only [PolynomialRingsNs6, Finset.mem_filter, not_and, not_le] at h_step_hyp_26672
        have := h_step_hyp_26672 hβ
        omega
      obtain ⟨J, h_subset_hyp_4, h_step_hyp_31224⟩ := Finset.exists_subset_card_eq hcard
      let J' : CardStruct152 (z - 1) := ⟨J, h_step_hyp_31224⟩
      have h_step_hyp_13578 : ∀ α : MatrixLinearStruct356 J δ', ∑ j, α.1 j = δ' := fun α =>
        Finset.Nat.mem_antidiagonalTuple.1 (Finset.mem_filter.1 α.2).1
      have hle : ∀ α : MatrixLinearStruct356 J δ', ∀ j, α.1 j ≤ β j := by
        intro α j
        by_cases hj : j ∈ J
        · have h1 : α.1 j ≤ ∑ i, α.1 i :=
            Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
          have h2 := (Finset.mem_filter.1 (h_subset_hyp_4 hj)).2
          have h3 := h_step_hyp_13578 α
          omega
        · rw [(Finset.mem_filter.1 α.2).2 j hj]; exact Nat.zero_le _
      let a0 : Fin 8 → ℕ := (α0 J').1
      let h_det_ne_zero_hyp_26 : Fin 8 → ℕ := fun j => β j - a0 j
      have h_step_hyp_10732 : β = h_det_ne_zero_hyp_26 + a0 := funext fun j => by
        have := hle (α0 J') j
        simp only [Pi.add_apply, h_det_ne_zero_hyp_26, a0]
        omega
      have h_le_hyp_8336 : ∑ j, h_det_ne_zero_hyp_26 j + δ' = D := by
        rw [← h_step_hyp_13578 (α0 J'), ← Finset.sum_add_distrib]
        have h1 : ∀ j, h_det_ne_zero_hyp_26 j + (α0 J').1 j = β j := fun j => by
          have := hle (α0 J') j
          simp only [h_det_ne_zero_hyp_26, a0]
          omega
        rw [Finset.sum_congr rfl (fun j _ => h1 j)]
        exact Finset.Nat.mem_antidiagonalTuple.1 hβ
      have hβ' : ∀ α : MatrixLinearStruct356 J δ', h_det_ne_zero_hyp_26 + α.1 ∈ Finset.Nat.antidiagonalTuple 8 D := by
        intro α
        rw [Finset.Nat.mem_antidiagonalTuple]
        simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib, h_step_hyp_13578]
        exact h_le_hyp_8336
      have h_mem_hyp_962 := fun α : MatrixLinearStruct356 J δ' => ih (h_det_ne_zero_hyp_26 + α.1) (hβ' α)
      choose Φ h_step_hyp_29972 h_step_hyp_11622 h_step_hyp_17968 using h_mem_hyp_962
      refine ⟨fun γ w => ∑ α : MatrixLinearStruct356 J δ', ψ J' α w * Φ α γ w, ?_, ?_, ?_⟩
      · intro γ
        exact DifferentiableOn.fun_sum fun α _ => (h_diff_on_diff_hyp_28 J' α).mul (h_step_hyp_29972 α γ)
      · intro w hw
        calc ∑ γ ∈ PolynomialRingsNs6 (z - 2) δ' D, ‖∑ α : MatrixLinearStruct356 J δ', ψ J' α w * Φ α γ w‖
            ≤ ∑ γ ∈ PolynomialRingsNs6 (z - 2) δ' D, ∑ α : MatrixLinearStruct356 J δ', ‖ψ J' α w‖ * ‖Φ α γ w‖ :=
              Finset.sum_le_sum fun γ _ => (norm_sum_le _ _).trans
                (le_of_eq (Finset.sum_congr rfl fun α _ => norm_mul _ _))
          _ = ∑ α : MatrixLinearStruct356 J δ', ‖ψ J' α w‖ * ∑ γ ∈ PolynomialRingsNs6 (z - 2) δ' D, ‖Φ α γ w‖ := by
              rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
          _ ≤ ∑ α : MatrixLinearStruct356 J δ', ‖ψ J' α w‖ * 1 :=
              Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (h_step_hyp_11622 α w hw) (norm_nonneg _)
          _ ≤ 1 := by simp only [mul_one]; linarith [h_eq_hyp_188 J' w hw]
      · intro u hu
        have hq := ht u hu
        have h_step_hyp_21052 : prodDef_112 x lam u β = prodDef_112 x lam u h_det_ne_zero_hyp_26 * prodDef_112 x lam u a0 := by
          rw [← combinatorics_graph_eq_lem_3582, ← h_step_hyp_10732]
        have e1 : ∑ γ ∈ PolynomialRingsNs6 (z - 2) δ' D, (∑ α : MatrixLinearStruct356 J δ', ψ J' α (t u) * Φ α γ (t u)) *
              prodDef_112 x lam u γ =
            ∑ α : MatrixLinearStruct356 J δ', ψ J' α (t u) *
              ∑ γ ∈ PolynomialRingsNs6 (z - 2) δ' D, Φ α γ (t u) * prodDef_112 x lam u γ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => by ring
        have e2 : ∑ α : MatrixLinearStruct356 J δ', ψ J' α (t u) * (prodDef_112 x lam u (h_det_ne_zero_hyp_26 + α.1) -
              ∑ γ ∈ PolynomialRingsNs6 (z - 2) δ' D, Φ α γ (t u) * prodDef_112 x lam u γ) =
            prodDef_112 x lam u h_det_ne_zero_hyp_26 * ∑ α : MatrixLinearStruct356 J δ', ψ J' α (t u) * prodDef_112 x lam u α.1 -
              ∑ α : MatrixLinearStruct356 J δ', ψ J' α (t u) *
                ∑ γ ∈ PolynomialRingsNs6 (z - 2) δ' D, Φ α γ (t u) * prodDef_112 x lam u γ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [combinatorics_graph_eq_lem_3582]
          ring
        have coreArithmeticDef_2274 : prodDef_112 x lam u β - ∑ γ ∈ PolynomialRingsNs6 (z - 2) δ' D,
              (∑ α : MatrixLinearStruct356 J δ', ψ J' α (t u) * Φ α γ (t u)) * prodDef_112 x lam u γ =
            prodDef_112 x lam u h_det_ne_zero_hyp_26 * (prodDef_112 x lam u a0 -
                ∑ α : MatrixLinearStruct356 J δ', ψ J' α (t u) * prodDef_112 x lam u α.1) +
              ∑ α : MatrixLinearStruct356 J δ', ψ J' α (t u) * (prodDef_112 x lam u (h_det_ne_zero_hyp_26 + α.1) -
                ∑ γ ∈ PolynomialRingsNs6 (z - 2) δ' D, Φ α γ (t u) * prodDef_112 x lam u γ) := by
          rw [e1, e2, h_step_hyp_21052]
          ring
        rw [coreArithmeticDef_2274]
        have hA : ‖prodDef_112 x lam u h_det_ne_zero_hyp_26 * (prodDef_112 x lam u a0 -
            ∑ α : MatrixLinearStruct356 J δ', ψ J' α (t u) * prodDef_112 x lam u α.1)‖ ≤
            T ^ (∑ j, h_det_ne_zero_hyp_26 j) * (2 * m * η * T ^ δ') := by
          rw [norm_mul]
          exact mul_le_mul (hy u hu h_det_ne_zero_hyp_26) (h_norm_mem_hyp_6 J' u hu) (norm_nonneg _) (pow_nonneg (hT u hu) _)
        have hB : ‖∑ α : MatrixLinearStruct356 J δ', ψ J' α (t u) * (prodDef_112 x lam u (h_det_ne_zero_hyp_26 + α.1) -
            ∑ γ ∈ PolynomialRingsNs6 (z - 2) δ' D, Φ α γ (t u) * prodDef_112 x lam u γ)‖ ≤
            1 / 2 * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) := by
          calc _ ≤ ∑ α : MatrixLinearStruct356 J δ', ‖ψ J' α (t u)‖ * ‖prodDef_112 x lam u (h_det_ne_zero_hyp_26 + α.1) -
                ∑ γ ∈ PolynomialRingsNs6 (z - 2) δ' D, Φ α γ (t u) * prodDef_112 x lam u γ‖ :=
                (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
            _ ≤ ∑ α : MatrixLinearStruct356 J δ', ‖ψ J' α (t u)‖ * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) :=
                Finset.sum_le_sum fun α _ =>
                  mul_le_mul_of_nonneg_left (h_step_hyp_17968 α u hu) (norm_nonneg _)
            _ = (∑ α : MatrixLinearStruct356 J δ', ‖ψ J' α (t u)‖) * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) := by
                rw [Finset.sum_mul]
            _ ≤ 1 / 2 * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) :=
                mul_le_mul_of_nonneg_right (h_eq_hyp_188 J' (t u) hq) (h_lt_hyp_346 u hu n)
        have deriv_coeff_nat_deg_le_lem_6 : T ^ (∑ j, h_det_ne_zero_hyp_26 j) * T ^ δ' = T ^ D := by rw [← pow_add, h_le_hyp_8336]
        calc _ ≤ _ := norm_add_le _ _
          _ ≤ T ^ (∑ j, h_det_ne_zero_hyp_26 j) * (2 * m * η * T ^ δ') +
              1 / 2 * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) := add_le_add hA hB
          _ = ((1 / 2 : ℝ) ^ (n + 1) + 4 * m * η) * T ^ D := by
              rw [pow_succ]
              linear_combination (2 * (m : ℝ) * η) * deriv_coeff_nat_deg_le_lem_6

theorem combinatorics_graph_eq_lem_5660 (J : Finset (Fin 8)) (matrix_eq_zero_lem_168 : J.Nonempty) (d : ℕ) : Nonempty (MatrixLinearStruct356 J d) := by
  obtain ⟨j, hj⟩ := matrix_eq_zero_lem_168
  refine ⟨⟨Pi.single j d, ?_⟩⟩
  simp only [IsMatrixLinearEqZeroPred6, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
  refine ⟨by simp, fun i hi => ?_⟩
  have : i ≠ j := fun h => hi (h ▸ hj)
  simp [this]

theorem card_sum_le_lem_50 (k : ℕ) : Fintype.card (CardStruct152 k) ≤ 256 :=
  (Fintype.card_subtype_le _).trans (by simp [Fintype.card_finset])

theorem combinatorics_graph_le_of_sum_lem_2 (δ' : ℕ) (α : Fin 8 → ℕ) (hα : ∑ j, α j = δ') :
    (ω δ' α : ℝ) ≤ δ' * ((δ' : ℝ) + 1) ^ 7 := by
  have h : ω δ' α ≤ δ' * (δ' + 1) ^ 7 := by
    unfold ω
    rw [← hα, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
    exact Nat.pow_le_pow_right (by omega) (by have := j.isLt; omega)
  exact_mod_cast h

theorem exp_prop_of_prod_lem (δ' : ℕ) (s : ℝ) (α : Fin 8 → ℕ) :
    Real.exp ((ω δ' α : ℝ) * s) = ∏ j : Fin 8, (Real.exp (s * ((δ' : ℝ) + 1) ^ (j : ℕ))) ^ (α j) := by
  simp_rw [← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  congr 1
  unfold ω
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem prod_eq_lem_14 (x : Fin 8 → ℤ) (lam : Fin 8 → ℝ) (val_fld_4140 : ∀ j, lam j ≠ 0) (u : ℂ)
    (matrixDef_400 : ℂ → Fin 8 → ℤ) (hx : matrixDef_400 u = x) (α : Fin 8 → ℕ) :
    prodDef_94 x α = ((∏ j, lam j ^ α j : ℝ) : ℂ) * prodDef_112 matrixDef_400 lam u α := by
  unfold prodDef_94 prodDef_112
  rw [hx, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.ofReal_pow, ← mul_pow]
  congr 1
  have : (lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (val_fld_4140 j)
  field_simp

end PolynomialRingsNs360.H.CombinatoricsGraphNs906

namespace PolynomialRingsNs360.H

open Metric Finset

theorem combinatorics_graph_eq_lem_1832 (h_step_hyp_61992 : IsMatrixLinearLePred120) : PolynomialRingsNs1640 := by
  classical
  intro δ' m prop_fld_1140
  set P : ℕ := 256 * m ^ 2 with hP
  set L : ℝ := 8 * ((m : ℝ) + 1) with h_log_abs_hyp_20
  set S : ℝ := 3 * (P : ℝ) * Real.log L with h_step_hyp_43226
  set W : ℝ := Real.exp (S * ((δ' : ℝ) * ((δ' : ℝ) + 1) ^ 7)) with h_eq_hyp_5796
  have hL : 1 < L := by rw [h_log_abs_hyp_20]; have := m.cast_nonneg (α := ℝ); linarith
  have h_log_abs_hyp_6 : 0 < Real.log L := Real.log_pos hL
  have hS0 : 0 ≤ S := by rw [h_step_hyp_43226]; positivity
  have val_fld_3716 : 1 ≤ W := Real.one_le_exp (by positivity)
  have h_lt_hyp_184 : 0 < 1 / (80 * ((m : ℝ) + 1) * W) := by positivity
  refine ⟨Real.exp (S * ((δ' : ℝ) + 1) ^ 7), 1 / (80 * ((m : ℝ) + 1) * W),
    Real.one_le_exp (by positivity), h_lt_hyp_184, ?_⟩
  intro z x T U c r η t ch hz3 h_le_hyp_11242 hm h_step_hyp_16180 hrel h_mem_hyp_1784 hr
  obtain ⟨matrix_linear_mem_lem_1702, h_step_hyp_16552, h_step_hyp_27886, h_mem_hyp_4310, h_step_hyp_54582⟩ := h_mem_hyp_1784
  have coeff_ne_zero_of_val_lem : ∀ J' : CardStruct152 (z - 1), Nonempty (MatrixLinearStruct356 J'.1 δ') := fun J' =>
    CombinatoricsGraphNs906.combinatorics_graph_eq_lem_5660 J'.1 (by rw [← Finset.card_pos, J'.2]; omega) δ'
  have h_step_hyp_13578 : ∀ (J' : CardStruct152 (z - 1)) (α : MatrixLinearStruct356 J'.1 δ'), ∑ j, α.1 j = δ' := fun J' α =>
    Finset.Nat.mem_antidiagonalTuple.1 (Finset.mem_filter.1 α.2).1
  have hinj : ∀ J' : CardStruct152 (z - 1),
      Function.Injective (fun α : MatrixLinearStruct356 J'.1 δ' => ((ω δ' α.1 : ℕ) : ℤ)) := by
    intro J' a b hab
    have h1 : ω δ' a.1 = ω δ' b.1 := Nat.cast_injective (R := ℤ) hab
    have hb : ∀ (α : MatrixLinearStruct356 J'.1 δ') (j : Fin 8), α.1 j ≤ δ' := fun α j => by
      have h2 := h_step_hyp_13578 J' α
      have h3 := Finset.single_le_sum (f := fun i => α.1 i) (fun i _ => Nat.zero_le _)
        (Finset.mem_univ j)
      omega
    exact Subtype.ext (h_step_hyp_61992 δ' a.1 b.1 (hb a) (hb b) h1)
  have h_sum_hyp_22 : ∑ J' : CardStruct152 (z - 1), Fintype.card (MatrixLinearStruct356 J'.1 δ') ^ 2 ≤ P := by
    calc ∑ J' : CardStruct152 (z - 1), Fintype.card (MatrixLinearStruct356 J'.1 δ') ^ 2
        ≤ ∑ _J' : CardStruct152 (z - 1), m ^ 2 := Finset.sum_le_sum fun J' _ => Nat.pow_le_pow_left (hm J') 2
      _ = Fintype.card (CardStruct152 (z - 1)) * m ^ 2 := by rw [Finset.sum_const, smul_eq_mul]; rfl
      _ ≤ 256 * m ^ 2 := Nat.mul_le_mul_right _ (CombinatoricsGraphNs906.card_sum_le_lem_50 _)
  obtain ⟨i, h_mem_hyp_1152, h_step_hyp_58940⟩ := PolynomialRingsNs360.A.core_arithmetic_eq_lem_16336 (CardStruct152 (z - 1)) (fun J' => MatrixLinearStruct356 J'.1 δ')
    (fun J' α => ‖ch J' 0 α‖) (fun J' α => ((ω δ' α.1 : ℕ) : ℤ)) L P 0
    (fun _ _ => norm_nonneg _) hinj hL h_sum_hyp_22
  set s : ℝ := 0 + 3 * (i : ℝ) * Real.log L with h_step_hyp_2560
  have hs0 : 0 ≤ s := by rw [h_step_hyp_2560]; positivity
  have hsS : s ≤ S := by
    rw [h_step_hyp_2560, h_step_hyp_43226, zero_add]
    have : (i : ℝ) ≤ P := by exact_mod_cast h_mem_hyp_1152
    gcongr
  obtain ⟨lam, h_step_hyp_52304⟩ : ∃ f : Fin 8 → ℝ, f = fun j : Fin 8 => Real.exp (s * ((δ' : ℝ) + 1) ^ (j : ℕ)) :=
    ⟨_, rfl⟩
  have h_le_hyp_9244 : ∀ j, 1 ≤ lam j := fun j => by
    rw [h_step_hyp_52304]; exact Real.one_le_exp (mul_nonneg hs0 (by positivity))
  refine ⟨lam, fun j => ⟨h_le_hyp_9244 j, ?_⟩, ?_⟩
  · rw [h_step_hyp_52304]
    refine Real.exp_le_exp.2 (mul_le_mul hsS ?_ (by positivity) hS0)
    exact pow_le_pow_right₀ (by linarith [(δ'.cast_nonneg : (0 : ℝ) ≤ δ')])
      (by have := j.isLt; omega)
  obtain ⟨wt, h_step_hyp_45590⟩ : ∃ f : (Fin 8 → ℕ) → ℝ, f = fun α => Real.exp ((ω δ' α : ℝ) * s) :=
    ⟨_, rfl⟩
  have h_le_hyp_13788 : ∀ α, 1 ≤ wt α := fun α => by
    rw [h_step_hyp_45590]; exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hs0)
  have h_step_hyp_52738 : ∀ (J' : CardStruct152 (z - 1)) (α : MatrixLinearStruct356 J'.1 δ'), wt α.1 ≤ W := by
    intro J' α
    rw [h_step_hyp_45590]
    refine Real.exp_le_exp.2 ?_
    rw [mul_comm S]
    exact mul_le_mul (CombinatoricsGraphNs906.combinatorics_graph_le_of_sum_lem_2 δ' α.1 (h_step_hyp_13578 J' α)) hsS hs0 (by positivity)
  have hxw : ∀ u (α : Fin 8 → ℕ), prodDef_94 (x u) α = (wt α : ℂ) * prodDef_112 x lam u α := by
    intro u α
    rw [CombinatoricsGraphNs906.prod_eq_lem_14 (x u) lam (fun j => by linarith [h_le_hyp_9244 j]) u x rfl α, h_step_hyp_45590]
    simp only
    rw [CombinatoricsGraphNs906.exp_prop_of_prod_lem δ' s α, h_step_hyp_52304]
  have hg : ∀ J' : CardStruct152 (z - 1), ∃ k : MatrixLinearStruct356 J'.1 δ', ∀ l, l ≠ k →
      L * ‖ch J' 0 l‖ * Real.exp ((((ω δ' l.1 : ℕ) : ℤ) : ℝ) * s) ≤
        ‖ch J' 0 k‖ * Real.exp ((((ω δ' k.1 : ℕ) : ℤ) : ℝ) * s) := fun J' => h_step_hyp_58940 J'
  choose α0 hα0 using hg
  have hst := fun J' : CardStruct152 (z - 1) => CombinatoricsGraphNs906.matrix_linear_eq_lem_192 m (hm J') (ch J') (h_step_hyp_16552 J') (h_step_hyp_27886 J')
    (h_mem_hyp_4310 J') (fun α => wt α.1) W (fun α => h_le_hyp_13788 α.1) (h_step_hyp_52738 J') (α0 J')
    (fun α hα => by
      have h := hα0 J' α hα
      simp only [Int.cast_natCast] at h
      rw [h_log_abs_hyp_20] at h
      rw [h_step_hyp_45590]
      exact h)
    _ le_rfl
  choose ψ h_diff_on_diff_hyp_28 h_eq_hyp_188 h_norm_mem_hyp_6 using hst
  have ht : ∀ u ∈ U, t u ∈ ball (0 : ℂ) (1 / (80 * ((m : ℝ) + 1) * W)) := fun u hu =>
    mem_ball_zero_iff.2 (lt_of_le_of_lt ((matrix_linear_mem_lem_1702 u hu).trans hr) (half_lt_self h_lt_hyp_184))
  have hT : ∀ u ∈ U, 0 ≤ T := fun u hu => (abs_nonneg _).trans (h_step_hyp_16180 u hu 0)
  have hη : ∀ u ∈ U, 0 ≤ η := by
    intro u hu
    obtain ⟨J, -, matrix_eq_zero_lem_168⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 8)))
      (n := z - 1) (by simp; omega)
    obtain ⟨l, hl⟩ := h_step_hyp_54582 u hu ⟨J, matrix_eq_zero_lem_168⟩
    exact (norm_nonneg _).trans hl
  have hy : ∀ u ∈ U, ∀ β, ‖prodDef_112 x lam u β‖ ≤ T ^ (∑ j, β j) := by
    intro u hu β
    refine CombinatoricsGraphNs906.norm_sum_prod_le_lem_2 _ T (fun j => ?_) β
    rw [norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg (by linarith [h_le_hyp_9244 j])]
    exact (div_le_self (abs_nonneg _) (h_le_hyp_9244 j)).trans (h_step_hyp_16180 u hu j)
  have hxb : ∀ u ∈ U, ∀ β, ‖prodDef_94 (x u) β‖ ≤ T ^ (∑ j, β j) := by
    intro u hu β
    refine CombinatoricsGraphNs906.norm_sum_prod_le_lem_2 _ T (fun j => ?_) β
    rw [Complex.norm_intCast]
    exact h_step_hyp_16180 u hu j
  have h_step_hyp_54786 : ∀ (J' : CardStruct152 (z - 1)), ∀ u ∈ U,
      ‖prodDef_112 x lam u (α0 J').1 - ∑ α, ψ J' α (t u) * prodDef_112 x lam u α.1‖ ≤ 2 * m * η * T ^ δ' := by
    intro J' u hu
    have h1 := h_norm_mem_hyp_6 J' (t u) (ht u hu) (fun α => prodDef_112 x lam u α.1)
    obtain ⟨l, hl⟩ := h_step_hyp_54582 u hu J'
    have h_sum_mem_hyp_86 := hrel J' u hu
    have h2 : ∑ α : MatrixLinearStruct356 J'.1 δ', ch J' (t u) α * (wt α.1 : ℂ) * prodDef_112 x lam u α.1 =
        ∑ α : MatrixLinearStruct356 J'.1 δ', (ch J' (t u) α - l * c J' u α) * prodDef_94 (x u) α.1 := by
      have h3 : ∑ α : MatrixLinearStruct356 J'.1 δ', l * c J' u α * prodDef_94 (x u) α.1 = 0 := by
        rw [← mul_zero l, ← h_sum_mem_hyp_86, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, h3, sub_zero]
      exact Finset.sum_congr rfl fun α _ => by rw [hxw]; ring
    have h4 : ‖∑ α : MatrixLinearStruct356 J'.1 δ', (ch J' (t u) α - l * c J' u α) * prodDef_94 (x u) α.1‖ ≤
        m * η * T ^ δ' := by
      calc _ ≤ ∑ α : MatrixLinearStruct356 J'.1 δ', ‖ch J' (t u) α - l * c J' u α‖ * ‖prodDef_94 (x u) α.1‖ :=
            (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
        _ ≤ ∑ _α : MatrixLinearStruct356 J'.1 δ', η * T ^ δ' := Finset.sum_le_sum fun α _ => by
            refine mul_le_mul ?_ ?_ (norm_nonneg _) (hη u hu)
            · calc ‖ch J' (t u) α - l * c J' u α‖ = ‖(l • c J' u - ch J' (t u)) α‖ := by
                    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, norm_sub_rev]
                _ ≤ ‖l • c J' u - ch J' (t u)‖ := norm_le_pi_norm _ α
                _ ≤ η := hl
            · have h5 := hxb u hu α.1
              rwa [h_step_hyp_13578 J' α] at h5
        _ = Fintype.card (MatrixLinearStruct356 J'.1 δ') * (η * T ^ δ') := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ ≤ m * (η * T ^ δ') := mul_le_mul_of_nonneg_right (by exact_mod_cast hm J')
            (mul_nonneg (hη u hu) (pow_nonneg (hT u hu) _))
        _ = m * η * T ^ δ' := by ring
    rw [h2] at h1
    linarith
  intro D n' β hβ
  exact CombinatoricsGraphNs906.propIndicator z δ' m hz3 x lam T η _ U t α0 ψ h_diff_on_diff_hyp_28 h_eq_hyp_188 h_step_hyp_54786 ht hT hη hy D n' β hβ

end PolynomialRingsNs360.H
