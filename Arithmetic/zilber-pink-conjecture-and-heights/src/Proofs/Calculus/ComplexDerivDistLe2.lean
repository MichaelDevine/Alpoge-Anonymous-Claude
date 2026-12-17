import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet119
import Proofs.General.ExpLogCardLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.H.ComplexDerivNs19

open Metric Finset


theorem aux_sym_302 {κ : Type} [Fintype κ] (m : ℕ) (hm : Fintype.card κ ≤ m) (ch : ℂ → κ → ℂ)
    (hd : DifferentiableOn ℂ ch (ball 0 1)) (hb : ∀ q ∈ ball (0 : ℂ) 1, ‖ch q‖ ≤ 2)
    (h0 : ‖ch 0‖ = 1) (wt : κ → ℝ) (W : ℝ) (hw1 : ∀ α, 1 ≤ wt α) (h_step_16462 : ∀ α, wt α ≤ W)
    (α0 : κ)
    (hdom : ∀ α, α ≠ α0 → 8 * ((m : ℝ) + 1) * ‖ch 0 α‖ * wt α ≤ ‖ch 0 α0‖ * wt α0)
    (ρ : ℝ) (hρ : ρ ≤ 1 / (80 * ((m : ℝ) + 1) * W)) :
    ∃ ψ : κ → ℂ → ℂ, (∀ α, DifferentiableOn ℂ (ψ α) (ball 0 ρ)) ∧
      (∀ q ∈ ball (0 : ℂ) ρ, ∑ α, ‖ψ α q‖ ≤ 1 / 2) ∧
      ∀ q ∈ ball (0 : ℂ) ρ, ∀ Y : κ → ℂ,
        ‖Y α0 - ∑ α, ψ α q * Y α‖ ≤ 2 * ‖∑ α, ch q α * (wt α : ℂ) * Y α‖ := by
  classical
  set m' : ℝ := (m : ℝ) + 1 with hm'
  have h_step_18440 : 1 ≤ m' := by rw [hm']; have := m.cast_nonneg (α := ℝ); linarith
  have aux_sym_6200 : 1 ≤ W := (hw1 α0).trans (h_step_16462 α0)
  have h_step_30767 : 0 < W := by linarith
  have h_step_36804 : ρ ≤ 1 := by
    refine hρ.trans ?_
    rw [div_le_one (by positivity)]
    nlinarith
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball h_step_36804
  set M : ℝ := ‖ch 0 α0‖ * wt α0 with hM
  have h_step_41736 : ∀ α, α ≠ α0 → ‖ch 0 α‖ * wt α ≤ M / (8 * m') := by
    intro α hα
    rw [le_div_iff₀ (by positivity)]
    have := hdom α hα
    linarith
  have aux_sym_7333 : 0 ≤ M := by rw [hM]; exact mul_nonneg (norm_nonneg _) (by linarith [hw1 α0])
  have hM1 : 1 ≤ M := by
    rw [← h0]
    refine (pi_norm_le_iff_of_nonneg aux_sym_7333).2 fun α => ?_
    by_cases hα : α = α0
    · subst hα
      rw [hM]
      exact le_mul_of_one_le_right (norm_nonneg _) (hw1 _)
    · have h1 := h_step_41736 α hα
      have h2 : ‖ch 0 α‖ ≤ ‖ch 0 α‖ * wt α := le_mul_of_one_le_right (norm_nonneg _) (hw1 _)
      have h3 : M / (8 * m') ≤ M := div_le_self aux_sym_7333 (by nlinarith)
      linarith
  have h_step_47269 : ∀ q ∈ ball (0 : ℂ) 1, ∀ α, ‖ch q α - ch 0 α‖ ≤ 3 * ‖q‖ := by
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
  have h_step_18966 : ∀ q ∈ ball (0 : ℂ) ρ, ∀ α,
      ‖ch q α * (wt α : ℂ) - ch 0 α * (wt α : ℂ)‖ ≤ 1 / (20 * m') := by
    intro q hq α
    have aux_sym_1386 := hsub hq
    have h_step_47419 : ‖q‖ < ρ := by simpa using hq
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hw1 α])]
    have h1 := h_step_47269 q aux_sym_1386 α
    calc ‖ch q α - ch 0 α‖ * wt α ≤ (3 * ‖q‖) * W :=
          mul_le_mul h1 (h_step_16462 α) (by linarith [hw1 α]) (by positivity)
      _ ≤ (3 * ρ) * W := by gcongr
      _ ≤ (3 * (1 / (80 * m' * W))) * W := by gcongr
      _ = 3 / (80 * m') := by field_simp
      _ ≤ 1 / (20 * m') := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h_step_34892 : ∀ q ∈ ball (0 : ℂ) ρ, 19 * M / 20 ≤ ‖ch q α0 * (wt α0 : ℂ)‖ := by
    intro q hq
    have h1 := h_step_18966 q hq α0
    have h2 : ‖ch 0 α0 * (wt α0 : ℂ)‖ = M := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hw1 α0])]
    have h3 := norm_sub_norm_le (ch 0 α0 * (wt α0 : ℂ)) (ch q α0 * (wt α0 : ℂ))
    rw [norm_sub_rev] at h3
    have h4 : 1 / (20 * m') ≤ M / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have aux_sym_8976 : ∀ q ∈ ball (0 : ℂ) ρ, ∀ α, α ≠ α0 →
      ‖ch q α * (wt α : ℂ)‖ ≤ 7 * M / (40 * m') := by
    intro q hq α hα
    have h1 := h_step_18966 q hq α
    have h2 : ‖ch 0 α * (wt α : ℂ)‖ ≤ M / (8 * m') := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hw1 α])]
      exact h_step_41736 α hα
    have h3 := norm_le_norm_add_norm_sub' (ch q α * (wt α : ℂ)) (ch 0 α * (wt α : ℂ))
    have h4 : 1 / (20 * m') ≤ M / (20 * m') := by gcongr
    have h5 : M / (8 * m') + M / (20 * m') = 7 * M / (40 * m') := by field_simp; ring
    linarith
  have aux_sym_8036 : ∀ q ∈ ball (0 : ℂ) ρ, ch q α0 * (wt α0 : ℂ) ≠ 0 := by
    intro q hq h
    have := h_step_34892 q hq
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
      exact ((hc α).neg).div (hc α0) (fun q hq => aux_sym_8036 q hq)
  · intro q hq
    have h_step_12338 : ∀ α, ‖(if α = α0 then (0 : ℂ) else
        -(ch q α * (wt α : ℂ)) / (ch q α0 * (wt α0 : ℂ)))‖ ≤ 1 / (2 * m') := by
      intro α
      by_cases hα : α = α0
      · simp only [hα, if_true, norm_zero]; positivity
      · simp only [hα, if_false]
        rw [norm_div, norm_neg, div_le_iff₀ (by linarith [h_step_34892 q hq])]
        have h1 := aux_sym_8976 q hq α hα
        have h2 := h_step_34892 q hq
        calc ‖ch q α * (wt α : ℂ)‖ ≤ 7 * M / (40 * m') := h1
          _ ≤ 1 / (2 * m') * (19 * M / 20) := by
              rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          _ ≤ 1 / (2 * m') * ‖ch q α0 * (wt α0 : ℂ)‖ := by gcongr
    calc ∑ α, ‖(if α = α0 then (0 : ℂ) else
          -(ch q α * (wt α : ℂ)) / (ch q α0 * (wt α0 : ℂ)))‖
        ≤ ∑ _α : κ, 1 / (2 * m') := Finset.sum_le_sum fun α _ => h_step_12338 α
      _ = Fintype.card κ * (1 / (2 * m')) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ m' * (1 / (2 * m')) := by
          gcongr
          have : (Fintype.card κ : ℝ) ≤ m := by exact_mod_cast hm
          linarith
      _ = 1 / 2 := by field_simp
  · intro q hq Y
    set d0 := ch q α0 * (wt α0 : ℂ) with aux_sym_6653
    have h_step_15423 : d0 ≠ 0 := aux_sym_8036 q hq
    have h_step_2030 : d0 * (Y α0 - ∑ α, (if α = α0 then (0 : ℂ) else
        -(ch q α * (wt α : ℂ)) / d0) * Y α) = ∑ α, ch q α * (wt α : ℂ) * Y α := by
      have h_step_55675 : ∀ α, d0 * ((if α = α0 then (0 : ℂ) else -(ch q α * (wt α : ℂ)) / d0) * Y α)
          = (if α = α0 then d0 * Y α else 0) - ch q α * (wt α : ℂ) * Y α := by
        intro α
        by_cases hα : α = α0
        · subst hα; simp [aux_sym_6653]
        · simp only [hα, if_false]; field_simp; ring
      rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl (fun α _ => h_step_55675 α),
        Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ α0, if_pos (Finset.mem_univ _)]
      ring
    have hnorm : ‖d0‖ * ‖Y α0 - ∑ α, (if α = α0 then (0 : ℂ) else
        -(ch q α * (wt α : ℂ)) / d0) * Y α‖ = ‖∑ α, ch q α * (wt α : ℂ) * Y α‖ := by
      rw [← norm_mul, h_step_2030]
    have h1 := h_step_34892 q hq
    have h2 : (1 : ℝ) / 2 ≤ ‖d0‖ := by rw [← aux_sym_6653] at h1; linarith
    set E := ‖Y α0 - ∑ α, (if α = α0 then (0 : ℂ) else
        -(ch q α * (wt α : ℂ)) / d0) * Y α‖
    have h_step_4308 : 0 ≤ E := norm_nonneg _
    nlinarith

theorem eq_of_complex_lem_629 (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (u : ℂ) (a b : Fin 8 → ℕ) :
    complexProdDef_17 x lam u (a + b) = complexProdDef_17 x lam u a * complexProdDef_17 x lam u b := by
  simp only [complexProdDef_17, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem norm_sum_le_of_complex_lem_17 (a : Fin 8 → ℂ) (T : ℝ) (h : ∀ j, ‖a j‖ ≤ T) (β : Fin 8 → ℕ) :
    ‖∏ j, a j ^ β j‖ ≤ T ^ (∑ j, β j) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h j) _

theorem aux_sym_294 (z δ' m : ℕ) (hz : 3 ≤ z) (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (T η ρ : ℝ)
    (U : Set ℂ) (t : ℂ → ℂ)
    (α0 : (J' : finsetCardDef_90 (z - 1)) → finsetDef_436 J'.1 δ') (ψ : (J' : finsetCardDef_90 (z - 1)) → finsetDef_436 J'.1 δ' → ℂ → ℂ)
    (h_step_32322 : ∀ J' α, DifferentiableOn ℂ (ψ J' α) (ball 0 ρ))
    (h_step_1255 : ∀ J', ∀ w ∈ ball (0 : ℂ) ρ, ∑ α, ‖ψ J' α w‖ ≤ 1 / 2)
    (h_step_17533 : ∀ J', ∀ u ∈ U, ‖complexProdDef_17 x lam u (α0 J').1 - ∑ α, ψ J' α (t u) * complexProdDef_17 x lam u α.1‖ ≤
      2 * m * η * T ^ δ')
    (ht : ∀ u ∈ U, t u ∈ ball (0 : ℂ) ρ) (hT : ∀ u ∈ U, 0 ≤ T) (hη : ∀ u ∈ U, 0 ≤ η)
    (hy : ∀ u ∈ U, ∀ β, ‖complexProdDef_17 x lam u β‖ ≤ T ^ (∑ j, β j)) (D : ℕ) :
    ∀ n' : ℕ, ∀ β ∈ Finset.Nat.antidiagonalTuple 8 D, ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
      (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 ρ)) ∧
      (∀ w ∈ ball (0 : ℂ) ρ, ∑ γ ∈ aux_sym_22 (z - 2) δ' D, ‖φ γ w‖ ≤ 1) ∧
      ∀ u ∈ U, ‖complexProdDef_17 x lam u β - ∑ γ ∈ aux_sym_22 (z - 2) δ' D, φ γ (t u) * complexProdDef_17 x lam u γ‖ ≤
        ((1 / 2 : ℝ) ^ n' + 4 * m * η) * T ^ D := by
  classical
  have h_step_8789 : ∀ u ∈ U, ∀ n : ℕ, 0 ≤ ((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D := fun u hu n =>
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
    by_cases h_step_23599 : β ∈ aux_sym_22 (z - 2) δ' D
    · refine ⟨fun γ _ => if γ = β then 1 else 0, fun γ => differentiableOn_const _,
        fun w _ => ?_, fun u hu => ?_⟩
      · have h1 : ∀ γ, ‖(if γ = β then (1 : ℂ) else 0)‖ = if γ = β then (1 : ℝ) else 0 := by
          intro γ; split_ifs <;> simp
        rw [Finset.sum_congr rfl (fun γ _ => h1 γ), Finset.sum_ite_eq', if_pos h_step_23599]
      · simp only [ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq', if_pos h_step_23599, sub_self, norm_zero]
        exact h_step_8789 u hu _
    · have hcard : z - 1 ≤ (Finset.univ.filter (fun j => δ' ≤ β j)).card := by
        simp only [aux_sym_22, Finset.mem_filter, not_and, not_le] at h_step_23599
        have := h_step_23599 hβ
        omega
      obtain ⟨J, h_step_1327, h_step_27550⟩ := Finset.exists_subset_card_eq hcard
      let J' : finsetCardDef_90 (z - 1) := ⟨J, h_step_27550⟩
      have h_step_11982 : ∀ α : finsetDef_436 J δ', ∑ j, α.1 j = δ' := fun α =>
        Finset.Nat.mem_antidiagonalTuple.1 (Finset.mem_filter.1 α.2).1
      have hle : ∀ α : finsetDef_436 J δ', ∀ j, α.1 j ≤ β j := by
        intro α j
        by_cases hj : j ∈ J
        · have h1 : α.1 j ≤ ∑ i, α.1 i :=
            Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
          have h2 := (Finset.mem_filter.1 (h_step_1327 hj)).2
          have h3 := h_step_11982 α
          omega
        · rw [(Finset.mem_filter.1 α.2).2 j hj]; exact Nat.zero_le _
      let a0 : Fin 8 → ℕ := (α0 J').1
      let h_step_18614 : Fin 8 → ℕ := fun j => β j - a0 j
      have h_step_9423 : β = h_step_18614 + a0 := funext fun j => by
        have := hle (α0 J') j
        simp only [Pi.add_apply, h_step_18614, a0]
        omega
      have h_step_29846 : ∑ j, h_step_18614 j + δ' = D := by
        rw [← h_step_11982 (α0 J'), ← Finset.sum_add_distrib]
        have h1 : ∀ j, h_step_18614 j + (α0 J').1 j = β j := fun j => by
          have := hle (α0 J') j
          simp only [h_step_18614, a0]
          omega
        rw [Finset.sum_congr rfl (fun j _ => h1 j)]
        exact Finset.Nat.mem_antidiagonalTuple.1 hβ
      have hβ' : ∀ α : finsetDef_436 J δ', h_step_18614 + α.1 ∈ Finset.Nat.antidiagonalTuple 8 D := by
        intro α
        rw [Finset.Nat.mem_antidiagonalTuple]
        simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib, h_step_11982]
        exact h_step_29846
      have h_step_11902 := fun α : finsetDef_436 J δ' => ih (h_step_18614 + α.1) (hβ' α)
      choose Φ h_step_26462 h_step_10210 h_step_15869 using h_step_11902
      refine ⟨fun γ w => ∑ α : finsetDef_436 J δ', ψ J' α w * Φ α γ w, ?_, ?_, ?_⟩
      · intro γ
        exact DifferentiableOn.fun_sum fun α _ => (h_step_32322 J' α).mul (h_step_26462 α γ)
      · intro w hw
        calc ∑ γ ∈ aux_sym_22 (z - 2) δ' D, ‖∑ α : finsetDef_436 J δ', ψ J' α w * Φ α γ w‖
            ≤ ∑ γ ∈ aux_sym_22 (z - 2) δ' D, ∑ α : finsetDef_436 J δ', ‖ψ J' α w‖ * ‖Φ α γ w‖ :=
              Finset.sum_le_sum fun γ _ => (norm_sum_le _ _).trans
                (le_of_eq (Finset.sum_congr rfl fun α _ => norm_mul _ _))
          _ = ∑ α : finsetDef_436 J δ', ‖ψ J' α w‖ * ∑ γ ∈ aux_sym_22 (z - 2) δ' D, ‖Φ α γ w‖ := by
              rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
          _ ≤ ∑ α : finsetDef_436 J δ', ‖ψ J' α w‖ * 1 :=
              Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (h_step_10210 α w hw) (norm_nonneg _)
          _ ≤ 1 := by simp only [mul_one]; linarith [h_step_1255 J' w hw]
      · intro u hu
        have hq := ht u hu
        have h_step_18630 : complexProdDef_17 x lam u β = complexProdDef_17 x lam u h_step_18614 * complexProdDef_17 x lam u a0 := by
          rw [← eq_of_complex_lem_629, ← h_step_9423]
        have e1 : ∑ γ ∈ aux_sym_22 (z - 2) δ' D, (∑ α : finsetDef_436 J δ', ψ J' α (t u) * Φ α γ (t u)) *
              complexProdDef_17 x lam u γ =
            ∑ α : finsetDef_436 J δ', ψ J' α (t u) *
              ∑ γ ∈ aux_sym_22 (z - 2) δ' D, Φ α γ (t u) * complexProdDef_17 x lam u γ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => by ring
        have e2 : ∑ α : finsetDef_436 J δ', ψ J' α (t u) * (complexProdDef_17 x lam u (h_step_18614 + α.1) -
              ∑ γ ∈ aux_sym_22 (z - 2) δ' D, Φ α γ (t u) * complexProdDef_17 x lam u γ) =
            complexProdDef_17 x lam u h_step_18614 * ∑ α : finsetDef_436 J δ', ψ J' α (t u) * complexProdDef_17 x lam u α.1 -
              ∑ α : finsetDef_436 J δ', ψ J' α (t u) *
                ∑ γ ∈ aux_sym_22 (z - 2) δ' D, Φ α γ (t u) * complexProdDef_17 x lam u γ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [eq_of_complex_lem_629]
          ring
        have aux_sym_8526 : complexProdDef_17 x lam u β - ∑ γ ∈ aux_sym_22 (z - 2) δ' D,
              (∑ α : finsetDef_436 J δ', ψ J' α (t u) * Φ α γ (t u)) * complexProdDef_17 x lam u γ =
            complexProdDef_17 x lam u h_step_18614 * (complexProdDef_17 x lam u a0 -
                ∑ α : finsetDef_436 J δ', ψ J' α (t u) * complexProdDef_17 x lam u α.1) +
              ∑ α : finsetDef_436 J δ', ψ J' α (t u) * (complexProdDef_17 x lam u (h_step_18614 + α.1) -
                ∑ γ ∈ aux_sym_22 (z - 2) δ' D, Φ α γ (t u) * complexProdDef_17 x lam u γ) := by
          rw [e1, e2, h_step_18630]
          ring
        rw [aux_sym_8526]
        have hA : ‖complexProdDef_17 x lam u h_step_18614 * (complexProdDef_17 x lam u a0 -
            ∑ α : finsetDef_436 J δ', ψ J' α (t u) * complexProdDef_17 x lam u α.1)‖ ≤
            T ^ (∑ j, h_step_18614 j) * (2 * m * η * T ^ δ') := by
          rw [norm_mul]
          exact mul_le_mul (hy u hu h_step_18614) (h_step_17533 J' u hu) (norm_nonneg _) (pow_nonneg (hT u hu) _)
        have hB : ‖∑ α : finsetDef_436 J δ', ψ J' α (t u) * (complexProdDef_17 x lam u (h_step_18614 + α.1) -
            ∑ γ ∈ aux_sym_22 (z - 2) δ' D, Φ α γ (t u) * complexProdDef_17 x lam u γ)‖ ≤
            1 / 2 * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) := by
          calc _ ≤ ∑ α : finsetDef_436 J δ', ‖ψ J' α (t u)‖ * ‖complexProdDef_17 x lam u (h_step_18614 + α.1) -
                ∑ γ ∈ aux_sym_22 (z - 2) δ' D, Φ α γ (t u) * complexProdDef_17 x lam u γ‖ :=
                (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
            _ ≤ ∑ α : finsetDef_436 J δ', ‖ψ J' α (t u)‖ * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) :=
                Finset.sum_le_sum fun α _ =>
                  mul_le_mul_of_nonneg_left (h_step_15869 α u hu) (norm_nonneg _)
            _ = (∑ α : finsetDef_436 J δ', ‖ψ J' α (t u)‖) * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) := by
                rw [Finset.sum_mul]
            _ ≤ 1 / 2 * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) :=
                mul_le_mul_of_nonneg_right (h_step_1255 J' (t u) hq) (h_step_8789 u hu n)
        have aux_sym_5406 : T ^ (∑ j, h_step_18614 j) * T ^ δ' = T ^ D := by rw [← pow_add, h_step_29846]
        calc _ ≤ _ := norm_add_le _ _
          _ ≤ T ^ (∑ j, h_step_18614 j) * (2 * m * η * T ^ δ') +
              1 / 2 * (((1 / 2 : ℝ) ^ n + 4 * m * η) * T ^ D) := add_le_add hA hB
          _ = ((1 / 2 : ℝ) ^ (n + 1) + 4 * m * η) * T ^ D := by
              rw [pow_succ]
              linear_combination (2 * (m : ℝ) * η) * aux_sym_5406

theorem nonempty_of_finset_lem_7 (J : Finset (Fin 8)) (aux_sym_5952 : J.Nonempty) (d : ℕ) : Nonempty (finsetDef_436 J d) := by
  obtain ⟨j, hj⟩ := aux_sym_5952
  refine ⟨⟨Pi.single j d, ?_⟩⟩
  simp only [finsetDef_62, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
  refine ⟨by simp, fun i hi => ?_⟩
  have : i ≠ j := fun h => hi (h ▸ hj)
  simp [this]

theorem card_le_lem_117 (k : ℕ) : Fintype.card (finsetCardDef_90 k) ≤ 256 :=
  (Fintype.card_subtype_le _).trans (by simp [Fintype.card_finset])

theorem aux_le_lem_2152 (δ' : ℕ) (α : Fin 8 → ℕ) (hα : ∑ j, α j = δ') :
    (ω δ' α : ℝ) ≤ δ' * ((δ' : ℝ) + 1) ^ 7 := by
  have h : ω δ' α ≤ δ' * (δ' + 1) ^ 7 := by
    unfold ω
    rw [← hα, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
    exact Nat.pow_le_pow_right (by omega) (by have := j.isLt; omega)
  exact_mod_cast h

theorem exp_prod_eq_lem_2 (δ' : ℕ) (s : ℝ) (α : Fin 8 → ℕ) :
    Real.exp ((ω δ' α : ℝ) * s) = ∏ j : Fin 8, (Real.exp (s * ((δ' : ℝ) + 1) ^ (j : ℕ))) ^ (α j) := by
  simp_rw [← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  congr 1
  unfold ω
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem complex_prod_eq_lem (x : Fin 8 → ℤ) (lam : Fin 8 → ℝ) (aux_sym_6910 : ∀ j, lam j ≠ 0) (u : ℂ)
    (aux_sym_4166 : ℂ → Fin 8 → ℤ) (hx : aux_sym_4166 u = x) (α : Fin 8 → ℕ) :
    aux_decl_790 x α = ((∏ j, lam j ^ α j : ℝ) : ℂ) * complexProdDef_17 aux_sym_4166 lam u α := by
  unfold aux_decl_790 complexProdDef_17
  rw [hx, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.ofReal_pow, ← mul_pow]
  congr 1
  have : (lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (aux_sym_6910 j)
  field_simp

end aux_sym_1422.H.ComplexDerivNs19

namespace aux_sym_1422.H

open Metric Finset

theorem aux_lem_10256 (h_step_54887 : auxDef_10562) : aux_sym_7683 := by
  classical
  intro δ' m aux_sym_5513
  set P : ℕ := 256 * m ^ 2 with hP
  set L : ℝ := 8 * ((m : ℝ) + 1) with h_step_47527
  set S : ℝ := 3 * (P : ℝ) * Real.log L with h_step_38171
  set W : ℝ := Real.exp (S * ((δ' : ℝ) * ((δ' : ℝ) + 1) ^ 7)) with h_step_33335
  have hL : 1 < L := by rw [h_step_47527]; have := m.cast_nonneg (α := ℝ); linarith
  have h_step_19180 : 0 < Real.log L := Real.log_pos hL
  have hS0 : 0 ≤ S := by rw [h_step_38171]; positivity
  have aux_sym_6200 : 1 ≤ W := Real.one_le_exp (by positivity)
  have h_step_4685 : 0 < 1 / (80 * ((m : ℝ) + 1) * W) := by positivity
  refine ⟨Real.exp (S * ((δ' : ℝ) + 1) ^ 7), 1 / (80 * ((m : ℝ) + 1) * W),
    Real.one_le_exp (by positivity), h_step_4685, ?_⟩
  intro z x T U c r η t ch hz3 h_step_40277 hm h_step_14262 hrel h_step_22216 hr
  obtain ⟨aux_sym_6778, h_step_14576, h_step_24646, h_step_55311, h_step_48337⟩ := h_step_22216
  have aux_sym_8036 : ∀ J' : finsetCardDef_90 (z - 1), Nonempty (finsetDef_436 J'.1 δ') := fun J' =>
    ComplexDerivNs19.nonempty_of_finset_lem_7 J'.1 (by rw [← Finset.card_pos, J'.2]; omega) δ'
  have h_step_11982 : ∀ (J' : finsetCardDef_90 (z - 1)) (α : finsetDef_436 J'.1 δ'), ∑ j, α.1 j = δ' := fun J' α =>
    Finset.Nat.mem_antidiagonalTuple.1 (Finset.mem_filter.1 α.2).1
  have hinj : ∀ J' : finsetCardDef_90 (z - 1),
      Function.Injective (fun α : finsetDef_436 J'.1 δ' => ((ω δ' α.1 : ℕ) : ℤ)) := by
    intro J' a b hab
    have h1 : ω δ' a.1 = ω δ' b.1 := Nat.cast_injective (R := ℤ) hab
    have hb : ∀ (α : finsetDef_436 J'.1 δ') (j : Fin 8), α.1 j ≤ δ' := fun α j => by
      have h2 := h_step_11982 J' α
      have h3 := Finset.single_le_sum (f := fun i => α.1 i) (fun i _ => Nat.zero_le _)
        (Finset.mem_univ j)
      omega
    exact Subtype.ext (h_step_54887 δ' a.1 b.1 (hb a) (hb b) h1)
  have h_step_4334 : ∑ J' : finsetCardDef_90 (z - 1), Fintype.card (finsetDef_436 J'.1 δ') ^ 2 ≤ P := by
    calc ∑ J' : finsetCardDef_90 (z - 1), Fintype.card (finsetDef_436 J'.1 δ') ^ 2
        ≤ ∑ _J' : finsetCardDef_90 (z - 1), m ^ 2 := Finset.sum_le_sum fun J' _ => Nat.pow_le_pow_left (hm J') 2
      _ = Fintype.card (finsetCardDef_90 (z - 1)) * m ^ 2 := by rw [Finset.sum_const, smul_eq_mul]; rfl
      _ ≤ 256 * m ^ 2 := Nat.mul_le_mul_right _ (ComplexDerivNs19.card_le_lem_117 _)
  obtain ⟨i, h_step_14342, h_step_52168⟩ := aux_sym_1422.A.aux_lem_21158 (finsetCardDef_90 (z - 1)) (fun J' => finsetDef_436 J'.1 δ')
    (fun J' α => ‖ch J' 0 α‖) (fun J' α => ((ω δ' α.1 : ℕ) : ℤ)) L P 0
    (fun _ _ => norm_nonneg _) hinj hL h_step_4334
  set s : ℝ := 0 + 3 * (i : ℝ) * Real.log L with h_step_2211
  have hs0 : 0 ≤ s := by rw [h_step_2211]; positivity
  have hsS : s ≤ S := by
    rw [h_step_2211, h_step_38171, zero_add]
    have : (i : ℝ) ≤ P := by exact_mod_cast h_step_14342
    gcongr
  obtain ⟨lam, h_step_46293⟩ : ∃ f : Fin 8 → ℝ, f = fun j : Fin 8 => Real.exp (s * ((δ' : ℝ) + 1) ^ (j : ℕ)) :=
    ⟨_, rfl⟩
  have h_step_32984 : ∀ j, 1 ≤ lam j := fun j => by
    rw [h_step_46293]; exact Real.one_le_exp (mul_nonneg hs0 (by positivity))
  refine ⟨lam, fun j => ⟨h_step_32984 j, ?_⟩, ?_⟩
  · rw [h_step_46293]
    refine Real.exp_le_exp.2 (mul_le_mul hsS ?_ (by positivity) hS0)
    exact pow_le_pow_right₀ (by linarith [(δ'.cast_nonneg : (0 : ℝ) ≤ δ')])
      (by have := j.isLt; omega)
  obtain ⟨wt, h_step_40242⟩ : ∃ f : (Fin 8 → ℕ) → ℝ, f = fun α => Real.exp ((ω δ' α : ℝ) * s) :=
    ⟨_, rfl⟩
  have h_step_49973 : ∀ α, 1 ≤ wt α := fun α => by
    rw [h_step_40242]; exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hs0)
  have h_step_46693 : ∀ (J' : finsetCardDef_90 (z - 1)) (α : finsetDef_436 J'.1 δ'), wt α.1 ≤ W := by
    intro J' α
    rw [h_step_40242]
    refine Real.exp_le_exp.2 ?_
    rw [mul_comm S]
    exact mul_le_mul (ComplexDerivNs19.aux_le_lem_2152 δ' α.1 (h_step_11982 J' α)) hsS hs0 (by positivity)
  have hxw : ∀ u (α : Fin 8 → ℕ), aux_decl_790 (x u) α = (wt α : ℂ) * complexProdDef_17 x lam u α := by
    intro u α
    rw [ComplexDerivNs19.complex_prod_eq_lem (x u) lam (fun j => by linarith [h_step_32984 j]) u x rfl α, h_step_40242]
    simp only
    rw [ComplexDerivNs19.exp_prod_eq_lem_2 δ' s α, h_step_46293]
  have hg : ∀ J' : finsetCardDef_90 (z - 1), ∃ k : finsetDef_436 J'.1 δ', ∀ l, l ≠ k →
      L * ‖ch J' 0 l‖ * Real.exp ((((ω δ' l.1 : ℕ) : ℤ) : ℝ) * s) ≤
        ‖ch J' 0 k‖ * Real.exp ((((ω δ' k.1 : ℕ) : ℤ) : ℝ) * s) := fun J' => h_step_52168 J'
  choose α0 hα0 using hg
  have hst := fun J' : finsetCardDef_90 (z - 1) => ComplexDerivNs19.aux_sym_302 m (hm J') (ch J') (h_step_14576 J') (h_step_24646 J')
    (h_step_55311 J') (fun α => wt α.1) W (fun α => h_step_49973 α.1) (h_step_46693 J') (α0 J')
    (fun α hα => by
      have h := hα0 J' α hα
      simp only [Int.cast_natCast] at h
      rw [h_step_47527] at h
      rw [h_step_40242]
      exact h)
    _ le_rfl
  choose ψ h_step_32322 h_step_1255 h_step_17533 using hst
  have ht : ∀ u ∈ U, t u ∈ ball (0 : ℂ) (1 / (80 * ((m : ℝ) + 1) * W)) := fun u hu =>
    mem_ball_zero_iff.2 (lt_of_le_of_lt ((aux_sym_6778 u hu).trans hr) (half_lt_self h_step_4685))
  have hT : ∀ u ∈ U, 0 ≤ T := fun u hu => (abs_nonneg _).trans (h_step_14262 u hu 0)
  have hη : ∀ u ∈ U, 0 ≤ η := by
    intro u hu
    obtain ⟨J, -, aux_sym_5952⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 8)))
      (n := z - 1) (by simp; omega)
    obtain ⟨l, hl⟩ := h_step_48337 u hu ⟨J, aux_sym_5952⟩
    exact (norm_nonneg _).trans hl
  have hy : ∀ u ∈ U, ∀ β, ‖complexProdDef_17 x lam u β‖ ≤ T ^ (∑ j, β j) := by
    intro u hu β
    refine ComplexDerivNs19.norm_sum_le_of_complex_lem_17 _ T (fun j => ?_) β
    rw [norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg (by linarith [h_step_32984 j])]
    exact (div_le_self (abs_nonneg _) (h_step_32984 j)).trans (h_step_14262 u hu j)
  have hxb : ∀ u ∈ U, ∀ β, ‖aux_decl_790 (x u) β‖ ≤ T ^ (∑ j, β j) := by
    intro u hu β
    refine ComplexDerivNs19.norm_sum_le_of_complex_lem_17 _ T (fun j => ?_) β
    rw [Complex.norm_intCast]
    exact h_step_14262 u hu j
  have h_step_48513 : ∀ (J' : finsetCardDef_90 (z - 1)), ∀ u ∈ U,
      ‖complexProdDef_17 x lam u (α0 J').1 - ∑ α, ψ J' α (t u) * complexProdDef_17 x lam u α.1‖ ≤ 2 * m * η * T ^ δ' := by
    intro J' u hu
    have h1 := h_step_17533 J' (t u) (ht u hu) (fun α => complexProdDef_17 x lam u α.1)
    obtain ⟨l, hl⟩ := h_step_48337 u hu J'
    have h_step_28110 := hrel J' u hu
    have h2 : ∑ α : finsetDef_436 J'.1 δ', ch J' (t u) α * (wt α.1 : ℂ) * complexProdDef_17 x lam u α.1 =
        ∑ α : finsetDef_436 J'.1 δ', (ch J' (t u) α - l * c J' u α) * aux_decl_790 (x u) α.1 := by
      have h3 : ∑ α : finsetDef_436 J'.1 δ', l * c J' u α * aux_decl_790 (x u) α.1 = 0 := by
        rw [← mul_zero l, ← h_step_28110, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, h3, sub_zero]
      exact Finset.sum_congr rfl fun α _ => by rw [hxw]; ring
    have h4 : ‖∑ α : finsetDef_436 J'.1 δ', (ch J' (t u) α - l * c J' u α) * aux_decl_790 (x u) α.1‖ ≤
        m * η * T ^ δ' := by
      calc _ ≤ ∑ α : finsetDef_436 J'.1 δ', ‖ch J' (t u) α - l * c J' u α‖ * ‖aux_decl_790 (x u) α.1‖ :=
            (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
        _ ≤ ∑ _α : finsetDef_436 J'.1 δ', η * T ^ δ' := Finset.sum_le_sum fun α _ => by
            refine mul_le_mul ?_ ?_ (norm_nonneg _) (hη u hu)
            · calc ‖ch J' (t u) α - l * c J' u α‖ = ‖(l • c J' u - ch J' (t u)) α‖ := by
                    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, norm_sub_rev]
                _ ≤ ‖l • c J' u - ch J' (t u)‖ := norm_le_pi_norm _ α
                _ ≤ η := hl
            · have h5 := hxb u hu α.1
              rwa [h_step_11982 J' α] at h5
        _ = Fintype.card (finsetDef_436 J'.1 δ') * (η * T ^ δ') := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ ≤ m * (η * T ^ δ') := mul_le_mul_of_nonneg_right (by exact_mod_cast hm J')
            (mul_nonneg (hη u hu) (pow_nonneg (hT u hu) _))
        _ = m * η * T ^ δ' := by ring
    rw [h2] at h1
    linarith
  intro D n' β hβ
  exact ComplexDerivNs19.aux_sym_294 z δ' m hz3 x lam T η _ U t α0 ψ h_step_32322 h_step_1255 h_step_48513 ht hT hη hy D n' β hβ

end aux_sym_1422.H
