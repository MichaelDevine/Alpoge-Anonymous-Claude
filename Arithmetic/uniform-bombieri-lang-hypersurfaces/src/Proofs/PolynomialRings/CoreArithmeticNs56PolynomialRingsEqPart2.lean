import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2 matrixNormSumDef)

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_178 {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) (h_poly_hyp_58 : Space2 n) {ε : ℝ}
    (hε : 0 < ε) (h : ∀ ζ ∈ ball h_poly_hyp_58 ε, MvPolynomial.eval ζ Q = 0) : Q = 0 := by
  set N := Q.totalDegree + 1 with h_step_hyp_57466
  have hN : (0 : ℝ) < N := by positivity
  set δ : ℝ := ε / (2 * N) with h_step_hyp_59250
  have hδ : 0 < δ := by positivity
  have h_le_hyp_2556 : (N : ℝ) * δ = ε / 2 := by rw [h_step_hyp_59250]; field_simp
  have prop_fld_1140 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q
    (fun i => (Finset.range N).image fun k : ℕ => h_poly_hyp_58 i + (k : ℂ) * (δ : ℂ)) (fun i => ?_) (fun x hx => h x ?_)
  · rw [Finset.card_image_of_injective, Finset.card_range]
    · exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree Q i)
    · intro k l artin_galois_exists_lem_838
      have h_le_hyp_2592 : (k : ℂ) * δ = l * δ := add_left_cancel artin_galois_exists_lem_838
      exact_mod_cast mul_right_cancel₀ prop_fld_1140 h_le_hyp_2592
  · rw [mem_ball, dist_eq_norm]
    refine (pi_norm_lt_iff hε).2 fun i => ?_
    obtain ⟨k, hk, hxk⟩ := Finset.mem_image.1 (hx i)
    rw [Pi.sub_apply, ← hxk, add_sub_cancel_left, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hk).le
    nlinarith

theorem polynomial_rings_eq_lem_850 : IsMatrixLinearEqPred1282 := by
  intro hl n r X _ U φ W hU hφ hW h_prod_ne_zero_hyp_6
  have hS := hU.1
  have h_exists_hyp_148 := hl.deriv_sum_eq_of_analytic_lem n X U hS
  have absDef_164 := hl.matrix_linear_prop_of_norm_lem_16 n X U hS
  have h_step_hyp_14784 : ∀ i, U.MatrixLinearNs1264 (W i) := fun i => ((hl.val_fld_2340 n X U hS).2 φ hφ).2.2.1 (W i) (Or.inr (hW i))
  have h_step_hyp_41780 : ∀ {m : ℕ} (v : Space2 m), 0 ≤ matrixNormSumDef v := fun v => Finset.sum_nonneg fun i _ => by positivity
  obtain ⟨i₀, x₀, hx₀⟩ : ∃ i₀ x₀, W i₀ x₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h_prod_ne_zero_hyp_6 (funext fun i => funext fun x => hcon i x)
  have h_mem_hyp_560 : x₀ ∈ U.Ω := by
    by_contra hx
    exact hx₀ ((hW i₀).2.1 x₀ hx)
  let q : X → Fin (n + 1) → ℂ := fun x => Fin.cons 1 (U.p x)
  let W' : Fin r × Fin (n + 1) → X → ℂ := fun k x => W k.1 x * q x k.2
  have hq : ∀ j, U.MatrixLinearNs1264 fun x => q x j := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact absDef_164.2.2.1 _ _ (absDef_164.1 (MvPolynomial.C 1)) (fun x _ => by simp [q])
    · exact absDef_164.2.2.1 _ _ (absDef_164.1 (MvPolynomial.X j)) (fun x _ => by simp [q])
  have h_step_hyp_61060 : ∀ k, U.MatrixLinearNs1264 (W' k) := fun k => (absDef_164.2.1 _ _ (h_step_hyp_14784 k.1) (hq k.2)).2
  have h_step_hyp_16290 : ∀ x, cont_measurable_norm_eq_lem W' x = cont_measurable_norm_eq_lem W x * (1 + matrixNormSumDef (U.p x)) := by
    intro x
    simp only [MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef, W', q, Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum,
      Finset.sum_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_one, one_pow]
  have hind : U.Indep (W' ∘ fun j : Fin n => (i₀, j.succ)) (W' (i₀, 0)) := by
    intro Q hQ
    by_contra hcon
    push Not at hcon
    obtain ⟨O, σ, hσ, h_eq_hyp_5250, h_step_hyp_32424, hdiff⟩ := (h_exists_hyp_148.2.2.2.2.1 (W i₀)).1 (hW i₀).1 x₀ h_mem_hyp_560
    have h_mvpoly_poly_eq_hyp_16 : O ∈ 𝓝 (U.p x₀) := hσ.1.mem_nhds h_eq_hyp_5250
    have hcont : ContinuousAt (W i₀ ∘ σ) (U.p x₀) := hdiff.continuousOn.continuousAt h_mvpoly_poly_eq_hyp_16
    have h_eventually_hyp_14 : ∀ᶠ ζ in 𝓝 (U.p x₀), ζ ∈ O := h_mvpoly_poly_eq_hyp_16
    have coeff_ne_zero_of_val_lem : ∀ᶠ ζ in 𝓝 (U.p x₀), ζ ∈ O ∧ W i₀ (σ ζ) ≠ 0 :=
      h_eventually_hyp_14.and (hcont.eventually_ne (by simpa [h_step_hyp_32424] using hx₀))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 coeff_ne_zero_of_val_lem
    apply hQ
    refine polynomial_rings_eq_zero_of_mvpoly_poly_lem_178 Q (U.p x₀) hε fun ζ hζ => ?_
    obtain ⟨h_mem_hyp_3624, h_step_hyp_8172⟩ := hball ζ hζ
    have zmodDef_48 := hcon (σ ζ) (hσ.2.2 ζ h_mem_hyp_3624).1 (by simpa [W', q] using h_step_hyp_8172)
    convert zmodDef_48 using 2
    congr 1
    funext j
    simp [W', q, (hσ.2.2 ζ h_mem_hyp_3624).2, h_step_hyp_8172]
  obtain ⟨V, J, h, C, hV, hh, hbound⟩ :=
    hl.mvpoly_poly_exists_lem_94 n X U (Fin r × Fin (n + 1)) W' (i₀, 0) (fun j => (i₀, j.succ)) hU h_step_hyp_61060 hind
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨g, _, h_step_hyp_53082, _⟩ := hV.2.2.1
    intro x hx
    rw [h_step_hyp_53082] at hx
    exact hx.1
  choose CoreArithmeticNs1612 h_le_hyp_8244 using fun i => (hW i).2.2
  have h_step_hyp_25826 : ∀ x ∈ U.Ω, cont_measurable_norm_eq_lem W x ≤ (∑ i, CoreArithmeticNs1612 i) * Real.exp (φ x) := by
    intro x hx
    rw [Finset.sum_mul]
    show ∑ i, ‖W i x‖ ^ 2 ≤ _
    exact Finset.sum_le_sum fun i _ => h_le_hyp_8244 i x hx
  refine ⟨V, h, C, ⟨⟨J, hV⟩, V.Ω.indicator h, ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx h,
    C * ∑ i, CoreArithmeticNs1612 i, fun x hx => ?_⟩, ?_⟩, hh, fun x hx => ⟨(hbound x hx).1, h_step_hyp_16290 x ▸ (hbound x hx).2.1⟩⟩
  · refine ((hV.2.2.2.1 h hh).1 O σ hσ).congr fun ξ hξ => ?_
    simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
  · rw [indicator_of_mem hx]
    obtain ⟨hhx, -, mvpoly_poly_ideal_exists_lem_42⟩ := hbound x hx
    rw [h_step_hyp_16290 x] at mvpoly_poly_ideal_exists_lem_42
    have hu : 0 < 1 + matrixNormSumDef (U.p x) := by linarith [h_step_hyp_41780 (U.p x)]
    have ha : 0 < 1 + matrixNormSumDef (V.p x) := by linarith [h_step_hyp_41780 (V.p x)]
    have h_le_hyp_7788 : 0 ≤ cont_measurable_norm_eq_lem W x := h_step_hyp_41780 _
    have hlhs : 0 < ‖h x‖ ^ 2 * (1 + matrixNormSumDef (V.p x)) := by positivity
    have hC : 0 ≤ C := by
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonpos_of_nonneg hc.le (mul_nonneg h_le_hyp_7788 hu.le)
      linarith
    have key : ‖h x‖ ^ 2 * (1 + matrixNormSumDef (V.p x)) ≤ C * (∑ i, CoreArithmeticNs1612 i) * (Real.exp (φ x) * (1 + matrixNormSumDef (U.p x))) := by
      calc ‖h x‖ ^ 2 * (1 + matrixNormSumDef (V.p x)) ≤ C * (cont_measurable_norm_eq_lem W x * (1 + matrixNormSumDef (U.p x))) := mvpoly_poly_ideal_exists_lem_42
        _ ≤ C * ((∑ i, CoreArithmeticNs1612 i) * Real.exp (φ x) * (1 + matrixNormSumDef (U.p x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h_step_hyp_25826 x (hVU hx)) hu.le) hC
        _ = _ := by ring
    have matrix_linear_eq_lem_5150 : Real.exp ((φ + U.α - V.α) x) = Real.exp (φ x) * (1 + matrixNormSumDef (U.p x)) / (1 + matrixNormSumDef (V.p x)) := by
      simp only [Pi.add_apply, Pi.sub_apply, MatrixLinearNs626.α, Real.exp_sub, Real.exp_add, Real.exp_log hu, Real.exp_log ha]
    rw [matrix_linear_eq_lem_5150, mul_div_assoc', le_div_iff₀ ha]
    exact key
  · obtain ⟨x, hx⟩ := hV.2.1
    intro heq
    have hx0 := congrFun heq x
    rw [indicator_of_mem hx] at hx0
    exact (hbound x hx).1 hx0

end Arithmetic2.MilnorWood.CoreArithmeticNs56
