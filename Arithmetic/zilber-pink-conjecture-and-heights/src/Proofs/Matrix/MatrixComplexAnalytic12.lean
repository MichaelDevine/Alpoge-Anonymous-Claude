import Proofs.Matrix.MatrixComplexAnalyticLe
import Proofs.Calculus.ComplexDerivFinsetLe

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_3620.AuxNs931
open aux_sym_9078 Finset Matrix Complex Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184)
open scoped ContDiff
variable {g : ℕ}

def aux_sym_2608 (τ : aux_sym_3628 g) : Prop := τ.IsSymm ∧ (∀ i j, |(τ i j).re| ≤ 3 / 4) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 3 / 4) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν

variable {ψ : complexDef_360 g → complexDef_360 g} {T : (AuxStruct232 g → ℝ) → complexDef_360 g}

theorem complex_analytic_le_lem_4 (hs : ∀ p, aux_sym_2464 (fun _ => 1 / (aux_sym_6 g : ℝ) ^ 4) fun v => ψ v p) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_6687 g) :
    AnalyticAt ℂ ψ v ∧ ‖ψ v‖ ≤ 1 / (aux_sym_6 g : ℝ) ^ 4 ∧ ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖ :=
  ⟨AnalyticAt.pi fun p => (hs p v aux_sym_6589).1, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (hs p v aux_sym_6589).2.1,
    fun Δ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => by
      rw [show fderiv ℂ ψ v = _ from fderiv_pi fun p => (hs p v aux_sym_6589).1.differentiableAt]
      exact ((hs p v aux_sym_6589).2.2 Δ).trans (aux_lem_28683 aux_sym_6589 (norm_nonneg _) (norm_le_pi_norm Δ))⟩

theorem aux_eq_lem_3799 (hs : ∀ p, aux_sym_2464 (fun _ => 1 / (aux_sym_6 g : ℝ) ^ 4) fun v => ψ v p) {t : AuxStruct232 g → ℝ} {u v : complexDef_360 g} (hu : u ∈ aux_sym_6687 g)
    (aux_sym_6589 : v ∈ aux_sym_6687 g) (h1 : u + ψ u = aux_sym_178 t) (h2 : v + ψ v = aux_sym_178 t) : u = v := by
  have aux_sym_9071 := (aux_le_lem_477 g).2.2.2
  have aux_sym_3759 : (0 : ℝ) < aux_sym_6 g := by linarith
  have e0 : 0 < 1 / (aux_sym_6 g : ℝ) ^ 4 := by positivity
  have e1 : 1 / (aux_sym_6 g : ℝ) ^ 3 = aux_sym_6 g * (1 / (aux_sym_6 g : ℝ) ^ 4) := by field_simp
  obtain ⟨τ, hτ⟩ := aux_decl_130 (R := aux_sym_6687 g) (ψ := ψ) (ρ := 1 / (aux_sym_6 g : ℝ) ^ 3) (by positivity) fun v aux_sym_6589 =>
    ⟨(complex_analytic_le_lem_4 hs aux_sym_6589).1, (complex_analytic_le_lem_4 hs aux_sym_6589).2.1.trans (by rw [e1]; nlinarith), (complex_analytic_le_lem_4 hs aux_sym_6589).2.2⟩
  have k := (hτ (aux_sym_178 t) fun v aux_sym_6589 => (le_of_dist_lem_4 aux_sym_6589).1).2.2.2
  exact (k u hu h1).symm.trans (k v aux_sym_6589 h2)

theorem aux_eq_lem_15239 (hs : ∀ p, aux_sym_2464 (fun _ => 1 / (aux_sym_6 g : ℝ) ^ 4) fun v => ψ v p)
    (aux_sym_10769 : ∀ t, T t ∈ aux_sym_6687 g ∧ T t + ψ (T t) = aux_sym_178 t) {p : aux_sym_3628 g} (hp : aux_sym_2608 p) : ∃ t, sym (T t) = p := by
  obtain ⟨-, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := aux_le_lem_477 g
  have aux_sym_3759 : (0 : ℝ) < aux_sym_6 g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have aux_sym_6713 : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ aux_sym_6 g := by nlinarith
  have e0 : 0 < 1 / (aux_sym_6 g : ℝ) ^ 4 := by positivity
  have e2 : (aux_sym_6 g : ℝ) ^ 2 * ((aux_sym_6 g : ℝ) ^ 2 * (1 / (aux_sym_6 g : ℝ) ^ 4)) = 1 := by field_simp
  obtain ⟨s1, s2, ν, d, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7⟩ := hp
  have sp : sym (aux_sym_1184 p) = p := Matrix.ext fun i j => (le_total i j).elim (fun h => aux_lem_19690 _ h) fun h =>
    (aux_eq_lem_7464 _ i j).trans ((aux_lem_19690 _ h).trans (s1.apply i j))
  have u : AuxNs882 ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have aux_sym_3129 : ∀ i j, aux_sym_6666 (aux_sym_1184 p) i j = aux_sym_7256 ν d i j := fun i j => by
    rw [aux_sym_6666, sp, ← eq_of_matrix_lem_559, ← a7]; rfl
  have aux_sym_7933 := aux_eq_lem_13310 u aux_sym_6438 fun i j _ => aux_sym_3129 i j
  obtain ⟨t0, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_le_lem_8298 (Y := aux_sym_6666 (aux_sym_1184 p)) (η := 0) (fun q => (aux_sym_1184 p q).re)
    (fun q => (s2 _ _).trans_lt (by norm_num)) a1 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 (fun i => by linarith [aux_sym_6438 i]) fun i j h => by simp [aux_sym_7933 i j h]
  have e := aux_eq_lem_13125 aux_sym_8407 aux_sym_5404
  have aux_sym_10081 : aux_sym_1184 p ∈ aux_sym_6687 g := (le_of_dist_lem_4 (t := t0) (by rw [e]; exact mem_closedBall_self (by positivity))).1
  have aux_sym_10448 := (complex_analytic_le_lem_4 hs aux_sym_10081).2.1
  have nb : aux_sym_1184 p + ψ (aux_sym_1184 p) ∈ closedBall (aux_sym_178 t0) (1 / (aux_sym_6 g : ℝ) ^ 4) := by
    rw [e, mem_closedBall, dist_self_add_left]; exact aux_sym_10448
  have dl : ∀ i, 16 * (aux_sym_6 g * (1 / (aux_sym_6 g : ℝ) ^ 4)) ≤ d i := fun i => by
    have := (aux_sym_10741 t0).one i
    simp only [aux_sym_6691, aux_sym_7933 i i le_rfl, a1, mul_one] at this
    refine le_of_mul_le_mul_left ?_ aux_sym_3759
    have k : 0 < (aux_sym_6 g : ℝ) ^ 2 * (1 / (aux_sym_6 g : ℝ) ^ 4) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right cN (aux_sym_6438 i).le, mul_le_mul_of_nonneg_right (show 4 ≤ (aux_sym_6 g : ℝ) ^ 2 by nlinarith) k.le]
  have η := mul_le_mul_of_nonneg_right aux_sym_6544 e0.le
  obtain ⟨t, c1, -, aux_sym_10146⟩ := aux_le_lem_8298 (Y := aux_sym_6666 (aux_sym_1184 p + ψ (aux_sym_1184 p))) (fun q => ((aux_sym_1184 p + ψ (aux_sym_1184 p)) q).re) (fun q => by
      have aux_sym_5336 := (abs_re_le_norm _).trans ((norm_le_pi_norm _ q).trans aux_sym_10448)
      have aux_sym_5555 : 1 / (aux_sym_6 g : ℝ) ^ 4 < 1 / 4 := one_div_lt_one_div_of_lt four_pos
        (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
      rw [Pi.add_apply, add_re]
      exact (abs_add_le _ _).trans_lt (by linarith [show |(aux_sym_1184 p q).re| ≤ 3 / 4 from s2 _ _])) a1 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 dl
    fun i j h => (aux_le_lem_890 u dl (by positivity) e0.le (fun i j h => by rw [← aux_sym_3129, ← aux_sym_5404 i j h]; exact le_of_dist_lem_16 nb i j)
      (η.trans (by linarith [mul_pos aux_sym_3759 e0])) i j h).trans η
  exact ⟨t, (congrArg sym (aux_eq_lem_3799 hs (aux_sym_10769 t).1 aux_sym_10081 (aux_sym_10769 t).2 (aux_eq_lem_13125 c1 aux_sym_10146).symm)).trans sp⟩

theorem deriv_injective_lem (hs : ∀ p, aux_sym_2464 (fun _ => 1 / (aux_sym_6 g : ℝ) ^ 4) fun v => ψ v p) (aux_sym_3156 : ContDiff ℝ ω T)
    (aux_sym_10769 : ∀ t, T t ∈ aux_sym_6687 g ∧ T t + ψ (T t) = aux_sym_178 t) (t : AuxStruct232 g → ℝ) : Function.Injective (fderiv ℝ T t) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ h => eq_zero_of_deriv_lem (t := t) fun p => ?_
  have d := aux_sym_3156.differentiable (by simp) t
  have c := complex_deriv_eq_lem_20 (complex_analytic_le_lem_4 hs (aux_sym_10769 t).1).1.differentiableAt d ξ
  have k := (d.hasFDerivAt.fun_add c.1.hasFDerivAt).hasLineDerivAt ξ
  rw [ContinuousLinearMap.add_apply, c.2, h, map_zero, add_zero, funext fun t => (aux_sym_10769 t).2] at k
  exact hasDerivAt_pi.1 k p

theorem aux_sym_10752 {δ : aux_sym_6959 g → complexDef_360 g → complexDef_360 g} (hs : ∀ p, aux_sym_2464 (fun _ => 1 / (aux_sym_6 g : ℝ) ^ 4) fun v => ψ v p)
    (hd : ∀ k, ∀ v ∈ aux_sym_6687 g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1) :
    ∃ T : (AuxStruct232 g → ℝ) → complexDef_360 g, ContDiff ℝ ω T ∧ (∀ t, T t ∈ aux_sym_6687 g ∧ T t + ψ (T t) = aux_sym_178 t) ∧
      (∀ p, aux_sym_2608 p → ∃ t, sym (T t) = p) ∧ (∀ t, Function.Injective (fderiv ℝ T t)) ∧
      (∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => aux_sym_178 t k) t ξ • δ k (T t)) ∧
      ∀ t ξ Λ, 0 ≤ Λ → (∀ p, |fderiv ℝ (aux_sym_4166 p) t ξ| ≤ Λ) → (∀ i j, |fderiv ℝ (aux_sym_344 i j) t ξ| ≤ Λ) →
        (∀ k : Fin g, |fderiv ℝ (aux_sym_2758 (k + 1)) t ξ| ≤ Λ) → aux_sym_9502 (T t) (fderiv ℝ T t ξ) ≤ (aux_sym_6 g : ℝ) ^ 7 * Λ :=
  let ⟨T, aux_sym_3156, aux_sym_10769, _, aux_sym_9411, aux_sym_6854⟩ := aux_decl_367 hs hd
  ⟨T, aux_sym_3156, aux_sym_10769, fun _ => aux_eq_lem_15239 hs aux_sym_10769, deriv_injective_lem hs aux_sym_3156 aux_sym_10769, aux_sym_9411, aux_sym_6854⟩

end aux_sym_3620.AuxNs931
