import Proofs.CoreArithmetic.WittSubspaceLawsNs2CoreArithmeticEqPart2
import Proofs.MatrixLinear.WittSubspaceLawsNs2MatrixLinearDvd

noncomputable section

open Set Filter Topology Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2
open LinearRecurrenceNs130

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {b : Fin k → A} {D : ℂ[X]}

private theorem tendsto_sum_ne_lem_2 (hb : LinearRecurrenceNs4 φ b) {β : ℂ} {m : ℕ} {E : ℂ[X]}
    (h : ∀ y, ∃ Q : ℂ[X], ∀ᶠ T in cofinite, ∑ᶠ x ∈ matrix_linear_nonempty_lem_12 φ T, x y * x a = ((X - C β) ^ m * E).eval T * Q.eval T) {s y : A}
    (hs : s * (φ - algebraMap ℂ A β) ^ m = y * ((φ - algebraMap ℂ A β) * a)) (z : A) :
    Tendsto (fun T => ∑ᶠ x ∈ matrix_linear_nonempty_lem_12 φ T, x z * x s) (𝓝[≠] β) (𝓝 0) := by
  obtain ⟨Q, hQ⟩ := h (z * y)
  have hl : Tendsto (fun T => ((X - C β) * E * Q).eval T) (𝓝[≠] β) (𝓝 0) :=
    (((X - C β) * E * Q).continuous.tendsto' β 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine hl.congr' ?_
  filter_upwards [hQ.filter_mono (nhdsNE_le_cofinite β), self_mem_nhdsWithin] with T hT coeff_ne_zero_of_val_lem
  rw [finsum_mem_eq_finite_toFinset_sum _ (hb.convex_measure_eq_lem_1568 T)] at hT ⊢
  refine mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.2 coeff_ne_zero_of_val_lem)) ?_
  have e : ∀ x ∈ (hb.convex_measure_eq_lem_1568 T).toFinset, (T - β) ^ m * (x z * x s) = (T - β) * (x (z * y) * x a) := fun x hx => by
    have e := congrArg x hs
    simp only [map_mul, map_pow, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
      show x φ = T from (hb.convex_measure_eq_lem_1568 T).mem_toFinset.1 hx] at e ⊢
    linear_combination x z * e
  rw [Finset.mul_sum, Finset.sum_congr rfl e, ← Finset.mul_sum, hT]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  ring

theorem norm_eventually_of_ncard_sum_lem (hb : LinearRecurrenceNs4 φ b) (hk : 0 < k) (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ T in cofinite, (matrix_linear_nonempty_lem_12 φ T).ncard = k)
    (hA : IsIntegrallyClosed A) (hD : D ≠ 0)
    (h : ∀ y, ∃ Q : ℂ[X], ∀ᶠ T in cofinite, ∑ᶠ x ∈ matrix_linear_nonempty_lem_12 φ T, x y * x a = D.eval T * Q.eval T) (β : ℂ) :
    ∃ (N : ℕ) (C : ℝ), 0 < N ∧ ∀ᶠ T in 𝓝[≠] β, ∀ x ∈ matrix_linear_nonempty_lem_12 φ T, ‖(T - β) * (x a / D.eval T)‖ ^ N ≤ C * ‖T - β‖ := by
  have := hb.matrix_linear_eq_lem_8 hA
  obtain ⟨E, hE, hβ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd D hD β
  generalize D.rootMultiplicity β = m at hE
  subst hE
  have ht : φ - algebraMap ℂ A β ≠ 0 := fun e => X_sub_C_ne_zero β (hb.inj_prop_lem_200 (by simpa using e))
  have h_integral_hyp_2 : ∀ s y : A, s * (φ - algebraMap ℂ A β) ^ m = y * ((φ - algebraMap ℂ A β) * a) →
      s ∈ (Ideal.span {φ - algebraMap ℂ A β}).radical := fun s y hs => ideal_mem_lem_46 hb
    (core_arithmetic_eq_zero_of_tendsto_ncard_lem hb hk matrix_linear_eq_of_mvpoly_poly_lem_12 (tendsto_sum_ne_lem_2 hb h hs))
  obtain ⟨s, hs⟩ := matrix_linear_dvd_of_ideal_lem ht h_integral_hyp_2
  obtain ⟨n, hn⟩ := h_integral_hyp_2 s 1 (by rw [one_mul, hs, mul_comm])
  obtain ⟨z, hz⟩ := (Ideal.mem_span_singleton.1 hn).mul_right s
  obtain ⟨M, N, hM, hz'⟩ := hb.abelian_heights_le_lem_190 z
  have hE : E.eval β ≠ 0 := fun e => hβ (dvd_iff_isRoot.2 e)
  have hc : ContinuousAt (fun T : ℂ => M * (1 + ‖T‖ ^ 2) ^ N / ‖E.eval T‖ ^ (n + 1)) β :=
    ContinuousAt.div (by fun_prop) (E.continuous.norm.pow _).continuousAt (pow_ne_zero _ (norm_ne_zero_iff.2 hE))
  refine ⟨n + 1, M * (1 + ‖β‖ ^ 2) ^ N / ‖E.eval β‖ ^ (n + 1) + 1, n.succ_pos, ?_⟩
  filter_upwards [(hc.eventually (eventually_le_nhds (lt_add_one _))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with T hT coeff_ne_zero_of_val_lem
  rintro x rfl
  have e₁ := congrArg x hs
  have e₂ := congrArg x hz
  simp only [map_mul, map_pow, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply] at e₁ e₂
  rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, ← mul_div_assoc, e₁,
    mul_div_mul_left _ _ (pow_ne_zero m (sub_ne_zero.2 coeff_ne_zero_of_val_lem)), norm_div, div_pow, ← norm_pow, pow_succ (x s), e₂,
    norm_mul, mul_div_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right (hz' x) (by positivity)).trans hT) (norm_nonneg _)

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
