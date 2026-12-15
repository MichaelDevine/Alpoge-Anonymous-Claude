import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq
import Proofs.TensorLiouville.LinearRecurrenceNs130TendstoEventually
import Proofs.MatrixLinear.LinearRecurrenceNs130LinIndepEq
import Proofs.MatrixLinear.LinearRecurrenceNs130MatrixLinearFinite

noncomputable section

open Set Filter Topology
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2
open LinearRecurrenceNs130

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {b : Fin k → A}

theorem core_arithmetic_eq_zero_of_tendsto_ncard_lem (hb : LinearRecurrenceNs4 φ b) (hk : 0 < k)
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ T in cofinite, (matrix_linear_nonempty_lem_12 φ T).ncard = k) {β : ℂ}
    (h : ∀ y, Tendsto (fun T => ∑ᶠ x ∈ matrix_linear_nonempty_lem_12 φ T, x y * x a) (𝓝[≠] β) (𝓝 0)) : ∀ x ∈ matrix_linear_nonempty_lem_12 φ β, x a = 0 := by
  intro x hx
  by_contra hxa
  have hβ := hb.convex_measure_eq_lem_1568 β
  obtain ⟨y, hy, hy'⟩ := matrix_linear_exists_lem_1396 (hβ.subset (sdiff_subset (t := {x}))) (x := x) (by simp)
  set v : A := algebraMap ℂ A (x a)⁻¹ * y with core_arithmetic_eq_lem_15176
  have h₁ : x (v * a) = 1 := by simp [core_arithmetic_eq_lem_15176, hy, hxa]
  have h₀ : ∀ q ∈ matrix_linear_nonempty_lem_12 φ β, 0 ≤ (q (v * a)).re := fun q hq => by
    rcases eq_or_ne q x with rfl | coeff_ne_zero_of_val_lem
    · simp [h₁]
    · simp [core_arithmetic_eq_lem_15176, hy' q ⟨hq, coeff_ne_zero_of_val_lem⟩]
  have hε : (0 : ℝ) < 1 / (2 * k) := by positivity
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ w q : A →ₐ[ℂ] ℂ, ‖w (v * a) - q (v * a)‖ < 1 / (2 * k) →
      (q (v * a)).re ≤ (w v * w a).re + 1 / (2 * k) := fun w q hw => by
    have := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hw)).1
    rw [Complex.sub_re, map_mul w] at this
    linarith
  obtain ⟨T, hT, hcard, core_arithmetic_eq_lem_7230, hex⟩ := ((((Complex.continuous_re.tendsto 0).comp (h v)).eventually
    (eventually_lt_nhds (show (0 : ℂ).re < 1 / 2 by simp))).and ((matrix_linear_eq_of_mvpoly_poly_lem_12.filter_mono (nhdsNE_le_cofinite β)).and
      (((hb.norm_eventually_lem_26 β (fun _ : Unit => v * a) hε).and
        (hb.ncard_norm_eventually_lem hk hβ hx (fun _ : Unit => v * a) hε)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨w₀, hw₀, h_step_hyp_47996⟩ := hex hcard
  have hfin := hb.convex_measure_eq_lem_1568 T
  rw [Function.comp_apply, finsum_mem_eq_finite_toFinset_sum _ hfin, Complex.re_sum] at hT
  have hsum := Finset.single_le_sum (f := fun w : A →ₐ[ℂ] ℂ => (w v * w a).re + 1 / (2 * k)) (fun w hw => by
    obtain ⟨q, hq, hq'⟩ := core_arithmetic_eq_lem_7230 w (hfin.mem_toFinset.1 hw)
    exact (h₀ q hq).trans (core_arithmetic_eq_of_has_deriv_lem_2 w q (hq' ()))) (hfin.mem_toFinset.2 hw₀)
  have matrix_linear_le_lem_796 := core_arithmetic_eq_of_has_deriv_lem_2 w₀ x (h_step_hyp_47996 ())
  rw [Finset.sum_add_distrib, Finset.sum_const, ← ncard_eq_toFinset_card _ hfin, hcard, nsmul_eq_mul,
    show (k : ℝ) * (1 / (2 * k)) = 1 / 2 by field_simp] at hsum
  rw [h₁, Complex.one_re] at matrix_linear_le_lem_796
  linarith

theorem ideal_mem_lem_46 (hb : LinearRecurrenceNs4 φ b) {β : ℂ} (h : ∀ x ∈ matrix_linear_nonempty_lem_12 φ β, x a = 0) :
    a ∈ (Ideal.span {φ - algebraMap ℂ A β}).radical := by
  rw [Ideal.radical_eq_sInf]
  refine Ideal.mem_sInf.2 fun {P} hP => ?_
  obtain ⟨x, hx, rfl⟩ := hb.lin_indep_matrix_eq_lem_10 β P hP.2 (hP.1 (Ideal.mem_span_singleton_self _))
  exact h x hx

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
