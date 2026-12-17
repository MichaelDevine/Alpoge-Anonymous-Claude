import Proofs.Measure.MeasureIntegralMvpoly7
import Proofs.Polynomial.PolyLaurentMatrixMem
import Proofs.Polynomial.PolyLaurentLinIndep
import Proofs.Polynomial.PolyLaurentSubmodule2

noncomputable section

open Set Filter Topology
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661
open AuxNs5282

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {b : Fin k → A}

theorem eq_zero_of_complex_tendsto_lem_2 (hb : AuxNs146 φ b) (hk : 0 < k)
    (aux_sym_398 : ∀ᶠ T in cofinite, (aux_sym_8060 φ T).ncard = k) {β : ℂ}
    (h : ∀ y, Tendsto (fun T => ∑ᶠ x ∈ aux_sym_8060 φ T, x y * x a) (𝓝[≠] β) (𝓝 0)) : ∀ x ∈ aux_sym_8060 φ β, x a = 0 := by
  intro x hx
  by_contra hxa
  have hβ := hb.aux_lem_6506 β
  obtain ⟨y, hy, hy'⟩ := eq_zero_of_alg_hom_complex_lem (hβ.subset (sdiff_subset (t := {x}))) (x := x) (by simp)
  set v : A := algebraMap ℂ A (x a)⁻¹ * y with aux_sym_6589
  have h₁ : x (v * a) = 1 := by simp [aux_sym_6589, hy, hxa]
  have h₀ : ∀ q ∈ aux_sym_8060 φ β, 0 ≤ (q (v * a)).re := fun q hq => by
    rcases eq_or_ne q x with rfl | aux_sym_8036
    · simp [h₁]
    · simp [aux_sym_6589, hy' q ⟨hq, aux_sym_8036⟩]
  have hε : (0 : ℝ) < 1 / (2 * k) := by positivity
  have aux_sym_8919 : ∀ w q : A →ₐ[ℂ] ℂ, ‖w (v * a) - q (v * a)‖ < 1 / (2 * k) →
      (q (v * a)).re ≤ (w v * w a).re + 1 / (2 * k) := fun w q hw => by
    have := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hw)).1
    rw [Complex.sub_re, map_mul w] at this
    linarith
  obtain ⟨T, hT, hcard, aux_sym_3246, hex⟩ := ((((Complex.continuous_re.tendsto 0).comp (h v)).eventually
    (eventually_lt_nhds (show (0 : ℂ).re < 1 / 2 by simp))).and ((aux_sym_398.filter_mono (nhdsNE_le_cofinite β)).and
      (((hb.eventually_nhds_lt_of_complex_lem_2 β (fun _ : Unit => v * a) hε).and
        (hb.eventually_nhds_lt_of_alg_hom_lem hk hβ hx (fun _ : Unit => v * a) hε)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨w₀, hw₀, h_step_42453⟩ := hex hcard
  have hfin := hb.aux_lem_6506 T
  rw [Function.comp_apply, finsum_mem_eq_finite_toFinset_sum _ hfin, Complex.re_sum] at hT
  have hsum := Finset.single_le_sum (f := fun w : A →ₐ[ℂ] ℂ => (w v * w a).re + 1 / (2 * k)) (fun w hw => by
    obtain ⟨q, hq, hq'⟩ := aux_sym_3246 w (hfin.mem_toFinset.1 hw)
    exact (h₀ q hq).trans (aux_sym_8919 w q (hq' ()))) (hfin.mem_toFinset.2 hw₀)
  have aux_sym_3753 := aux_sym_8919 w₀ x (h_step_42453 ())
  rw [Finset.sum_add_distrib, Finset.sum_const, ← ncard_eq_toFinset_card _ hfin, hcard, nsmul_eq_mul,
    show (k : ℝ) * (1 / (2 * k)) = 1 / 2 by field_simp] at hsum
  rw [h₁, Complex.one_re] at aux_sym_3753
  linarith

theorem ideal_alg_hom_mem_lem_2 (hb : AuxNs146 φ b) {β : ℂ} (h : ∀ x ∈ aux_sym_8060 φ β, x a = 0) :
    a ∈ (Ideal.span {φ - algebraMap ℂ A β}).radical := by
  rw [Ideal.radical_eq_sInf]
  refine Ideal.mem_sInf.2 fun {P} hP => ?_
  obtain ⟨x, hx, rfl⟩ := hb.aux_lem_27436 β P hP.2 (hP.1 (Ideal.mem_span_singleton_self _))
  exact h x hx

end aux_sym_5167.aux_sym_7962.aux_sym_3661
