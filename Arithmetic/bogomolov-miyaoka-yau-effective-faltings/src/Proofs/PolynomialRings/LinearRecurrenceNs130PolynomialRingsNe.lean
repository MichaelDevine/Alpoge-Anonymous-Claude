import Proofs.PolynomialRings.LinearRecurrenceNs130LinearRecurrenceNs38
import Proofs.LinearRecurrence.LinearRecurrenceNs130MvpolyPolyIff

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : Plane k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}
  {β : ℂ} {ι : Type} [Fintype ι] {e : ι → ℕ} {σ : ι → ℂ → ℂ × ℂ} {r : ℝ}


private theorem ComplexAnalyticNs56.polynomial_rings_ne_lem_36 (hE : ComplexAnalyticNs56 u Δ β e σ r) {z : ℂ × ℂ} (hz : z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ) : z.1 ≠ β := by
  intro h
  obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, -⟩ := hE.unique z ⟨h ▸ mem_ball_self hE.pos, hz.2⟩
  exact pow_ne_zero _ hs.1 (add_eq_left.1 ((hE.mem i s hs).2.symm.trans h))

private theorem norm_exists_lem_32 {F : ℂ → ℂ} {n : ℕ} (hF : Count2.IsNormEventuallyPred F n) :
    ∃ c : ℝ, ∃ ρ > 0, ∀ s ∈ IsNormAbsNeZeroPred2 n ρ, ‖F s‖ ≤ c * ‖s‖ ^ n := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  refine ⟨c, δ ^ n, pow_pos hδ n, fun s hs => ?_⟩
  simpa using h (by simpa using lt_of_pow_lt_pow_left₀ n hδ.le hs.2) hs.1

private theorem ComplexAnalyticNs56.witt_subspace_exists_lem_6 (hE : ComplexAnalyticNs56 u Δ β e σ r) {h : ℂ × ℂ → ℂ}
    (hh : ∀ i, Count2.IsNormEventuallyPred (fun s => h (σ i s)) (e i)) :
    ∃ ρ > 0, ∃ M, ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β ρ), ‖h z * (z.1 - β)⁻¹‖ ≤ M := by
  choose c ρ hρ hc using fun i => norm_exists_lem_32 (hh i)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in 𝓝 (0 : ℝ), t < r ∧ ∀ i, t < ρ i :=
    (eventually_lt_nhds hE.pos).and (eventually_all.2 fun i => eventually_lt_nhds (hρ i))
  obtain ⟨t, ⟨matrix_linear_mem_lem_1702, h_norm_lt_hyp_54⟩, ht⟩ := ((matrix_linear_eq_of_mvpoly_poly_lem_12.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨t, ht, ∑ i, |c i|, fun z hz => ?_⟩
  obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, -⟩ := hE.unique z ⟨ball_subset_ball matrix_linear_mem_lem_1702.le hz.1, hz.2⟩
  have hn : ‖(σ i s).1 - β‖ = ‖s‖ ^ e i := by rw [(hE.mem i s hs).2, add_sub_cancel_left, norm_pow]
  have hlt : ‖s‖ ^ e i < t := hn ▸ mem_ball_iff_norm.1 hz.1
  rw [norm_mul, norm_inv, hn, mul_inv_le_iff₀ (pow_pos (norm_pos_iff.2 hs.1) _)]
  refine (hc i s ⟨hs.1, hlt.trans (h_norm_lt_hyp_54 i)⟩).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (by positivity))
  exact Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem ComplexAnalyticNs56.core_arithmetic_eq_lem_278 (hE : ComplexAnalyticNs56 u Δ β e σ r) (H : LinearRecurrenceNs38 φ f b u Δ x) (hM : IsMvpolyPolyProdExistsPred2)
    {y : B} (hy : ∀ i, Count2.IsNormEventuallyPred (fun s => x (σ i s) y) (e i)) : ∃ y', y = (φ - algebraMap ℂ B β) * y' := by
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_444, h_eq_hyp_6194, h_integral_hyp_50, -, hinv, -⟩ := hM 1 _ _ H.MatrixLinearNs2798
  obtain ⟨absDef_164, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := (H.regular fun z => x z y).1 ⟨y, fun _ _ => rfl⟩
  have matrixLinearDef_1242 : (tensorLiouvilleDef_92 u Δ).MatrixLinearNs1264 fun z => z.1 - β :=
    h_integral_hyp_50 _ _ (matrix_linear_eq_of_mvpoly_poly_lem_444 (MvPolynomial.X 0 - MvPolynomial.C β)) fun z _ => by
      rw [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      rfl
  have hreg : LinearRecurrenceNs u Δ fun z => x z y * (z.1 - β)⁻¹ := by
    refine ⟨(h_eq_hyp_6194 _ _ absDef_164 (hinv _ matrixLinearDef_1242 fun z hz => sub_ne_zero.2 (hE.polynomial_rings_ne_lem_36 hz))).2, fun β' => ?_⟩
    rcases eq_or_ne β' β with rfl | coeff_ne_zero_of_val_lem
    · exact hE.witt_subspace_exists_lem_6 (h := fun z => x z y) hy
    obtain ⟨ρ, hρ, M, h_ne_zero_hyp_1556⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 β'
    have hd : 0 < ‖β' - β‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 coeff_ne_zero_of_val_lem))
    refine ⟨min ρ (‖β' - β‖ / 2), lt_min hρ hd, M * (‖β' - β‖ / 2)⁻¹, fun z hz => ?_⟩
    obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (mem_ball_iff_norm.1 hz.1)
    have h₃ := h_ne_zero_hyp_1556 z ⟨mem_ball_iff_norm.2 h₁, hz.2⟩
    have h₄ : ‖β' - β‖ ≤ ‖z.1 - β‖ + ‖z.1 - β'‖ := by
      simpa using norm_sub_le (z.1 - β) (z.1 - β')
    rw [norm_mul, norm_inv]
    exact mul_le_mul h₃ (inv_anti₀ hd (by linarith)) (by positivity) ((norm_nonneg _).trans h₃)
  obtain ⟨y', hy'⟩ := (H.regular _).2 hreg
  refine ⟨y', sub_eq_zero.1 (H.polynomial_rings_eq_zero_lem_8 fun z hz => ?_)⟩
  have coeff_ne_zero_of_val_lem := sub_ne_zero.2 (hE.polynomial_rings_ne_lem_36 hz)
  rw [map_sub, map_mul, map_sub, AlgHom.commutes, (H.point z hz).1, ← hy' z hz, Algebra.algebraMap_self_apply,
    mul_left_comm, mul_inv_cancel₀ coeff_ne_zero_of_val_lem, mul_one, sub_self]

theorem ComplexAnalyticNs56.polynomial_rings_eq_zero_lem_8 (hE : ComplexAnalyticNs56 u Δ β e σ r) (H : LinearRecurrenceNs38 φ f b u Δ x) (hM : IsMvpolyPolyProdExistsPred2)
    {c : Fin k → ℂ} (hc : ∀ i, Count2.IsNormEventuallyPred (fun s => ∑ a, c a * x (σ i s) (b a)) (e i)) : c = 0 := by
  obtain ⟨y', hy'⟩ := hE.core_arithmetic_eq_lem_278 H hM (y := ∑ a, aeval φ (C (c a)) * b a) fun i => by
    simpa only [map_sum, map_mul, core_arithmetic_eq_lem_20908, eval_C] using hc i
  obtain ⟨q, hq, -⟩ := H.basis y'
  have h : (fun a => C (c a)) = fun a => (X - C β) * q a := H.basis.core_arithmetic_eq_lem_2728 (by
    rw [hy', hq, Finset.mul_sum]
    simp only [map_mul, map_sub, aeval_X, aeval_C, mul_assoc])
  funext a
  simpa using congrArg (eval β) (congrFun h a)

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
