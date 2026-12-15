import Proofs.TensorLiouville.SmoothHypersurfacesMatrixLinearNs2040

noncomputable section

open Metric Filter Topology MvPolynomial

namespace ProjectiveVarieties.ComplexAnalyticNs66
open SmoothHypersurfaces

theorem norm_eq_lem {Ψ : ℂ → ℝ} {u : ℂ → ℂ} (h : IsEuclidExpNormEventuallyPred Ψ 0 0) (a : AnalyticAt ℂ u 0) (ne : u 0 ≠ 0) : IsEuclidExpNormEventuallyPred (fun t => Ψ t * ‖u t‖) 0 0 := by
  obtain ⟨g, C, p, q, r⟩ := h
  have e : ∀ t, u t ≠ 0 → Real.exp (Complex.log (u t / u 0) + (Real.log ‖u 0‖ : ℝ)).re = ‖u t‖ := fun t h => by
    rw [Complex.add_re, Complex.log_re, Complex.ofReal_re, Real.exp_add, Real.exp_log (norm_pos_iff.2 (div_ne_zero h ne)), Real.exp_log (norm_pos_iff.2 ne),
      ← norm_mul, div_mul_cancel₀ _ ne]
  refine ⟨fun t => g t + (Complex.log (u t / u 0) + (Real.log ‖u 0‖ : ℝ)), C,
    p.add (((a.div analyticAt_const ne).clog (by simp [ne])).add analyticAt_const), by rw [Complex.add_re, Real.exp_add, q, e 0 ne], ?_⟩
  filter_upwards [r, a.continuousAt.eventually_ne ne] with t x y
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right x (norm_nonneg _))
  rw [← e t y, ← Real.exp_add, Complex.add_re (g t)]
  congr 1
  ring

theorem log_exp_eq_lem_4 {Ψ : ℂ → ℝ} {ε : ℝ} (ε0 : 0 < ε) (h : 0 < Ψ 0 → IsEuclidExpNormEventuallyPred Ψ 0 0) : IsEuclidExpNormEventuallyPred (fun t => Real.exp (Real.log (max (Ψ t) ε))) 0 0 := by
  simp only [fun t => Real.exp_log (lt_max_of_lt_right (b := Ψ t) ε0)]
  rcases le_total (Ψ 0) ε with c | c
  · exact ⟨fun _ => (Real.log ε : ℝ), 0, analyticAt_const, by rw [Complex.ofReal_re, Real.exp_log ε0]; exact (max_eq_right c).symm,
      .of_forall fun t => by rw [Complex.ofReal_re, zero_mul, zero_mul, add_zero, sub_zero, Real.exp_log ε0]; exact le_max_right _ _⟩
  · obtain ⟨g, C, p, q, r⟩ := h (ε0.trans_le c)
    exact ⟨g, C, p, q.trans (max_eq_left c).symm, r.mono fun t x => x.trans (le_max_left _ _)⟩

variable {n : ℕ}
theorem IsCoreArithmeticEqPred2 {ψ : (Fin n → ℂ) → ℝ} (h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (y : Fin n → ℂ) : ContDiffAt ℝ 2 ψ y := (contDiff_infty.1 h 2).contDiffAt
theorem matrix_linear_eq_lem_6810 (P : MvPolynomial (Fin n) ℂ) (j : ℕ) {y : Fin n → ℂ} (h : eval y P ≠ 0) : AnalyticAt ℂ (fun ξ : Fin n → ℂ => (eval ξ P ^ j)⁻¹) y :=
  ((AnalyticOnNhd.eval_mvPolynomial P y trivial).pow j).inv (pow_ne_zero j h)

theorem log_exp_norm_eq_lem {W : (Fin n → ℂ) → ℝ} {u : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ} (a : AnalyticAt ℂ u y) (ne : u y ≠ 0) {ε : ℝ} (ε0 : 0 < ε) (v : Fin n → ℂ)
    (h : 0 < W y → IsEuclidExpNormEventuallyPred (fun t => W (y + t • v)) 0 0) : IsEuclidExpNormEventuallyPred (fun t => Real.exp (Real.log (max (W (y + t • v) * ‖u (y + t • v)‖) ε))) 0 0 := by
  refine log_exp_eq_lem_4 (Ψ := fun t => W (y + t • v) * ‖u (y + t • v)‖) ε0 fun p => norm_eq_lem (h ?_) (a.comp_of_eq (by fun_prop) (by simp)) (by simpa using ne)
  simpa using pos_of_mul_pos_left p (norm_nonneg _)

theorem norm_eventually_of_cont_lem {W : (Fin n → ℂ) → ℝ} {u : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ} (a : ContinuousAt u y) {C : ℝ} (h : ∀ᶠ ξ in 𝓝 y, W ξ ≤ C * ‖ξ - y‖) :
    ∃ C : ℝ, ∀ᶠ ξ in 𝓝 y, W ξ * ‖u ξ‖ ≤ C * ‖ξ - y‖ := by
  refine ⟨|C| * (‖u y‖ + 1), ?_⟩
  filter_upwards [h, a.norm.eventually (gt_mem_nhds (lt_add_one _))] with ξ p q
  rw [mul_right_comm]
  exact mul_le_mul (p.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) q.le (norm_nonneg _) (by positivity)

theorem submodule_mem_lem_284 {m c c' d : ℕ} {x : Fin m → ℂ} {D : ℂ} {p w N B B' B'' : ℝ} (ne : D ≠ 0) (WittSubspaceWeightNs10 : 1 ≤ N) (hx : ∀ i, ‖x i‖ * ‖D‖ ≤ B' * N ^ c') (hD : ‖D‖ ≤ B'' * N ^ d)
    (h : ∀ R, 1 ≤ R → (∀ i, ‖x i‖ ≤ R) → p * w ≤ B * R ^ c) :
    p * (w * ‖(D ^ ((d + c') * c))⁻¹‖) * ‖D‖ ^ ((d + c') * c + c) ≤ |B| * (|B''| + |B'|) ^ c * N ^ ((d + c') * c + c) := by
  have CoreArithmeticNs646 := norm_pos_iff.2 ne
  have u : ∀ (K : ℝ) {a b : ℕ}, a ≤ b → K * N ^ a ≤ |K| * N ^ b := fun K a b e => mul_le_mul (le_abs_self K) (pow_le_pow_right₀ WittSubspaceWeightNs10 e) (by positivity) (abs_nonneg K)
  have a := h ((|B''| + |B'|) * N ^ (d + c') / ‖D‖) ((one_le_div CoreArithmeticNs646).2 (hD.trans ((u _ (Nat.le_add_right d c')).trans (by gcongr; simp))))
    fun i => (le_div_iff₀ CoreArithmeticNs646).2 ((hx i).trans ((u _ (Nat.le_add_left c' d)).trans (by gcongr; simp)))
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_pow, ← pow_mul, ← mul_assoc] at a
  refine le_of_eq_of_le ?_ (a.trans ((u _ (Nat.le_add_right _ c)).trans_eq ?_))
  · rw [norm_inv, norm_pow, pow_add]
    field_simp
  · rw [abs_mul, abs_of_nonneg (a := _ ^ c) (by positivity)]

end ProjectiveVarieties.ComplexAnalyticNs66
