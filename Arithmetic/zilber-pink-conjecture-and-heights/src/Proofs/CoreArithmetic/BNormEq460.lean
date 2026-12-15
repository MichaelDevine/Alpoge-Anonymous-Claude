import Proofs.PolynomialRings.BPolynomialRingsEqPart12
import Proofs.ArtinGalois.OptimalSubvarietiesCoreArithmeticEq
import Proofs.PolynomialRings.SchemeSettingPolynomialRingsEq

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Arithmetic2.AbelianHeights Matrix Complex MatrixLinearNs2372

theorem norm_eq_lem_460 {g M : ℕ} (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) (c : MatrixLinearNs1568 g M) : ‖convex_measure_eq_lem_120 M τ y c‖ =
    ‖matrixSumMatrixDef_30 0 τ (fun j => -(((c (.inr j) : ℕ) : ℝ) / M + y (.inr j)))
      fun j => ((((c (.inl j) : ℕ) : ℝ) / M + y (.inl j) : ℝ) : ℂ)‖ := by
  rw [convex_measure_eq_lem_120, norm_eq_lem_448, combinatorics_graph_eq_lem_2566, polynomial_rings_eq_lem_7030, norm_mul, add_zero, exp_norm_eq_lem_4]
  have : ∀ x : artinGaloisDef_1040 g → ℝ, (IsCoreArithmeticLePred4 x ⬝ᵥ coreArithmeticDef_42 x / 2).im = 0 := fun x => by simp [coreArithmeticDef_42, IsCoreArithmeticLePred4, dotProduct, im_sum]
  rw [this, mul_zero, neg_zero, Real.exp_zero, one_mul]
  rfl

theorem polynomial_rings_eq_lem_5680 : IsMatrixLinearLePred112 := by
  intro g c hc
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  obtain ⟨D, hD, h_step_hyp_3686⟩ : ∃ D : ℕ, 0 < D ∧ 1 / (D : ℝ) ≤ c := ⟨n + 1, n.succ_pos, by push_cast; exact hn.le⟩
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨C₀, hC₀⟩ := norm_le_of_matrix_lem_6 (g := g) 0 hc
  refine ⟨1 + 4 * g * D ^ 2 + 4 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 2, by positivity, fun M hM hd => ?_⟩
  have hR := combinatorics_graph_prop_lem_758 (g := g) hD (Nat.le_of_dvd hM hd)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : 0 ≤ Real.pi * (g * D) := by positivity
  refine ⟨max C₀ (Real.pi * (g * D) + 1), lt_max_of_lt_right (by positivity), fun τ ⟨hτ, r1, r2, matrix_linear_le_lem_238, _⟩ y => ⟨?_, ?_⟩⟩
  · have hY : ∀ i, 0 ≤ (τ i i).im := fun i => hc.le.trans (r1 i)
    have h_det_eq_hyp_4 : ∀ i j, 1 / (D : ℝ) * |(τ i j).im| ≤ (τ i i).im := fun i j =>
      (mul_le_mul_of_nonneg_right h_step_hyp_3686 (abs_nonneg _)).trans (r2 i j)
    choose a p hk using fun j => SchemeSetting.polynomial_rings_exists_lem_402 hM ⌊-(M * y (.inr j))⌋
    let u : Fin g → ℝ := fun j => -y (.inr j) - (⌊-(M * y (.inr j))⌋ : ℝ) / M
    have hu : ∀ j, |(M : ℝ) * u j| ≤ 1 := fun j => by
      have e : (M : ℝ) * u j = Int.fract (-(M * y (.inr j))) := by simp only [u, Int.fract]; field_simp
      rw [e, abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
    have hu' : ∀ j, |u j| ≤ 1 := fun j => by
      have := hu j
      rw [abs_mul, abs_of_nonneg (by linarith)] at this
      nlinarith [abs_nonneg (u j)]
    have h1 := hR τ ⟨hτ, fun x => (mul_le_mul_of_nonneg_right h_step_hyp_3686
      (Finset.sum_nonneg fun i _ => mul_nonneg (hY i) (sq_nonneg _))).trans (matrix_linear_le_lem_238 x), fun j => h_step_hyp_3686.trans (r1 j), h_det_eq_hyp_4⟩
      u (fun j => y (.inl j)) hu
    have h2 : ‖matrixDef_814 0 M τ u fun j => (y (.inl j) : ℂ)‖ ≤ ‖convex_measure_eq_lem_120 M τ y‖ := by
      rw [sum_eq_of_matrix_lem_14 0 hM hτ, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
        inv_mul_le_iff₀ (by positivity)]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖convex_measure_eq_lem_120 M τ y‖ fun b _ => ?_).trans (by simp))
      refine le_trans (le_of_eq ?_) (norm_le_pi_norm (convex_measure_eq_lem_120 M τ y) (Sum.elim b a))
      have e1 : (fun j => -((((Sum.elim b a : MatrixLinearNs1568 g M) (.inr j) : ℕ) : ℝ) / M + y (.inr j))) = fun j => u j + p j := by
        funext j
        have : (⌊-(M * y (.inr j))⌋ : ℝ) = (a j : ℕ) + M * p j := by exact_mod_cast hk j
        simp only [u, this, Sum.elim_inr]
        field_simp; ring
      have e2 : ‖exp (-(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / M))‖ = 1 := by
        have := norm_exists_lem_202 (-∑ j, u j * ((b j : ℕ) : ℝ) / M)
        rw [ex] at this
        push_cast at this
        rwa [mul_neg] at this
      rw [norm_eq_lem_460, e1, combinatorics_graph_eq_of_matrix_lem_72, norm_mul, e2, one_mul]
      congr 2
      funext j
      simp [add_comm]
    have h3 : ‖matrixDef_738 τ 0 u‖ = Real.exp (-(Real.pi * ∑ i, ∑ j, u i * ((τ i j).im * u j))) := by
      have : ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)).im = ∑ i, ∑ j, u i * ((τ i j).im * u j) := by
        simp [dotProduct, mulVec, im_sum, Finset.mul_sum]
      rw [matrixDef_738, norm_exp, ← this]
      simp
    have h4 : ∑ i, ∑ j, u i * ((τ i j).im * u j) ≤ g * D * sumDef_590 τ := by
      rw [sumDef_590, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => (Finset.sum_le_card_nsmul _ _ (D * (τ i i).im) fun j _ => ?_).trans
        (by simp [mul_assoc])
      have k := h_det_eq_hyp_4 i j
      rw [one_div, inv_mul_le_iff₀ hD'] at k
      refine (le_abs_self _).trans (le_trans ?_ k)
      rw [abs_mul, abs_mul]
      exact (mul_le_of_le_one_left (by positivity) (hu' i)).trans (mul_le_of_le_one_right (abs_nonneg _) (hu' j))
    have ht : 0 ≤ sumDef_590 τ := Finset.sum_nonneg fun i _ => hY i
    refine le_trans ?_ (h1.trans h2)
    have h5 := le_max_right C₀ (Real.pi * (g * D) + 1)
    generalize max C₀ (Real.pi * (g * D) + 1) = C at h5 ⊢
    have core_arithmetic_eq_lem_23628 : Real.exp (-(C * (1 + sumDef_590 τ))) ≤ ‖matrixDef_738 τ 0 u‖ * Real.exp (-1) := by
      rw [h3, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left h4 Real.pi_pos.le, mul_le_mul_of_nonneg_right h5 ht]
    nlinarith [Real.exp_neg_one_lt_d9, norm_nonneg (matrixDef_738 τ 0 u)]
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (by positivity))).2 fun k => ?_
    rw [norm_eq_lem_460]
    exact (hC₀ τ ⟨hτ, matrix_linear_le_lem_238, r1, r2⟩ _ _).trans (le_max_left _ _)

theorem polynomial_rings_prop_lem_1122 (hB : IsConvexMeasureEqPred2) (hR : IsArtinGaloisExistsPred504) (hA : CombinatoricsGraphNs6) (h7 : PolynomialRingsNs1328) (hG : IsArtinGaloisExistsPred268) (hL : IsMatrixLinearLePred112) : IsAbelianHeightsLtPred4 := by
  intro g
  obtain ⟨c, hc, h_step_hyp_26672⟩ := hR g
  obtain ⟨c', η, h1, h2, h3, h_mem_hyp_3566⟩ := hA g c hc
  refine ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (hB g c' h1) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (hL g c' h1) (hG g))) fun M hM ⟨⟨h4, 𝒯, hb⟩, hl, hg⟩ => ?_
  exact ⟨c', 𝒯, ⟨hM, h4, c, c', η, h1, h2, h3, h_step_hyp_26672, h_mem_hyp_3566, hb⟩,
    ⟨h1, fun τ hτ => (h_step_hyp_26672 τ hτ).imp fun γ h => (h7 g).2.1 c c' _ h1 h2 h⟩, hb, hl, hg⟩

end OptimalSubvarieties.B
