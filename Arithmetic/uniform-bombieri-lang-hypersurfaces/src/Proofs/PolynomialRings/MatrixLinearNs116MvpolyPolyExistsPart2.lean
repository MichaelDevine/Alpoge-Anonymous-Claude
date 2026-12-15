import Proofs.ConvexMeasure.MatrixLinearNs116SumMem1240
import Proofs.PolynomialRings.MatrixLinearNs116PolynomialArtinGaloisEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

variable {n : ℕ}

theorem mvpoly_poly_exists_lem_110 (abelian_heights_eq_lem_3072 : HeightGap) (Δ : MvPolynomial (Fin n) ℂ) : ∃ c > (0 : ℝ), ∃ K > (0 : ℝ),
    ∀ ξ, ∀ ζ ∈ ball ξ (c * artin_galois_eq_lem_56 Δ ξ), MvPolynomial.eval ζ Δ ≠ 0 ∧ artin_galois_eq_lem_56 Δ ξ ≤ K * artin_galois_eq_lem_56 Δ ζ := by
  obtain ⟨c, hc, h⟩ := abelian_heights_eq_lem_3072 n Δ
  refine ⟨c, hc, 2 * (2 * Fintype.card (Fin n) + 2) ^ (Δ.totalDegree + 1), by positivity, fun ξ ζ hζ => ?_⟩
  obtain ⟨h₁, h₂⟩ := h ξ
  have hξ := cont_lt_lem_10 ξ
  have hζ' := cont_lt_lem_10 ζ
  have hpos : 0 < artin_galois_eq_lem_56 Δ ξ := (mul_pos_iff_of_pos_left hc).1 (pos_of_mem_ball hζ)
  have hΔ : 0 < ‖MvPolynomial.eval ξ Δ‖ := norm_pos_iff.2 ((mvpoly_poly_norm_iff_lem Δ ξ).1 hpos)
  have hr : c * artin_galois_eq_lem_56 Δ ξ ≤ c * ‖MvPolynomial.eval ξ Δ‖ / (1 + matrixNormSumDef ξ) ^ Δ.totalDegree := by
    rw [mul_div_assoc, artin_galois_eq_lem_56]
    gcongr
    · exact norm_le_lem_202 ξ
    · exact Nat.le_succ _
  have matrix_linear_le_lem_796 : ‖ζ - ξ‖ ≤ 1 :=
    ((mem_ball_iff_norm.1 hζ).le.trans hr).trans ((div_le_one (by positivity)).2 h₁)
  have h_le_hyp_1738 : ‖MvPolynomial.eval ξ Δ‖ ≤ 2 * ‖MvPolynomial.eval ζ Δ‖ := by
    have h₃ := h₂ ζ (ball_subset_closedBall (ball_subset_ball hr hζ))
    have h₄ := norm_sub_norm_le (MvPolynomial.eval ξ Δ) (MvPolynomial.eval ζ Δ)
    rw [norm_sub_rev] at h₄
    linarith
  refine ⟨norm_pos_iff.1 (by linarith), ?_⟩
  have hw := pow_le_pow_left₀ hζ'.le (polynomial_rings_le_of_norm_lem matrix_linear_le_lem_796) (Δ.totalDegree + 1)
  rw [mul_pow] at hw
  rw [artin_galois_eq_lem_56, artin_galois_eq_lem_56, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ 2 * ‖MvPolynomial.eval ζ Δ‖ * ((2 * Fintype.card (Fin n) + 2) ^ (Δ.totalDegree + 1) *
        (1 + matrixNormSumDef ξ) ^ (Δ.totalDegree + 1)) := by gcongr
    _ = _ := by ring

theorem norm_exists_lem_104 (sh : IsMvpolyPolyDerivNeZeroPred) (abelian_heights_eq_lem_3072 : HeightGap) {X : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X n}
    (hU : U.IsMvpolyPolyAbsNeZeroPred2) {ι : Type*} [Finite ι] {F : ι → X → ℂ} (hF : ∀ i, U.MatrixLinearNs1264 (F i)) :
    ∃ a : ℕ, ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ξ r σ, U.IsDiffOnDiffMemPred (ball ξ r) σ → r ≤ c * artin_galois_eq_lem_56 U.Δ ξ →
      ∀ i, ∀ ζ ∈ ball ξ r, artin_galois_eq_lem_56 U.Δ ξ ^ a * ‖F i (σ ζ) - F i (σ ξ)‖ ≤ C * ‖ζ - ξ‖ := by
  obtain ⟨c, hc, K, hK, h_le_hyp_15204⟩ := mvpoly_poly_exists_lem_110 abelian_heights_eq_lem_3072 U.Δ
  obtain ⟨b, C, hC, hb⟩ := norm_exists_lem_44 hF
  refine ⟨b + 1, c, hc, 2 * (K ^ b * C) / c, by positivity, fun ξ r σ hσ hr i ζ hζ => ?_⟩
  have hξ : ξ ∈ ball ξ r := mem_ball_self (pos_of_mem_ball hζ)
  have hs : ball ξ r ⊆ ball ξ (c * artin_galois_eq_lem_56 U.Δ ξ) := ball_subset_ball hr
  have hρ : 0 < artin_galois_eq_lem_56 U.Δ ξ := (mul_pos_iff_of_pos_left hc).1 (pos_of_mem_ball (hs hζ))
  obtain ⟨h_mem_hyp_1556, h_le_hyp_3124⟩ := hσ.2.2 ξ hξ
  obtain ⟨τ, hτ, e⟩ := convex_measure_exists_of_mvpoly_poly_lem_4 sh hU isOpen_ball (convex_ball ξ (c * artin_galois_eq_lem_56 U.Δ ξ))
    (fun z hz => (h_le_hyp_15204 ξ z hz).1) h_mem_hyp_1556 (h_le_hyp_3124.symm ▸ hs hξ)
  rw [h_le_hyp_3124] at e
  have heq : EqOn τ σ (ball ξ r) :=
    convex_measure_prop_lem_624 sh hU (polynomial_rings_prop_lem_960 hτ isOpen_ball hs) hσ (convex_ball ξ r).isPreconnected hξ e
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ z ∈ ball ξ (c * artin_galois_eq_lem_56 U.Δ ξ), artin_galois_eq_lem_56 U.Δ ξ ^ b * ‖F i (τ z)‖ ≤ K ^ b * C := fun z hz => by
    have h₁ := hb i (τ z) (hτ.2.2 z hz).1
    rw [(hτ.2.2 z hz).2] at h₁
    calc _ ≤ (K * artin_galois_eq_lem_56 U.Δ z) ^ b * ‖F i (τ z)‖ := by gcongr; exact (h_le_hyp_15204 ξ z hz).2
      _ = K ^ b * (artin_galois_eq_lem_56 U.Δ z ^ b * ‖F i (τ z)‖) := by ring
      _ ≤ _ := by gcongr
  have hmaps : MapsTo (F i ∘ τ) (ball ξ (c * artin_galois_eq_lem_56 U.Δ ξ))
      (closedBall ((F i ∘ τ) ξ) (2 * (K ^ b * C) / artin_galois_eq_lem_56 U.Δ ξ ^ b)) := fun z hz => by
    rw [mem_closedBall_iff_norm, le_div_iff₀' (by positivity)]
    calc _ ≤ artin_galois_eq_lem_56 U.Δ ξ ^ b * (‖F i (τ z)‖ + ‖F i (τ ξ)‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith [supp_coeff_le_of_mvpoly_poly_lem_80 z hz, supp_coeff_le_of_mvpoly_poly_lem_80 ξ (hs hξ)]
  have key := Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hF i).1 _ _ hτ) hmaps (hs hζ)
  simp only [Function.comp_apply, dist_eq_norm, heq hζ, e] at key
  calc _ ≤ artin_galois_eq_lem_56 U.Δ ξ ^ (b + 1) * (2 * (K ^ b * C) / artin_galois_eq_lem_56 U.Δ ξ ^ b / (c * artin_galois_eq_lem_56 U.Δ ξ) * ‖ζ - ξ‖) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

end Arithmetic2.MilnorWood.MatrixLinearNs116
