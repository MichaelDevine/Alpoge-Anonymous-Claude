import Proofs.ConvexMeasure.MatrixLinearNs116SumMem1240
import Proofs.PolynomialRings.MatrixLinearNs116PolynomialArtinGaloisEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace PolynomialRingsNs1474

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

theorem mvpoly_poly_norm_exists_lem_12 (sh : IsMvpolyPolyDerivNeZeroPred) (li : Liouville) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {f : X → ℂ} (hf : U.MatrixLinearNs1264 f) :
    ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ), ∃ C > (0 : ℝ),
      (∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (∀ x ∈ U.abs_le_lem_6 ξ, f x ≠ 0) → MvPolynomial.eval ξ Q ≠ 0) ∧
      ∀ x ∈ U.Ω, artin_galois_eq_lem_56 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * ‖f x‖ := by
  obtain ⟨artin_galois_prop_lem_1672, a, C₀, hC₀⟩ := hf
  set m := a * (U.Δ.totalDegree + 1)
  set F : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ a * f x with hF
  have hC : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
  set C := max C₀ 1
  have h_le_hyp_6994 : ∀ x ∈ U.Ω, ‖F x‖ ≤ C * (1 + matrixNormSumDef (U.p x)) ^ m := fun x hx => by
    rw [hF, norm_mul, norm_pow]
    exact (hC₀ x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos (cont_lt_lem_10 _) _).le)
  obtain ⟨Q, hQ⟩ := mvpoly_poly_ne_zero_of_norm_lem sh li hU (schemes_curves_prop_of_matrix_lem_10 (core_arithmetic_eq_lem_24576 (mvpoly_poly_tot_deg_exists_lem_30 U.Δ) a) artin_galois_prop_lem_1672) h_le_hyp_6994
  obtain ⟨C', hC', hΔ⟩ := exp_norm_le_of_mvpoly_poly_lem U.Δ
  obtain ⟨K, hK, h_le_hyp_2772⟩ := polynomial_rings_exists_lem_166 U.Δ
  refine ⟨Q, m * U.deg_ne_lem + U.Δ.totalDegree * a, K ^ (m * U.deg_ne_lem + U.Δ.totalDegree * a) * (C ^ U.deg_ne_lem * C' ^ a),
    by positivity, fun ξ hξ coeff_ne_zero_of_val_lem => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr, σ, -, -, hb⟩ := mvpoly_poly_ne_zero_lem_212 sh hU hξ
    have hbij := hb ξ (mem_ball_self hr)
    rw [← hQ ξ hξ, prod_mem_lem_366 hbij]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    have hi := hbij.mapsTo (mem_univ i)
    exact mul_ne_zero (pow_ne_zero _ (hU.2.1 _ hi.1)) (coeff_ne_zero_of_val_lem _ hi)
  · have hξ := hU.2.1 x hx
    obtain ⟨r, hr, σ, -, -, hb⟩ := mvpoly_poly_ne_zero_lem_212 sh hU hξ
    have hbij := hb _ (mem_ball_self hr)
    obtain ⟨j, -, hj⟩ := hbij.surjOn (show x ∈ U.abs_le_lem_6 (U.p x) from ⟨hx, rfl⟩)
    set T := 1 + matrixNormSumDef (U.p x)
    have hT : 1 ≤ T := norm_le_lem_202 _
    have hB : 1 ≤ C * T ^ m := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hT)
    have h_prod_mem_hyp_4 : ∏ i ∈ Finset.univ.erase j, ‖F (σ i (U.p x))‖ ≤ (C * T ^ m) ^ U.deg_ne_lem := by
      refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (g := fun _ => C * T ^ m) fun i _ => ?_).trans ?_
      · have hi := hbij.mapsTo (mem_univ i)
        have := h_le_hyp_6994 _ hi.1
        rwa [show U.p (σ i (U.p x)) = U.p x from hi.2] at this
      · rw [Finset.prod_const]
        exact pow_le_pow_right₀ hB ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)
    have h_mem_hyp_1032 : ‖MvPolynomial.eval (U.p x) Q‖ ≤ (C' * T ^ U.Δ.totalDegree) ^ a * ‖f x‖ * (C * T ^ m) ^ U.deg_ne_lem := by
      rw [← hQ _ hξ, prod_mem_lem_366 hbij, norm_prod,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), show σ j (U.p x) = x from hj]
      refine mul_le_mul ?_ h_prod_mem_hyp_4 (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hΔ _) _) (norm_nonneg _)
    have hρ := mvpoly_poly_iff_lem_110 U.Δ (U.p x)
    calc artin_galois_eq_lem_56 U.Δ (U.p x) ^ (m * U.deg_ne_lem + U.Δ.totalDegree * a) * ‖MvPolynomial.eval (U.p x) Q‖
        ≤ artin_galois_eq_lem_56 U.Δ (U.p x) ^ (m * U.deg_ne_lem + U.Δ.totalDegree * a) *
          ((C' * T ^ U.Δ.totalDegree) ^ a * ‖f x‖ * (C * T ^ m) ^ U.deg_ne_lem) :=
          mul_le_mul_of_nonneg_left h_mem_hyp_1032 (pow_nonneg hρ _)
      _ = (artin_galois_eq_lem_56 U.Δ (U.p x) * T) ^ (m * U.deg_ne_lem + U.Δ.totalDegree * a) * (C ^ U.deg_ne_lem * C' ^ a * ‖f x‖) := by
          simp only [mul_pow, pow_add, pow_mul]; ring
      _ ≤ K ^ (m * U.deg_ne_lem + U.Δ.totalDegree * a) * (C ^ U.deg_ne_lem * C' ^ a * ‖f x‖) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (h_le_hyp_2772 _) _) (by positivity)
      _ = _ := by ring

end PolynomialRingsNs1474

end Arithmetic2.MilnorWood.MatrixLinearNs116
