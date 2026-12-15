import Proofs.PolynomialRings.MatrixLinearNs116PolynomialArtinGaloisEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace PolynomialRingsNs1474

private def mvpolyPolyIdealDef_152 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X n) (g : X → ℝ) : Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {Q | ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
    artin_galois_eq_lem_56 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * g x}
  zero_mem' := ⟨0, 0, fun x _ => by simp⟩
  add_mem' := by
    rintro Q Q' ⟨a, C, h⟩ ⟨a', C', h'⟩
    obtain ⟨K, hK, k⟩ := polynomial_rings_exists_lem_504 U.Δ (Nat.le_add_right a a')
    obtain ⟨K', hK', k'⟩ := polynomial_rings_exists_lem_504 U.Δ (Nat.le_add_left a' a)
    refine ⟨a + a', K * C + K' * C', fun x hx => ?_⟩
    have h₀ := pow_nonneg (mvpoly_poly_iff_lem_110 U.Δ (U.p x)) (a + a')
    calc _ ≤ artin_galois_eq_lem_56 U.Δ (U.p x) ^ (a + a') *
          (‖MvPolynomial.eval (U.p x) Q‖ + ‖MvPolynomial.eval (U.p x) Q'‖) := by
          rw [map_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h₀
      _ ≤ K * artin_galois_eq_lem_56 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ +
          K' * artin_galois_eq_lem_56 U.Δ (U.p x) ^ a' * ‖MvPolynomial.eval (U.p x) Q'‖ := by
          rw [mul_add]; gcongr; exacts [k _, k' _]
      _ ≤ K * (C * g x) + K' * (C' * g x) := by
          rw [mul_assoc, mul_assoc]; gcongr K * ?_ + K' * ?_; exacts [h x hx, h' x hx]
      _ = _ := by ring
  smul_mem' := by
    rintro P Q ⟨a, C, h⟩
    obtain ⟨B, hB, b⟩ := exp_norm_le_of_mvpoly_poly_lem P
    obtain ⟨K, hK, k⟩ := polynomial_rings_exists_lem_166 U.Δ
    refine ⟨a + P.totalDegree, B * K ^ P.totalDegree * C, fun x hx => ?_⟩
    have h₀ := mvpoly_poly_iff_lem_110 U.Δ (U.p x)
    have h₁ := (cont_lt_lem_10 (U.p x)).le
    calc _ = artin_galois_eq_lem_56 U.Δ (U.p x) ^ P.totalDegree * ‖MvPolynomial.eval (U.p x) P‖ *
          (artin_galois_eq_lem_56 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by
          rw [smul_eq_mul, map_mul, norm_mul]; ring
      _ ≤ artin_galois_eq_lem_56 U.Δ (U.p x) ^ P.totalDegree * (B * (1 + matrixNormSumDef (U.p x)) ^ P.totalDegree) *
          (artin_galois_eq_lem_56 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by gcongr; exact b _
      _ = B * (artin_galois_eq_lem_56 U.Δ (U.p x) * (1 + matrixNormSumDef (U.p x))) ^ P.totalDegree *
          (artin_galois_eq_lem_56 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by rw [mul_pow]; ring
      _ ≤ B * K ^ P.totalDegree * (C * g x) := by gcongr B * ?_ ^ _ * ?_; exacts [k _, h x hx]
      _ = _ := by ring

theorem polynomial_rings_exists_of_mvpoly_poly_lem_46 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X n) {g : X → ℝ}
    (h : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ) (C : ℝ),
      MvPolynomial.eval ξ Q ≠ 0 ∧ ∀ x ∈ U.Ω, artin_galois_eq_lem_56 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * g x) :
    ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω, artin_galois_eq_lem_56 U.Δ (U.p x) ^ a ≤ C * g x := by
  have hΔ : U.Δ ∈ (mvpolyPolyIdealDef_152 U g).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro ξ hξ
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨Q, a, C, hQ, hC⟩ := h ξ coeff_ne_zero_of_val_lem
    exact hQ (hξ Q ⟨a, C, hC⟩)
  obtain ⟨k, a, C, hC⟩ := hΔ
  refine ⟨a + k, C, fun x hx => le_trans ?_ (hC x hx)⟩
  have h₀ := mvpoly_poly_iff_lem_110 U.Δ (U.p x)
  rw [pow_add, map_pow, norm_pow]
  gcongr
  exact mvpoly_poly_tot_deg_le_lem_94 _ _

end PolynomialRingsNs1474

end Arithmetic2.MilnorWood.MatrixLinearNs116
