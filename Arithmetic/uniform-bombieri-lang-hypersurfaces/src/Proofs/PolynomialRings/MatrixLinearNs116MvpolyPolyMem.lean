import Proofs.ConvexMeasure.MatrixLinearNs116SumMem1240

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace PolynomialRingsNs294

theorem mvpoly_poly_mem_lem_242 {n d : ℕ} {S : Set (Space2 n)} {F : Space2 n → ℂ → ℂ}
    (hF : ∀ ξ ∈ S, ∃ y : Fin d → ℂ, ∀ s, F ξ s = ∏ i, (s - y i))
    (hQ : ∀ s, ∃ Q : MvPolynomial (Fin n) ℂ, ∀ ξ ∈ S, F ξ s = MvPolynomial.eval ξ Q) :
    ∃ P : Polynomial (MvPolynomial (Fin n) ℂ), ∀ ξ ∈ S, ∀ s, P.eval₂ (MvPolynomial.eval ξ) s = F ξ s := by
  classical
  choose Q hQ using hQ
  set v : Fin (d + 1) → ℂ := fun j => (j : ℕ)
  have core_arithmetic_eq_lem_15176 : Set.InjOn v (Finset.univ : Finset (Fin (d + 1))) := fun i _ j _ h =>
    Fin.ext (Nat.cast_injective (R := ℂ) h)
  refine ⟨∑ j, Polynomial.C (Q (v j)) * (Lagrange.basis Finset.univ v j).map MvPolynomial.C, fun ξ hξ s => ?_⟩
  obtain ⟨y, hy⟩ := hF ξ hξ
  set G : Polynomial ℂ := ∏ i, (Polynomial.X - Polynomial.C (y i)) with hG
  have h_step_hyp_26470 : ∀ t, G.eval t = F ξ t := fun t => by simp [hG, hy, Polynomial.eval_prod]
  have IsPolyCoeffNatDegLePred6 : G.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [hG, Polynomial.degree_prod]
    simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
    exact_mod_cast Nat.lt_succ_self d
  have hC : (MvPolynomial.eval ξ).comp MvPolynomial.C = RingHom.id ℂ := RingHom.ext fun c => by simp
  rw [← h_step_hyp_26470 s, Lagrange.eq_interpolate core_arithmetic_eq_lem_15176 IsPolyCoeffNatDegLePred6, Lagrange.interpolate_apply, Polynomial.eval₂_finsetSum,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, hC, Polynomial.eval₂_id, Polynomial.eval_mul,
    Polynomial.eval_C, h_step_hyp_26470, hQ _ ξ hξ]

end PolynomialRingsNs294

theorem polynomial_rings_eq_lem_3606 : IsPolynomialRingsEqPred1352 := by
  intro sh li n X _ U hU
  refine ⟨mvpoly_poly_eq_lem_316, fun f g hf hg => ⟨polynomial_rings_eq_lem_1602 hf hg, polynomial_rings_eq_lem_1782 hf hg⟩, fun f g => polynomial_rings_eq_lem_742,
    fun f hf => ?_⟩
  obtain ⟨artin_galois_prop_lem_1672, a, C, hC⟩ := hf
  refine ⟨a, PolynomialRingsNs294.mvpoly_poly_mem_lem_242 (d := U.deg_ne_lem) (S := {ξ | MvPolynomial.eval ξ U.Δ ≠ 0})
    (F := fun ξ s => ∏ᶠ x ∈ U.abs_le_lem_6 ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)) (fun ξ hξ => ?_) fun s => ?_⟩
  · obtain ⟨r, hr, σ, -, -, hσ⟩ := mvpoly_poly_ne_zero_lem_212 sh hU hξ
    exact ⟨fun i => MvPolynomial.eval ξ U.Δ ^ a * f (σ i ξ), fun s =>
      prod_mem_lem_366 (hσ ξ (mem_ball_self hr)) _⟩
  · obtain ⟨Q, hQ⟩ := mvpoly_poly_ne_zero_of_norm_lem sh li hU
      (f := fun x => s - MvPolynomial.eval (U.p x) U.Δ ^ a * f x)
      (convex_measure_eq_lem_2720 (convex_measure_eq_lem_2010 s) (schemes_curves_prop_of_matrix_lem_10 (core_arithmetic_eq_lem_24576 (mvpoly_poly_tot_deg_exists_lem_30 U.Δ) a) artin_galois_prop_lem_1672)) (m := a * (U.Δ.totalDegree + 1))
      (C := ‖s‖ + C) fun x hx => by
        have h₁ : 1 ≤ (1 + matrixNormSumDef (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := one_le_pow₀ (norm_le_lem_202 _)
        have h₂ := hC x hx
        have h₃ := norm_sub_le s (MvPolynomial.eval (U.p x) U.Δ ^ a * f x)
        rw [norm_mul, norm_pow] at h₃
        nlinarith [norm_nonneg s]
    refine ⟨Q, fun ξ hξ => (finprod_mem_congr rfl fun x hx => ?_).trans (hQ ξ hξ)⟩
    rw [show U.p x = ξ from hx.2]

end Arithmetic2.MilnorWood.MatrixLinearNs116
