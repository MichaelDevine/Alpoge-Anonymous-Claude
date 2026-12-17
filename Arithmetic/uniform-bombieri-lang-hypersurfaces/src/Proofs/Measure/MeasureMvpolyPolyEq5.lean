import Proofs.Convex.ConvexMeasureMvpolyEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace MeasureMvpolyNs2

theorem mvpoly_poly_eq_of_prod_lem {n d : ℕ} {S : Set (AuxStruct22 n)} {F : AuxStruct22 n → ℂ → ℂ}
    (hF : ∀ ξ ∈ S, ∃ y : Fin d → ℂ, ∀ s, F ξ s = ∏ i, (s - y i))
    (hQ : ∀ s, ∃ Q : MvPolynomial (Fin n) ℂ, ∀ ξ ∈ S, F ξ s = MvPolynomial.eval ξ Q) :
    ∃ P : Polynomial (MvPolynomial (Fin n) ℂ), ∀ ξ ∈ S, ∀ s, P.eval₂ (MvPolynomial.eval ξ) s = F ξ s := by
  classical
  choose Q hQ using hQ
  set v : Fin (d + 1) → ℂ := fun j => (j : ℕ)
  have aux_sym_6589 : Set.InjOn v (Finset.univ : Finset (Fin (d + 1))) := fun i _ j _ h =>
    Fin.ext (Nat.cast_injective (R := ℂ) h)
  refine ⟨∑ j, Polynomial.C (Q (v j)) * (Lagrange.basis Finset.univ v j).map MvPolynomial.C, fun ξ hξ s => ?_⟩
  obtain ⟨y, hy⟩ := hF ξ hξ
  set G : Polynomial ℂ := ∏ i, (Polynomial.X - Polynomial.C (y i)) with hG
  have h_step_23409 : ∀ t, G.eval t = F ξ t := fun t => by simp [hG, hy, Polynomial.eval_prod]
  have aux_sym_8921 : G.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [hG, Polynomial.degree_prod]
    simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
    exact_mod_cast Nat.lt_succ_self d
  have hC : (MvPolynomial.eval ξ).comp MvPolynomial.C = RingHom.id ℂ := RingHom.ext fun c => by simp
  rw [← h_step_23409 s, Lagrange.eq_interpolate aux_sym_6589 aux_sym_8921, Lagrange.interpolate_apply, Polynomial.eval₂_finsetSum,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, hC, Polynomial.eval₂_id, Polynomial.eval_mul,
    Polynomial.eval_C, h_step_23409, hQ _ ξ hξ]

end MeasureMvpolyNs2

theorem aux_lem_16182 : auxDef_11452 := by
  intro sh li n X _ U hU
  refine ⟨mvpoly_eval_of_complex_lem_5, fun f g hf hg => ⟨aux_lem_7519 hf hg, aux_lem_8303 hf hg⟩, fun f g => aux_lem_3531,
    fun f hf => ?_⟩
  obtain ⟨aux_sym_5811, a, C, hC⟩ := hf
  refine ⟨a, MeasureMvpolyNs2.mvpoly_poly_eq_of_prod_lem (d := U.aux_sym_377) (S := {ξ | MvPolynomial.eval ξ U.Δ ≠ 0})
    (F := fun ξ s => ∏ᶠ x ∈ U.aux_sym_124 ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)) (fun ξ hξ => ?_) fun s => ?_⟩
  · obtain ⟨r, hr, σ, -, -, hσ⟩ := mvpoly_dist_ne_zero_lem_2 sh hU hξ
    exact ⟨fun i => MvPolynomial.eval ξ U.Δ ^ a * f (σ i ξ), fun s =>
      prod_eq_lem_154 (hσ ξ (mem_ball_self hr)) _⟩
  · obtain ⟨Q, hQ⟩ := mvpoly_complex_ne_zero_of_norm_lem sh li hU
      (f := fun x => s - MvPolynomial.eval (U.p x) U.Δ ^ a * f x)
      (aux_lem_11866 (of_complex_lem_225 s) (aux_sym_8660 (aux_lem_31749 (eval_of_mvpoly_complex_lem_15 U.Δ) a) aux_sym_5811)) (m := a * (U.Δ.totalDegree + 1))
      (C := ‖s‖ + C) fun x hx => by
        have h₁ : 1 ≤ (1 + aux_sym_1914 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := one_le_pow₀ (aux_le_lem_1620 _)
        have h₂ := hC x hx
        have h₃ := norm_sub_le s (MvPolynomial.eval (U.p x) U.Δ ^ a * f x)
        rw [norm_mul, norm_pow] at h₃
        nlinarith [norm_nonneg s]
    refine ⟨Q, fun ξ hξ => (finprod_mem_congr rfl fun x hx => ?_).trans (hQ ξ hξ)⟩
    rw [show U.p x = ξ from hx.2]

end aux_sym_5167.aux_sym_7962.AuxNs362
