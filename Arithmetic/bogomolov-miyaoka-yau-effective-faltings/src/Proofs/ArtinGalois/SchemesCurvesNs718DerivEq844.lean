import Proofs.SchemesCurves.SchemesCurvesNs718SchemesCurvesMem

open KaehlerDifferential Polynomial

namespace Arithmetic2.WittSubspaceNs904.SchemesCurvesNs718

variable {k E : Type} [Field k] [Field E] [Algebra k E]

private theorem deriv_eq_lem_844 {K : Type} [Field K] [Algebra K E] (u : E) (p : K[X]) :
    D k E (aeval u p) = aeval u (derivative p) • D k E u +
      p.sum fun i c => u ^ i • D k E (algebraMap K E c) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, derivative_add, map_add, add_smul,
      Polynomial.sum_add_index _ _ _ (fun i => by simp) (fun i a b => by simp [smul_add])]
    abel
  | monomial n c =>
    rw [aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, derivative_monomial, aeval_monomial,
      sum_monomial_index _ _ (by simp)]
    congr 1
    rw [map_mul, map_natCast, ← Nat.cast_smul_eq_nsmul E, smul_smul, smul_smul]

theorem artin_galois_mem_of_galois_val_lem_4 {K : Type} [Field K] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (O : ValuationSubring E) {u : E} (hu : O.valuation u = 1)
    (hconj : ∀ σ : E ≃ₐ[K] E, σ u = u ∨ O.valuation (σ u) < 1) :
    primeDef_174 k u ∈ submodule_eq_lem_8 k O (Set.range (algebraMap K E)) := by
  classical
  set P := minpoly K u
  have hint : IsIntegral K u := Algebra.IsIntegral.isIntegral u
  have h_step_hyp_18768 : P.Monic := minpoly.monic hint
  have hsplit : (P.map (algebraMap K E)).Splits := IsGalois.splits K u
  have hsep : P.Separable := Algebra.IsSeparable.isSeparable K u
  have h_mem_hyp_922 : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ r ∈ (P.map (algebraMap K E)).roots, r = u ∨ O.valuation r < 1 := by
    intro r hr
    have hr' : aeval r P = 0 := by
      rw [mem_roots (h_step_hyp_18768.map _).ne_zero, IsRoot, eval_map_algebraMap] at hr
      exact hr
    have artin_galois_exists_of_submodule_matrix_lem : P = minpoly K r := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hr' h_step_hyp_18768
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) E).1 artin_galois_exists_of_submodule_matrix_lem.symm
    subst hσ
    exact hconj σ
  have h_mem_hyp_472 : ∀ r ∈ (P.map (algebraMap K E)).roots, r ∈ O := by
    intro r hr
    rcases witt_subspace_prop_of_mvpoly_poly_lem_138 r hr with h | h
    · exact h ▸ h_mem_hyp_922
    · exact (O.valuation_le_one_iff r).1 h.le
  have h_step_hyp_40776 : ∀ i, algebraMap K E (P.coeff i) ∈ O := by
    have hl := hsplit.mem_lift_of_roots_mem_range (h_step_hyp_18768.map _) O.subtype
      (fun r hr => ⟨⟨r, h_mem_hyp_472 r hr⟩, rfl⟩)
    intro i
    obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts _).1 hl i
    rw [← coeff_map, ← hx]
    exact x.2
  set Q := aeval u (derivative P) with hQ
  have h_step_hyp_9322 : O.valuation Q = 1 := by
    have complex_analytic_ne_zero_lem_68 : u ∈ (P.map (algebraMap K E)).roots := by
      rw [mem_roots (h_step_hyp_18768.map _).ne_zero, IsRoot, eval_map_algebraMap]
      exact minpoly.aeval K u
    have hnd : (P.map (algebraMap K E)).roots.Nodup := nodup_roots (hsep.map)
    have e : Q = (((P.map (algebraMap K E)).roots.erase u).map (u - ·)).prod := by
      rw [hQ, ← hsplit.eval_root_derivative (h_step_hyp_18768.map _) complex_analytic_ne_zero_lem_68, derivative_map, eval_map_algebraMap]
    rw [e, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    rw [hnd.mem_erase_iff] at hr
    have hlt : O.valuation r < O.valuation u := by
      rcases witt_subspace_prop_of_mvpoly_poly_lem_138 r hr.2 with h | h
      · exact absurd h hr.1
      · rwa [hu]
    simp only [Function.comp_apply]
    rw [Valuation.map_sub_eq_of_lt_left _ hlt, hu]
  set S := P.sum fun i c => u ^ i • D k E (algebraMap K E c) with hS
  have h_mem_hyp_2668 : S ∈ submodule_eq_lem_8 k O (Set.range (algebraMap K E)) := by
    rw [hS, Polynomial.sum]
    exact Submodule.sum_mem _ fun i _ => schemes_curves_mem_lem_38 (O.pow_mem h_mem_hyp_922 i) (schemes_curves_mem_lem_294 (h_step_hyp_40776 i))
  have witt_subspace_eq_zero_lem_174 : Q • D k E u + S = 0 := by
    rw [hQ, hS, ← deriv_eq_lem_844, minpoly.aeval, map_zero]
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_hyp_9322
    exact zero_ne_one h_step_hyp_9322
  have h_step_hyp_36800 : D k E u = Q⁻¹ • (-S) := by
    calc D k E u = Q⁻¹ • (Q • D k E u) := by rw [smul_smul, inv_mul_cancel₀ h_ne_zero_hyp_604, one_smul]
      _ = Q⁻¹ • (-S) := by rw [eq_neg_of_add_eq_zero_left witt_subspace_eq_zero_lem_174]
  have h_step_hyp_35052 : ∀ x : E, O.valuation x = 1 → x⁻¹ ∈ O := fun x hx =>
    (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hx, inv_one])
  rw [primeDef_174, h_step_hyp_36800]
  exact schemes_curves_mem_lem_38 (h_step_hyp_35052 u hu) (schemes_curves_mem_lem_38 (h_step_hyp_35052 Q h_step_hyp_9322) (Submodule.neg_mem _ h_mem_hyp_2668))

end Arithmetic2.WittSubspaceNs904.SchemesCurvesNs718
