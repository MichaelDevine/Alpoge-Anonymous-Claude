import Proofs.Valuation.ValuationDerivationKaehlerMem

open KaehlerDifferential Polynomial

namespace aux_sym_5167.AuxNs5216.AuxNs5016

variable {k E : Type} [Field k] [Field E] [Algebra k E]

private theorem alg_hom_aeval_eq_of_poly_lem_22 {K : Type} [Field K] [Algebra K E] (u : E) (p : K[X]) :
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

theorem alg_hom_mem_of_galois_lem_2 {K : Type} [Field K] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (O : ValuationSubring E) {u : E} (hu : O.valuation u = 1)
    (hconj : ∀ σ : E ≃ₐ[K] E, σ u = u ∨ O.valuation (σ u) < 1) :
    aux_sym_7139 k u ∈ aux_decl_422 k O (Set.range (algebraMap K E)) := by
  classical
  set P := minpoly K u
  have hint : IsIntegral K u := Algebra.IsIntegral.isIntegral u
  have h_step_16576 : P.Monic := minpoly.monic hint
  have hsplit : (P.map (algebraMap K E)).Splits := IsGalois.splits K u
  have hsep : P.Separable := Algebra.IsSeparable.isSeparable K u
  have h_step_11422 : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
  have aux_sym_5102 : ∀ r ∈ (P.map (algebraMap K E)).roots, r = u ∨ O.valuation r < 1 := by
    intro r hr
    have hr' : aeval r P = 0 := by
      rw [mem_roots (h_step_16576.map _).ne_zero, IsRoot, eval_map_algebraMap] at hr
      exact hr
    have aux_sym_2099 : P = minpoly K r := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hr' h_step_16576
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) E).1 aux_sym_2099.symm
    subst hσ
    exact hconj σ
  have h_step_5566 : ∀ r ∈ (P.map (algebraMap K E)).roots, r ∈ O := by
    intro r hr
    rcases aux_sym_5102 r hr with h | h
    · exact h ▸ h_step_11422
    · exact (O.valuation_le_one_iff r).1 h.le
  have h_step_36023 : ∀ i, algebraMap K E (P.coeff i) ∈ O := by
    have hl := hsplit.mem_lift_of_roots_mem_range (h_step_16576.map _) O.subtype
      (fun r hr => ⟨⟨r, h_step_5566 r hr⟩, rfl⟩)
    intro i
    obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts _).1 hl i
    rw [← coeff_map, ← hx]
    exact x.2
  set Q := aeval u (derivative P) with hQ
  have h_step_8187 : O.valuation Q = 1 := by
    have aux_sym_9599 : u ∈ (P.map (algebraMap K E)).roots := by
      rw [mem_roots (h_step_16576.map _).ne_zero, IsRoot, eval_map_algebraMap]
      exact minpoly.aeval K u
    have hnd : (P.map (algebraMap K E)).roots.Nodup := nodup_roots (hsep.map)
    have e : Q = (((P.map (algebraMap K E)).roots.erase u).map (u - ·)).prod := by
      rw [hQ, ← hsplit.eval_root_derivative (h_step_16576.map _) aux_sym_9599, derivative_map, eval_map_algebraMap]
    rw [e, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    rw [hnd.mem_erase_iff] at hr
    have hlt : O.valuation r < O.valuation u := by
      rcases aux_sym_5102 r hr.2 with h | h
      · exact absurd h hr.1
      · rwa [hu]
    simp only [Function.comp_apply]
    rw [Valuation.map_sub_eq_of_lt_left _ hlt, hu]
  set S := P.sum fun i c => u ^ i • D k E (algebraMap K E c) with hS
  have h_step_34360 : S ∈ aux_decl_422 k O (Set.range (algebraMap K E)) := by
    rw [hS, Polynomial.sum]
    exact Submodule.sum_mem _ fun i _ => aux_mem_lem_152 (O.pow_mem h_step_11422 i) (alg_hom_mem_lem_41 (h_step_36023 i))
  have aux_sym_6647 : Q • D k E u + S = 0 := by
    rw [hQ, hS, ← alg_hom_aeval_eq_of_poly_lem_22, minpoly.aeval, map_zero]
  have h_step_17208 : Q ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_8187
    exact zero_ne_one h_step_8187
  have h_step_32482 : D k E u = Q⁻¹ • (-S) := by
    calc D k E u = Q⁻¹ • (Q • D k E u) := by rw [smul_smul, inv_mul_cancel₀ h_step_17208, one_smul]
      _ = Q⁻¹ • (-S) := by rw [eq_neg_of_add_eq_zero_left aux_sym_6647]
  have h_step_30905 : ∀ x : E, O.valuation x = 1 → x⁻¹ ∈ O := fun x hx =>
    (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hx, inv_one])
  rw [aux_sym_7139, h_step_32482]
  exact aux_mem_lem_152 (h_step_30905 u hu) (aux_mem_lem_152 (h_step_30905 Q h_step_8187) (Submodule.neg_mem _ h_step_34360))

end aux_sym_5167.AuxNs5216.AuxNs5016
