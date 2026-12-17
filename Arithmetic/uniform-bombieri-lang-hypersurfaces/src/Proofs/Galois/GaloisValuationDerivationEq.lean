import Proofs.Galois.GaloisPolyAlgHomNe
import Proofs.Valuation.ValuationPolySubringLe

namespace aux_sym_5167.AuxNs5216.AuxNs6169

open Polynomial

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k E] [Algebra K E]

private theorem kaehler_eq_lem_13 (y : E) : KaehlerDifferential.D k E y = y • aux_sym_7139 k y := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [aux_sym_7139, smul_smul, mul_inv_cancel₀ hy, one_smul]

private theorem eval_sum_of_poly_lem_2 (q : E[X]) (γ : E) :
    KaehlerDifferential.D k E (q.eval γ) = q.sum (fun j c => γ ^ j • KaehlerDifferential.D k E c) +
      (derivative q).eval γ • KaehlerDifferential.D k E γ := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, map_add, hp, hq, sum_add_index _ _ _ (fun j => by simp)
      (fun j a b => by rw [map_add, smul_add]), derivative_add, eval_add, add_smul]
    abel
  | monomial n c =>
    rw [eval_monomial, sum_monomial_index _ _ (by simp), derivative_monomial,
      eval_monomial, Derivation.leibniz,
      Derivation.leibniz_pow]
    module

theorem alg_hom_mem_of_galois_lem
    [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E)
    (hσ : ∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O)
    {γ : E} (hγ : γ ≠ 0) (hsep : ∀ σ : E ≃ₐ[K] E, σ γ = γ ∨ O.valuation (σ γ - γ) = O.valuation γ) :
    aux_sym_7139 k γ ∈ aux_decl_422 k O (Set.range (algebraMap K E)) := by
  classical
  obtain ⟨hcard, -, aux_sym_1515, hdist⟩ := poly_alg_hom_ne_of_galois_lem O hσ hsep
  set v := O.valuation
  set P := minpoly K γ
  set Q := P.map (algebraMap K E) with hQ
  have hint : IsIntegral K γ := Algebra.IsIntegral.isIntegral γ
  have h_step_30683 : Q.Monic := (minpoly.monic hint).map _
  have h_step_17269 : Q.natDegree = P.natDegree := natDegree_map _
  have hd : 0 < P.natDegree := minpoly.natDegree_pos hint
  have h_step_17208 : Q ≠ 0 := h_step_30683.ne_zero
  rw [aroots_def] at hcard aux_sym_1515 hdist
  have h_step_52983 : Multiset.card Q.roots = Q.natDegree :=
    le_antisymm (card_roots' Q) (by rw [h_step_17269, ← hcard]; exact Multiset.toFinset_card_le _)
  have h_step_35044 : Q.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by rw [hcard, h_step_52983, h_step_17269])
  have h_step_1803 : Q.eval γ = 0 := by rw [hQ, eval_map_algebraMap, minpoly.aeval]
  have h_step_8290 : γ ∈ Q.roots := (mem_roots h_step_17208).mpr h_step_1803
  have aux_sym_2511 : (derivative Q).eval γ = ((Q.roots.erase γ).map fun a => γ - a).prod := by
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_step_30683 h_step_52983]
    exact eval_multiset_prod_X_sub_C_derivative h_step_8290
  have h_step_16772 : v ((derivative Q).eval γ) = v γ ^ (P.natDegree - 1) := by
    rw [aux_sym_2511, map_multiset_prod, Multiset.map_map, Multiset.map_congr rfl (g := fun _ => v γ) ?_,
      Multiset.map_const', Multiset.prod_replicate, Multiset.card_erase_of_mem h_step_8290, h_step_52983, h_step_17269,
      Nat.pred_eq_sub_one]
    intro a ha
    have ha' := h_step_35044.mem_erase_iff.mp ha
    exact hdist γ (Multiset.mem_toFinset.mpr h_step_8290) a (Multiset.mem_toFinset.mpr ha'.2)
      (Ne.symm ha'.1)
  set g := γ * (derivative Q).eval γ with hg
  have h_step_9735 : v g = v γ ^ P.natDegree := by
    rw [hg, map_mul, h_step_16772, ← pow_succ', Nat.sub_add_cancel hd]
  have hg0 : g ≠ 0 := by
    intro h
    have h' := h_step_9735
    rw [h, map_zero] at h'
    exact pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hγ) h'.symm
  have hbound : ∀ j, v (Q.coeff j * γ ^ j) ≤ v γ ^ P.natDegree := by
    intro j
    by_cases hj : j = Q.natDegree
    · rw [hj, ← leadingCoeff, h_step_30683.leadingCoeff, one_mul, map_pow, h_step_17269]
    · rw [← eraseLead_coeff_of_ne j hj]
      apply coeff_le_of_poly_finset_lem O Q.roots.toFinset hγ aux_sym_1515 hdist
      · rw [hcard, ← h_step_17269]
        rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero Q with h | h
        · exact h
        · rw [h, natDegree_zero, h_step_17269]
          exact hd
      · intro r hr
        have hr0 : Q.eval r = 0 := ((mem_roots h_step_17208).mp (Multiset.mem_toFinset.mp hr))
        have h := congrArg (eval r) (eraseLead_add_monomial_natDegree_leadingCoeff Q)
        rw [eval_add, eval_monomial, h_step_30683.leadingCoeff, one_mul, hr0, add_eq_zero_iff_eq_neg] at h
        rw [h, Valuation.map_neg, map_pow, aux_sym_1515 r hr, h_step_17269]
  have aux_sym_8526 : aux_sym_7139 k γ = Q.sum (fun j c => (-(c * γ ^ j) / g) • aux_sym_7139 k c) := by
    have h0 := eval_sum_of_poly_lem_2 (k := k) Q γ
    rw [h_step_1803, map_zero] at h0
    have h1 : Q.sum (fun j c => (-(c * γ ^ j) / g) • aux_sym_7139 k c) =
        (-g⁻¹) • Q.sum (fun j c => γ ^ j • KaehlerDifferential.D k E c) := by
      simp only [Polynomial.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [kaehler_eq_lem_13, smul_smul, smul_smul]
      congr 1
      ring
    rw [h1, eq_neg_of_add_eq_zero_left h0.symm, smul_neg, neg_smul, neg_neg, smul_smul, aux_sym_7139]
    congr 1
    have hD : (derivative Q).eval γ ≠ 0 := right_ne_zero_of_mul hg0
    rw [hg]
    field_simp
  rw [aux_sym_8526]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hx : -(Q.coeff j * γ ^ j) / g ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, Valuation.map_neg,
      div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg0)), h_step_9735]
    exact hbound j
  have hmem : (⟨_, hx⟩ : O) • aux_sym_7139 k (Q.coeff j) ∈ aux_decl_422 k O (Set.range (algebraMap K E)) :=
    Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Q.coeff j, ⟨P.coeff j, (coeff_map _ _).symm⟩, rfl⟩)
  exact hmem

end aux_sym_5167.AuxNs5216.AuxNs6169
