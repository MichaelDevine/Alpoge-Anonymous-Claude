import Proofs.CombinatoricsGraph.CombinatoricsGraphNs966CardNatDeg
import Proofs.CoreArithmetic.CombinatoricsGraphNs966CoeffLeCard

namespace Arithmetic2.WittSubspaceNs904.CombinatoricsGraphNs966

open Polynomial

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k E] [Algebra K E]

private theorem deriv_eq_zero_lem_120 (y : E) : KaehlerDifferential.D k E y = y • primeDef_174 k y := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [primeDef_174, smul_smul, mul_inv_cancel₀ hy, one_smul]

private theorem deriv_eq_lem_620 (q : E[X]) (γ : E) :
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

theorem artin_galois_mem_of_galois_val_lem_2
    [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E)
    (hσ : ∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O)
    {γ : E} (hγ : γ ≠ 0) (hsep : ∀ σ : E ≃ₐ[K] E, σ γ = γ ∨ O.valuation (σ γ - γ) = O.valuation γ) :
    primeDef_174 k γ ∈ submodule_eq_lem_8 k O (Set.range (algebraMap K E)) := by
  classical
  obtain ⟨hcard, -, zmodDef_48, hdist⟩ := card_nat_deg_exists_of_galois_lem O hσ hsep
  set v := O.valuation
  set P := minpoly K γ
  set Q := P.map (algebraMap K E) with hQ
  have hint : IsIntegral K γ := Algebra.IsIntegral.isIntegral γ
  have h_eq_hyp_5318 : Q.Monic := (minpoly.monic hint).map _
  have h_step_hyp_19510 : Q.natDegree = P.natDegree := natDegree_map _
  have hd : 0 < P.natDegree := minpoly.natDegree_pos hint
  have h_ne_zero_hyp_604 : Q ≠ 0 := h_eq_hyp_5318.ne_zero
  rw [aroots_def] at hcard zmodDef_48 hdist
  have h_card_hyp_172 : Multiset.card Q.roots = Q.natDegree :=
    le_antisymm (card_roots' Q) (by rw [h_step_hyp_19510, ← hcard]; exact Multiset.toFinset_card_le _)
  have h_step_hyp_39696 : Q.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by rw [hcard, h_card_hyp_172, h_step_hyp_19510])
  have h_step_hyp_2086 : Q.eval γ = 0 := by rw [hQ, eval_map_algebraMap, minpoly.aeval]
  have h_mem_hyp_682 : γ ∈ Q.roots := (mem_roots h_ne_zero_hyp_604).mpr h_step_hyp_2086
  have diff_deriv_eq_lem_12 : (derivative Q).eval γ = ((Q.roots.erase γ).map fun a => γ - a).prod := by
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_eq_hyp_5318 h_card_hyp_172]
    exact eval_multiset_prod_X_sub_C_derivative h_mem_hyp_682
  have h_step_hyp_18972 : v ((derivative Q).eval γ) = v γ ^ (P.natDegree - 1) := by
    rw [diff_deriv_eq_lem_12, map_multiset_prod, Multiset.map_map, Multiset.map_congr rfl (g := fun _ => v γ) ?_,
      Multiset.map_const', Multiset.prod_replicate, Multiset.card_erase_of_mem h_mem_hyp_682, h_card_hyp_172, h_step_hyp_19510,
      Nat.pred_eq_sub_one]
    intro a ha
    have ha' := h_step_hyp_39696.mem_erase_iff.mp ha
    exact hdist γ (Multiset.mem_toFinset.mpr h_mem_hyp_682) a (Multiset.mem_toFinset.mpr ha'.2)
      (Ne.symm ha'.1)
  set g := γ * (derivative Q).eval γ with hg
  have h_step_hyp_11082 : v g = v γ ^ P.natDegree := by
    rw [hg, map_mul, h_step_hyp_18972, ← pow_succ', Nat.sub_add_cancel hd]
  have hg0 : g ≠ 0 := by
    intro h
    have h' := h_step_hyp_11082
    rw [h, map_zero] at h'
    exact pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hγ) h'.symm
  have hbound : ∀ j, v (Q.coeff j * γ ^ j) ≤ v γ ^ P.natDegree := by
    intro j
    by_cases hj : j = Q.natDegree
    · rw [hj, ← leadingCoeff, h_eq_hyp_5318.leadingCoeff, one_mul, map_pow, h_step_hyp_19510]
    · rw [← eraseLead_coeff_of_ne j hj]
      apply coeff_val_le_of_card_nat_deg_lem O Q.roots.toFinset hγ zmodDef_48 hdist
      · rw [hcard, ← h_step_hyp_19510]
        rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero Q with h | h
        · exact h
        · rw [h, natDegree_zero, h_step_hyp_19510]
          exact hd
      · intro r hr
        have hr0 : Q.eval r = 0 := ((mem_roots h_ne_zero_hyp_604).mp (Multiset.mem_toFinset.mp hr))
        have h := congrArg (eval r) (eraseLead_add_monomial_natDegree_leadingCoeff Q)
        rw [eval_add, eval_monomial, h_eq_hyp_5318.leadingCoeff, one_mul, hr0, add_eq_zero_iff_eq_neg] at h
        rw [h, Valuation.map_neg, map_pow, zmodDef_48 r hr, h_step_hyp_19510]
  have coreArithmeticDef_2274 : primeDef_174 k γ = Q.sum (fun j c => (-(c * γ ^ j) / g) • primeDef_174 k c) := by
    have h0 := deriv_eq_lem_620 (k := k) Q γ
    rw [h_step_hyp_2086, map_zero] at h0
    have h1 : Q.sum (fun j c => (-(c * γ ^ j) / g) • primeDef_174 k c) =
        (-g⁻¹) • Q.sum (fun j c => γ ^ j • KaehlerDifferential.D k E c) := by
      simp only [Polynomial.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [deriv_eq_zero_lem_120, smul_smul, smul_smul]
      congr 1
      ring
    rw [h1, eq_neg_of_add_eq_zero_left h0.symm, smul_neg, neg_smul, neg_neg, smul_smul, primeDef_174]
    congr 1
    have hD : (derivative Q).eval γ ≠ 0 := right_ne_zero_of_mul hg0
    rw [hg]
    field_simp
  rw [coreArithmeticDef_2274]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hx : -(Q.coeff j * γ ^ j) / g ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, Valuation.map_neg,
      div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg0)), h_step_hyp_11082]
    exact hbound j
  have hmem : (⟨_, hx⟩ : O) • primeDef_174 k (Q.coeff j) ∈ submodule_eq_lem_8 k O (Set.range (algebraMap K E)) :=
    Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Q.coeff j, ⟨P.coeff j, (coeff_map _ _).symm⟩, rfl⟩)
  exact hmem

end Arithmetic2.WittSubspaceNs904.CombinatoricsGraphNs966
