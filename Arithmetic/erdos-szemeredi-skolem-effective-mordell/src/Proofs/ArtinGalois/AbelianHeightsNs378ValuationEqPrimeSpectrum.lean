module
public import Proofs.ArtinGalois.AbelianHeightsNs378DerivStruct10

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open Polynomial IntermediateField Module
open Corollaries.Curves Corollaries.WittSubspaceNs402

section Valuation

variable {k E : Type} [Field k] [Field E] [Algebra k E] {O : ValuationSubring E}

private theorem val_eq_of_prime_spectrum_lem_48 (hO : ∀ c : k, algebraMap k E c ∈ O) {c : k}
    (hc : c ≠ 0) : O.valuation (algebraMap k E c) = 1 := by
  refine (O.valuation_eq_one_iff ⟨_, hO c⟩).1 (isUnit_iff_exists_inv.2 ⟨⟨_, hO c⁻¹⟩, ?_⟩)
  refine Subtype.ext ?_
  change algebraMap k E c * algebraMap k E c⁻¹ = 1
  rw [← map_mul, mul_inv_cancel₀ hc, map_one]

private theorem val_le_lem_86 (hO : ∀ c : k, algebraMap k E c ∈ O) {u w : E}
    (hu : u ∈ O) (hw : w ∈ O) (g : k[X]) :
    O.valuation (aeval u g - aeval w g) ≤ O.valuation (u - w) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact (Valuation.map_add _ _ _).trans (max_le hp hq)
  | monomial m c =>
    rw [aeval_monomial, aeval_monomial, ← mul_sub, ← geom_sum₂_mul, ← mul_assoc, map_mul]
    refine mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (mul_mem (hO c) ?_))
    exact sum_mem fun j _ => mul_mem (pow_mem hu _) (pow_mem hw _)

end Valuation

private theorem ArtinGaloisValuationNs2.inj_eq_lem_6 {k : Type} [Field k] {b : ℕ} {G : k[X][X]}
    {p : Fin b → k × k} (hp : ArtinGaloisValuationNs2 G p) : Function.Injective fun i => (p i).1 := by
  intro i j hij
  by_contra coeff_ne_zero_of_val_lem
  exact hp.2 i j coeff_ne_zero_of_val_lem (by simpa [hij] using (hp.1 j).1)

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_142 {n : ℕ} {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    [Algebra k E] [Algebra K E] [IsScalarTower k K E] (h_step_hyp_10226 : IsIrredNatDegValExistsPred) {G : k[X][X]}
    {t y : K} {r : E} {p : Fin (4 * n + 1) → k × k} (hG : IsModel G t y) (hirr : Irreducible G)
    (h2 : 2 ≤ G.natDegree) (hp : ArtinGaloisValuationNs2 G p) (matrix_linear_mem_lem_1702 : Transcendental k (algebraMap K E t))
    (norm_le_lem_480 : r ^ 2 = algebraMap K E
      (∏ i, (t - algebraMap k K (p i).1) * (y - algebraMap k K (p i).2)))
    (i : Fin (4 * n + 1)) :
    ∃ O : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ O) ∧ O.valuation r < 1 ∧
      O.valuation (algebraMap K E t - algebraMap k E (p i).1) < O.valuation r := by
  obtain ⟨h_nat_deg_le_hyp_100, hsep⟩ := (hp.1 i).2
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ b, (G.map (evalRingHom (p i).1)).eval b = G.evalEval (p i).1 b :=
    fun b => map_evalRingHom_eval _ _ _
  generalize hg : G.map (evalRingHom (p i).1) = g at h_nat_deg_le_hyp_100 hsep matrix_linear_eq_of_mvpoly_poly_lem_12
  have hgh : (X - C (p i).2) * (g /ₘ (X - C (p i).2)) = g :=
    mul_divByMonic_eq_iff_isRoot.2 ((matrix_linear_eq_of_mvpoly_poly_lem_12 _).trans (hp.1 i).1)
  have IsPolyCoeffNatDegLePred6 : 0 < (g /ₘ (X - C (p i).2)).natDegree := by
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
    omega
  generalize g /ₘ (X - C (p i).2) = h at hgh IsPolyCoeffNatDegLePred6
  have coeff_ne_zero_of_val_lem : ∀ j, h.eval (p j).2 ≠ 0 := by
    intro j hj
    by_cases hij : j = i
    · rw [hij] at hj
      refine not_isUnit_X_sub_C (p i).2 (hsep.squarefree _ ?_)
      exact hgh ▸ mul_dvd_mul_left _ (dvd_iff_isRoot.2 hj)
    · refine hp.2 i j (Ne.symm hij) ?_
      rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, ← hgh, eval_mul, hj, mul_zero]
  obtain ⟨O, h_step_hyp_2238, h_mem_hyp_2612, h_mem_hyp_2992, h_mem_hyp_128⟩ :=
    h_step_hyp_10226 k K E G t y (p i).1 h hG hirr IsPolyCoeffNatDegLePred6 (hg ▸ Dvd.intro_left _ hgh)
  have hc : ∀ c : k, c ≠ 0 → O.valuation (algebraMap k E c) = 1 :=
    fun c hc => val_eq_of_prime_spectrum_lem_48 h_step_hyp_2238 hc
  have hy : ∀ j, O.valuation (algebraMap K E y - algebraMap k E (p j).2) = 1 := by
    intro j
    refine le_antisymm ((O.valuation_le_one_iff _).2 (sub_mem h_mem_hyp_2612 (h_step_hyp_2238 _))) ?_
    refine not_lt.1 fun hlt => lt_irrefl (1 : O.ValueGroup) ?_
    have key := (val_le_lem_86 h_step_hyp_2238 h_mem_hyp_2612 (h_step_hyp_2238 (p j).2) h).trans_lt hlt
    have := (O.valuation.map_sub _ _).trans_lt (max_lt h_mem_hyp_128 key)
    rwa [sub_sub_cancel, aeval_algebraMap_apply_eq_algebraMap_eval, hc _ (coeff_ne_zero_of_val_lem j)] at this
  have ht : ∀ j ≠ i, O.valuation (algebraMap K E t - algebraMap k E (p j).1) = 1 := by
    intro j hj
    have hx : (p i).1 - (p j).1 ≠ 0 :=
      sub_ne_zero.2 fun h => hj (hp.inj_eq_lem_6 h).symm
    rw [← sub_add_sub_cancel _ (algebraMap k E (p i).1), ← map_sub,
      Valuation.map_add_eq_of_lt_right _ (by rwa [hc _ hx]), hc _ hx]
  have hsq : O.valuation r ^ 2 = O.valuation (algebraMap K E t - algebraMap k E (p i).1) := by
    rw [← map_pow, norm_le_lem_480, map_prod, map_prod, Finset.prod_eq_single i]
    · simp [← IsScalarTower.algebraMap_apply, hy]
    · intro j _ hj
      simp [← IsScalarTower.algebraMap_apply, hy, ht j hj]
    · simp
  have h0 : O.valuation (algebraMap K E t - algebraMap k E (p i).1) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (sub_ne_zero.2 fun h => matrix_linear_mem_lem_1702 (h ▸ isAlgebraic_algebraMap _))
  have hr1 : O.valuation r < 1 := by
    refine lt_of_not_ge fun h1 => (one_le_pow₀ h1 : (1 : O.ValueGroup) ≤ _ ^ 2).not_gt ?_
    rwa [hsq]
  have hr0 : O.valuation r ≠ 0 := fun h => h0 (by rw [← hsq, h, zero_pow two_ne_zero])
  refine ⟨O, h_step_hyp_2238, hr1, ?_⟩
  rw [← hsq]
  simpa using pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 hr0) hr1 one_lt_two

theorem artin_galois_eq_lem_5946 : IsWittSubspaceEqPred722 := by
  classical
  intro h_step_hyp_60506 h_step_hyp_10226 h_step_hyp_41266 n k K E _ _ _ _ _ _ _ _ G t y r p hG hirr h2 hn hp hE hr norm_le_lem_480
  obtain ⟨matrix_linear_mem_lem_1702, h_mem_hyp_2074⟩ := h_step_hyp_60506 k K E G t y _ r n hG hn hr norm_le_lem_480
  refine h_step_hyp_41266 k E _ (Finset.univ.image fun i => (p i).1) hE matrix_linear_mem_lem_1702 ?_ ?_
  · rw [Finset.card_image_of_injective _ hp.inj_eq_lem_6, Finset.card_univ, Fintype.card_fin]
    have := finrank_range_le_card (R := k⟮algebraMap K E t⟯)
      fun q : Fin n × Fin 2 => algebraMap K E y ^ (q.1 : ℕ) * r ^ (q.2 : ℕ)
    rw [Set.finrank, h_mem_hyp_2074, finrank_top, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at this
    omega
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩
    obtain ⟨O, h_step_hyp_2238, hr1, hlt⟩ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_142 h_step_hyp_10226 hG hirr h2 hp matrix_linear_mem_lem_1702 norm_le_lem_480 i
    exact ⟨O, r, h_step_hyp_2238, hr1, hlt⟩

end Corollaries.AbelianHeightsNs378
