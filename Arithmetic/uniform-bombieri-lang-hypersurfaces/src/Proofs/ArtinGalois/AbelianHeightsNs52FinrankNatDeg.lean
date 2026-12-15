module
public import Proofs.AbelianHeights.AbelianHeightsNs52DerivSurjIff

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52

open Polynomial Module

namespace ArtinGaloisNs1904

theorem finrank_nat_deg_le_of_coeff_lem_2 (M : IntermediateField ℚ Algebraic2) [FiniteDimensional ℚ M]
    (g : Algebraic2[X]) (hg : g ≠ 0) (hc : ∀ i, g.coeff i ∈ M) (r : Algebraic2) (hr : g.IsRoot r) :
    ∃ M' : IntermediateField ℚ Algebraic2, M ≤ M' ∧ FiniteDimensional ℚ M' ∧
      finrank ℚ M' ≤ g.natDegree * finrank ℚ M ∧ r ∈ M' := by
  obtain ⟨g', hg'⟩ : g ∈ Polynomial.lifts (algebraMap M Algebraic2) :=
    (Polynomial.lifts_iff_coeff_lifts g).2 fun n => ⟨⟨g.coeff n, hc n⟩, rfl⟩
  have mvpoly_poly_coeff_eq_lem_106 : map (algebraMap M Algebraic2) g' = g := hg'
  have IsPolyCoeffNatDegLePred6 : g'.natDegree = g.natDegree := by
    rw [← mvpoly_poly_coeff_eq_lem_106, natDegree_map_eq_of_injective (algebraMap M Algebraic2).injective]
  have h_eq_hyp_5572 : g' ≠ 0 := by rintro rfl; exact hg (by simp [← mvpoly_poly_coeff_eq_lem_106])
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval r g' = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, mvpoly_poly_coeff_eq_lem_106]; exact hr
  have hint : IsIntegral M r := (show IsAlgebraic M r from ⟨g', h_eq_hyp_5572, witt_subspace_prop_of_mvpoly_poly_lem_138⟩).isIntegral
  set E := IntermediateField.adjoin M ({r} : Set Algebraic2) with hE
  have h_step_hyp_42578 : FiniteDimensional M E := IntermediateField.adjoin.finiteDimensional hint
  have hfin : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ M E
  refine ⟨E.restrictScalars ℚ, fun x hx => ?_, hfin, ?_, ?_⟩
  · rw [IntermediateField.mem_restrictScalars]
    exact E.algebraMap_mem ⟨x, hx⟩
  · have h_supp_mem_hyp_54 : Module.Free M E := Module.Free.of_divisionRing M E
    have hmul : finrank ℚ M * finrank M E = finrank ℚ E := Module.finrank_mul_finrank ℚ M E
    have hle : finrank M E ≤ g.natDegree := by
      rw [hE, IntermediateField.adjoin.finrank hint, ← IsPolyCoeffNatDegLePred6]
      exact natDegree_le_of_dvd (minpoly.dvd M r witt_subspace_prop_of_mvpoly_poly_lem_138) h_eq_hyp_5572
    calc finrank ℚ (E.restrictScalars ℚ) = finrank ℚ E := rfl
      _ = finrank ℚ M * finrank M E := hmul.symm
      _ ≤ g.natDegree * finrank ℚ M := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hle
  · exact IntermediateField.mem_adjoin_simple_self M r

theorem finrank_le_of_coeff_nat_deg_lem (n : ℕ) : ∀ (M : IntermediateField ℚ Algebraic2) [FiniteDimensional ℚ M]
    (f : Algebraic2[X]), f ≠ 0 → f.natDegree ≤ n → (∀ i, f.coeff i ∈ M) →
    ∃ M' : IntermediateField ℚ Algebraic2, M ≤ M' ∧ FiniteDimensional ℚ M' ∧
      finrank ℚ M' ≤ n.factorial * finrank ℚ M ∧ ∀ r, f.IsRoot r → r ∈ M' := by
  induction n with
  | zero =>
    intro M _ f hf hn _
    refine ⟨M, le_rfl, inferInstance, by simp, fun r hr => ?_⟩
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hn)] at hr hf
    exact absurd (by simpa using hr) (by simpa using hf)
  | succ n ih =>
    intro M _ f hf hn hc
    by_cases witt_subspace_prop_of_mvpoly_poly_lem_138 : ∃ r, f.IsRoot r
    · obtain ⟨r, hr⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138
      obtain ⟨M₁, hM₁, h_supp_eq_hyp_34, h_nat_deg_hyp_24, hr₁⟩ := finrank_nat_deg_le_of_coeff_lem_2 M f hf hc r hr
      set q := f /ₘ (X - C r) with hq
      have hfq : (X - C r) * q = f := mul_divByMonic_eq_iff_isRoot.2 hr
      have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rintro h; rw [h, mul_zero] at hfq; exact hf hfq.symm
      have h_nat_deg_hyp_38 : q.natDegree ≤ n := by
        rw [hq, natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]; omega
      have hqc : ∀ i, q.coeff i ∈ M₁ := fun i => by
        rw [hq, coeff_divByMonic_X_sub_C]
        exact sum_mem fun j _ => mul_mem (pow_mem hr₁ _) (hM₁ (hc j))
      obtain ⟨M₂, hM₂, h_eq_hyp_6878, h_step_hyp_31756, h_step_hyp_26172⟩ := ih M₁ q polynomial_rings_eq_lem_1442 h_nat_deg_hyp_38 hqc
      refine ⟨M₂, hM₁.trans hM₂, h_eq_hyp_6878, ?_, fun s hs => ?_⟩
      · calc finrank ℚ M₂ ≤ n.factorial * finrank ℚ M₁ := h_step_hyp_31756
          _ ≤ n.factorial * ((n + 1) * finrank ℚ M) :=
            Nat.mul_le_mul_left _ (h_nat_deg_hyp_24.trans (Nat.mul_le_mul_right _ hn))
          _ = (n + 1).factorial * finrank ℚ M := by rw [Nat.factorial_succ]; ring
      · rw [← hfq, IsRoot, eval_mul, mul_eq_zero, eval_sub, eval_X, eval_C, sub_eq_zero] at hs
        rcases hs with rfl | hs
        · exact hM₂ hr₁
        · exact h_step_hyp_26172 s hs
    · push Not at witt_subspace_prop_of_mvpoly_poly_lem_138
      exact ⟨M, le_rfl, inferInstance,
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _), fun r hr => absurd hr (witt_subspace_prop_of_mvpoly_poly_lem_138 r)⟩

end ArtinGaloisNs1904

open ArtinGaloisNs1904 in
theorem artin_galois_ne_zero_lem_670 : ArtinGaloisNs1904 := by
  intro K δ f _ hδ hf IsPolyCoeffNatDegLePred6 hc
  have hg : (X ^ 12 - C (δ ^ 12) : Algebraic2[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) _
  have matrix_linear_mem_lem_2216 : ∀ i, (X ^ 12 - C (δ ^ 12) : Algebraic2[X]).coeff i ∈ K := fun i => by
    rw [coeff_sub, coeff_X_pow, coeff_C]
    split_ifs <;> simp [hδ, sub_mem, one_mem, zero_mem]
  have hgr : (X ^ 12 - C (δ ^ 12) : Algebraic2[X]).IsRoot δ := by simp
  obtain ⟨K₁, hK₁, h_supp_eq_hyp_34, h_nat_deg_hyp_24, hδ₁⟩ := finrank_nat_deg_le_of_coeff_lem_2 K _ hg matrix_linear_mem_lem_2216 δ hgr
  rw [natDegree_X_pow_sub_C] at h_nat_deg_hyp_24
  obtain ⟨L, hL, h_finite_hyp_94, h_finrank_le_hyp_44, hroots⟩ := finrank_le_of_coeff_nat_deg_lem 3 K₁ f hf IsPolyCoeffNatDegLePred6 fun i => hK₁ (hc i)
  refine ⟨L, hK₁.trans hL, h_finite_hyp_94, ?_, hL hδ₁, hroots⟩
  calc finrank ℚ L ≤ Nat.factorial 3 * finrank ℚ K₁ := h_finrank_le_hyp_44
    _ ≤ 6 * (12 * finrank ℚ K) := Nat.mul_le_mul (by decide) h_nat_deg_hyp_24
    _ = 72 * finrank ℚ K := by ring

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs52
