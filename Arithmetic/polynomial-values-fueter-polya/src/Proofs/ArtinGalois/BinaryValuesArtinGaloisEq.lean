module
public import Proofs.PolynomialRings.BinaryValuesPolynomialRings1234
public import Proofs.LinearRecurrence.BinaryValuesCoeffDeg
public import Proofs.ArtinGalois.BinaryValuesPolyCoeffEq

@[expose] public section

namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial PolynomialRingsNs784

theorem artin_galois_eq_lem_9200 : IsNatDegExistsPred18 := by
  intro f k a htop ha hk hm
  obtain ⟨c, R, hc, hR, hfR⟩ := tot_deg_exists_of_nat_deg_lem f k a (by omega) htop ha hm
  obtain ⟨K, τ, α, α', hαa, hαα', h_exists_hyp_336, h_mem_hyp_2746, hfix, hsum, mvpoly_poly_tot_deg_le_lem_206⟩ := coeff_exists_of_nat_deg_lem a ha
  have hq : map (algebraMap ℚ K) (coeffDegDef a) = (X 0 - C α * X 1) * (X 0 - C α' * X 1) := by
    have h1 : algebraMap ℚ K ((minpoly ℚ a).coeff 1) = -(α + α') := by rw [hsum, neg_neg]
    simp only [coeffDegDef, map_add, map_mul, map_pow, map_X, map_C, h1, ← mvpoly_poly_tot_deg_le_lem_206]
    simp only [C_neg, C_add]
    ring
  have hf : map (algebraMap ℚ K) f =
      C (algebraMap ℚ K c) * ((X 0 - C α * X 1) * (X 0 - C α' * X 1)) ^ k +
        map (algebraMap ℚ K) R := by
    rw [hfR, map_add, map_mul, map_pow, map_C, hq]
  have hRK : (map (algebraMap ℚ K) R).totalDegree < 2 * k := by
    rwa [totalDegree, support_map_of_injective _ (algebraMap ℚ K).injective]
  rcases matrix_linear_prop_of_matrix_lem τ α α' hαα' h_exists_hyp_336 h_mem_hyp_2746 hfix f k hk c hc _ hRK hf with h | ⟨F, b, hFf, hsupp, h_le_hyp_916, hlt⟩
  · exact Or.inl h
  · right
    set j : K →+* ℝ := (IntermediateField.val K).toRingHom with h_step_hyp_56164
    have hj : Function.Injective j := j.injective
    have h_ne_hyp_46 : j α = a := hαa
    refine ⟨j b, map j F, j α', j (τ b), fun h => hαα' (hj (h.trans h_ne_hyp_46.symm).symm), ?_, ?_, ?_, ?_⟩
    · have h1 : map (algebraMap ℚ ℝ) f = map j (map (algebraMap ℚ K) f) := by
        have : j.comp (algebraMap ℚ K) = algebraMap ℚ ℝ := RingHom.ext_rat _ _
        rw [map_map, this]
      rw [h1, hFf, polynomial_rings_eq_of_mvpoly_poly_lem_322, h_ne_hyp_46]
      rfl
    · intro m hm'
      rw [support_map_of_injective _ hj] at hm'
      exact hsupp m hm'
    · rw [support_map_of_injective _ hj]; exact h_le_hyp_916
    · rw [support_map_of_injective _ hj]; exact hlt

end Arithmetic2.Deduction.BinaryValues
