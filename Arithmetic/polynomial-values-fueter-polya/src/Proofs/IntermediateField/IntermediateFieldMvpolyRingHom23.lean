module
public import Proofs.MvPolynomial.MvpolyPolyMatrix134
public import Proofs.MvPolynomial.MvpolyPolyAlgHom49
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly133

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs4518
open MvPolynomial AuxNs2481

theorem aux_sym_9655 : polyDef_170 := by
  intro f k a htop ha hk hm
  obtain ⟨c, R, hc, hR, hfR⟩ := mvpoly_ne_zero_of_poly_lem f k a (by omega) htop ha hm
  obtain ⟨K, τ, α, α', hαa, hαα', h_step_41725, h_step_35642, hfix, hsum, aux_sym_8200⟩ := intermediate_field_ring_hom_ne_of_poly_lem a ha
  have hq : map (algebraMap ℚ K) (aux_decl_483 a) = (X 0 - C α * X 1) * (X 0 - C α' * X 1) := by
    have h1 : algebraMap ℚ K ((minpoly ℚ a).coeff 1) = -(α + α') := by rw [hsum, neg_neg]
    simp only [aux_decl_483, map_add, map_mul, map_pow, map_X, map_C, h1, ← aux_sym_8200]
    simp only [C_neg, C_add]
    ring
  have hf : map (algebraMap ℚ K) f =
      C (algebraMap ℚ K c) * ((X 0 - C α * X 1) * (X 0 - C α' * X 1)) ^ k +
        map (algebraMap ℚ K) R := by
    rw [hfR, map_add, map_mul, map_pow, map_C, hq]
  have hRK : (map (algebraMap ℚ K) R).totalDegree < 2 * k := by
    rwa [totalDegree, support_map_of_injective _ (algebraMap ℚ K).injective]
  rcases aux_sym_216 τ α α' hαα' h_step_41725 h_step_35642 hfix f k hk c hc _ hRK hf with h | ⟨F, b, hFf, hsupp, h_step_3248, hlt⟩
  · exact Or.inl h
  · right
    set j : K →+* ℝ := (IntermediateField.val K).toRingHom with h_step_49728
    have hj : Function.Injective j := j.injective
    have h_step_6138 : j α = a := hαa
    refine ⟨j b, map j F, j α', j (τ b), fun h => hαα' (hj (h.trans h_step_6138.symm).symm), ?_, ?_, ?_, ?_⟩
    · have h1 : map (algebraMap ℚ ℝ) f = map j (map (algebraMap ℚ K) f) := by
        have : j.comp (algebraMap ℚ K) = algebraMap ℚ ℝ := RingHom.ext_rat _ _
        rw [map_map, this]
      rw [h1, hFf, eq_of_mvpoly_ring_hom_lem_15, h_step_6138]
      rfl
    · intro m hm'
      rw [support_map_of_injective _ hj] at hm'
      exact hsupp m hm'
    · rw [support_map_of_injective _ hj]; exact h_step_3248
    · rw [support_map_of_injective _ hj]; exact hlt

end aux_sym_5167.AuxNs288.AuxNs4518
