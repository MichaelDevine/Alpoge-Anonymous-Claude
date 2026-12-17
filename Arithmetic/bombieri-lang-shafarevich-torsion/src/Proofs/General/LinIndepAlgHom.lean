module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldRingHom

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs912

public theorem aux_lem_13788 : ringHomAlgHomDef_13 := by
  intro L K F _ _ _ _ _ a ψ aux_sym_446 x hx
  classical
  have aux_sym_8385 : ∀ (N : ℕ) (e : Fin N → K), LinearIndependent L e → LinearIndependent aux_sym_7787 (ψ ∘ e) := by
    have h := aux_sym_446.2.1
    have h₁ : (algebraMap L K).toAlgebra = ‹Algebra L K› := Algebra.algebra_ext _ _ fun _ => rfl
    have h₂ : (algebraMap aux_sym_7787 F).toAlgebra = ‹Algebra aux_sym_7787 F› := Algebra.algebra_ext _ _ fun _ => rfl
    rw [h₁, h₂] at h
    exact h
  have hint : IsIntegral aux_sym_7787 (ψ x) := IsIntegral.map_of_comp_eq a ψ aux_sym_446.1.symm hx.isIntegral
  obtain ⟨z, hz⟩ : ψ x ∈ Set.range (algebraMap aux_sym_7787 F) :=
    minpoly.mem_range_of_degree_eq_one aux_sym_7787 (ψ x)
      (IsAlgClosed.degree_eq_one_of_irreducible aux_sym_7787 (minpoly.irreducible hint))
  by_contra hxL
  have hind : LinearIndependent L ![(1 : K), x] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, Algebra.smul_def, mul_one] at hst
      exact ⟨(map_eq_zero_iff _ (algebraMap L K).injective).1 hst, rfl⟩
    · exfalso
      have ht' : algebraMap L K t ≠ 0 := (map_ne_zero _).2 ht
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
      have hx' : x = -algebraMap L K s / algebraMap L K t := by
        rw [eq_div_iff ht']
        linear_combination hst
      exact hxL ⟨-(s / t), by rw [hx', map_neg, map_div₀, neg_div]⟩
  have h2 := Fintype.linearIndependent_iff.1 (aux_sym_8385 2 ![1, x] hind) ![z, -1] (by
    simp [Fin.sum_univ_two, hz, Algebra.smul_def])
  exact absurd (h2 1) (by simp)

end aux_sym_5167.aux_sym_6953.Dual.AuxNs912
