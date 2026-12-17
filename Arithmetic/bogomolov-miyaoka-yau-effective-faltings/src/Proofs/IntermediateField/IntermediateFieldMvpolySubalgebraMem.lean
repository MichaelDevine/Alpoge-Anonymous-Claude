module
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom26

@[expose] public section

namespace aux_sym_5167.V.aux_sym_388

open aux_sym_4157 MvPolynomial

theorem aeval_mem_of_mvpoly_lem_10 (P : Pair) (g p : MvPolynomial (Fin (P.M + 1)) ℚ) : aeval P.x p ∈ P.aux_decl_45 g := by
  have hp : aeval P.x p ∈ Algebra.adjoin ℚ (Set.range P.x) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  exact Algebra.adjoin_mono (Set.subset_insert _ _) hp

theorem aux_lem_25788 (P : Pair) (a : P.K) :
    ∃ p q : MvPolynomial (Fin (P.M + 1)) ℚ, aeval P.x q ≠ 0 ∧ a = aeval P.x p / aeval P.x q := by
  have ha : a ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by
    rw [P.intermediate_field_fld_3]
    exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := (IntermediateField.mem_adjoin_iff_div).1 ha
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨p, rfl⟩ := hr
  obtain ⟨q, rfl⟩ := hs
  by_cases hq : aeval P.x q = (0 : P.K)
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨p, q, hq, rfl⟩

theorem aux_lem_10545 : mvpolySubalgebraAevalDef := by
  classical
  intro P A hA
  obtain ⟨t, rfl⟩ := hA
  choose p q hq hpq using aux_lem_25788 P
  refine ⟨∏ a ∈ t, q a, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => hq a
  · refine Algebra.adjoin_le fun a ha => ?_
    have hg : aeval P.x (∏ b ∈ t, q b) = aeval P.x (q a) * aeval P.x (∏ b ∈ t.erase a, q b) := by
      rw [← map_mul, Finset.mul_prod_erase t q ha]
    have aux_sym_8036 : aeval P.x (∏ b ∈ t.erase a, q b) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun b _ => hq b
    have key : a = aeval P.x (p a) * aeval P.x (∏ b ∈ t.erase a, q b) * (aeval P.x (∏ b ∈ t, q b))⁻¹ := by
      rw [hg]
      conv_lhs => rw [hpq a]
      field_simp [hq a, aux_sym_8036]
    rw [key]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (aeval_mem_of_mvpoly_lem_10 P _ _) (aeval_mem_of_mvpoly_lem_10 P _ _))
      (P.aux_mem_lem_1120 _)

end aux_sym_5167.V.aux_sym_388
