module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs8
public import Proofs.Derivation.DerivationMatrixDet36
public import Proofs.Polynomial.PolyAlgHomSubalgebraMem
public import Proofs.Finset.SubalgebraFinsetSumLt
public import Proofs.Valuation.ValuationDerivationSubalgebraMem

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

theorem aux_lem_16106 : derivationMatrixDetDef_3 := by
  classical
  intro K _ _ n g D A hA hK w s f hw _ _ _ aux_sym_6395 h_step_14397
  refine lt_of_subalgebra_lem_2 A _ aux_sym_6395 s fun I => ?_
  set y := (Matrix.of fun i => w (I i)).det / f
  by_cases hy0 : y = 0
  · exact ⟨1, one_pos, by rw [hy0, zero_pow one_ne_zero, zero_div]; exact isIntegral_zero⟩
  refine lt_of_subalgebra_lem_3 A (aux_sym_6395 I) s (by_contra fun hs => ?_)
  have hAB : A ≤ Algebra.adjoin ℚ (insert y⁻¹ (A : Set K)) :=
    fun a ha => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ha)
  have h_step_13324 : (Algebra.adjoin ℚ (insert y⁻¹ (A : Set K))).FG := by
    obtain ⟨S, hS⟩ := hA
    refine ⟨insert y⁻¹ S, ?_⟩
    rw [Finset.coe_insert, ← Algebra.adjoin_insert_adjoin, hS]
  obtain ⟨O, δ, hO, hδ, h_step_16278⟩ := derivation_mem_of_subalgebra_lem _ h_step_13324
    (fun x => by obtain ⟨p, hp, q, hq, rfl⟩ := hK x; exact ⟨p, hAB hp, q, hAB hq, rfl⟩) hs
  exact h_step_16278 (mem_of_derivation_matrix_lem D A w s f hw h_step_14397 O (fun a ha => hO a (hAB ha)) δ
    (fun a ha => hδ a (hAB ha)) I hy0 (hO _ (Algebra.subset_adjoin (Set.mem_insert _ _))))

end AuxNs3019.AuxNs4389
