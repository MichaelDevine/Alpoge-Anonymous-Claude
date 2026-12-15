module
public import Proofs.AbelianHeights.CorollariesArtinGaloisHelpers
public import Proofs.MatrixLinear.GeneratedCotangentMatrixDetEqPart2
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticMem
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticLt
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticExists

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

theorem polynomial_rings_eq_lem_3576 : SubmoduleMatrixDetStruct2 := by
  classical
  intro K _ _ n g D A hA hK w s f hw _ _ _ diff_det_eq_of_matrix_lem_6 h_step_hyp_16344
  refine core_arithmetic_lt_lem_552 A _ diff_det_eq_of_matrix_lem_6 s fun I => ?_
  set y := (Matrix.of fun i => w (I i)).det / f
  by_cases hy0 : y = 0
  · exact ⟨1, one_pos, by rw [hy0, zero_pow one_ne_zero, zero_div]; exact isIntegral_zero⟩
  refine core_arithmetic_lt_lem_832 A (diff_det_eq_of_matrix_lem_6 I) s (by_contra fun hs => ?_)
  have hAB : A ≤ Algebra.adjoin ℚ (insert y⁻¹ (A : Set K)) :=
    fun a ha => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ha)
  have h_submodule_eq_hyp : (Algebra.adjoin ℚ (insert y⁻¹ (A : Set K))).FG := by
    obtain ⟨S, hS⟩ := hA
    refine ⟨insert y⁻¹ S, ?_⟩
    rw [Finset.coe_insert, ← Algebra.adjoin_insert_adjoin, hS]
  obtain ⟨O, δ, hO, hδ, h_eq_hyp_2826⟩ := core_arithmetic_exists_lem_1266 _ h_submodule_eq_hyp
    (fun x => by obtain ⟨p, hp, q, hq, rfl⟩ := hK x; exact ⟨p, hAB hp, q, hAB hq, rfl⟩) hs
  exact h_eq_hyp_2826 (matrix_linear_prop_of_submodule_matrix_lem_4 D A w s f hw h_step_hyp_16344 O (fun a ha => hO a (hAB ha)) δ
    (fun a ha => hδ a (hAB ha)) I hy0 (hO _ (Algebra.subset_adjoin (Set.mem_insert _ _))))

end Corollaries.GeneratedCotangent
