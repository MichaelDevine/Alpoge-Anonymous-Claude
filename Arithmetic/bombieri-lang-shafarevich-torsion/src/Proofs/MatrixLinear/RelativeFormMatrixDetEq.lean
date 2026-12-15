import Proofs.WittSubspace.RelativeFormCoreArithmeticModel

namespace Arithmetic2.RelativeForm

theorem matrix_det_eq_lem_28 : MatrixDetProdStruct8 := by
  intro L _ v s N b core_arithmetic_eq_lem_15176 hN
  classical
  rw [Matrix.det_apply']
  obtain ⟨σ, -, hσ⟩ := core_arithmetic_eq_lem_15176.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm (Fin s) => ((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, N (σ i) i) Finset.univ_nonempty
  refine hσ.trans ?_
  have h_step_hyp_63322 : v ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [map_mul, h_step_hyp_63322, one_mul, map_prod]
  gcongr with i
  exact hN _ _

end Arithmetic2.RelativeForm
