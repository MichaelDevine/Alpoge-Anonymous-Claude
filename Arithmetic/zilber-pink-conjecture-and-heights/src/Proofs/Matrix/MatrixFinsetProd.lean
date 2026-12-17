import Proofs.NumberField.NumberFieldPlaceMvpoly43

namespace aux_sym_5167.AuxNs108

theorem aux_lem_2660 : matrixDetProdDef_7 := by
  intro L _ v s N b aux_sym_6589 hN
  classical
  rw [Matrix.det_apply']
  obtain ⟨σ, -, hσ⟩ := aux_sym_6589.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm (Fin s) => ((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, N (σ i) i) Finset.univ_nonempty
  refine hσ.trans ?_
  have h_step_56076 : v ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [map_mul, h_step_56076, one_mul, map_prod]
  gcongr with i
  exact hN _ _

end aux_sym_5167.AuxNs108
