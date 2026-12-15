module
public import Mathlib

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open Module

theorem matrix_det_ne_zero_of_lin_indep_lem_8 {K : Type} [Field K] {n g : ℕ} (w : Fin g → Fin n → K)
    (hw : Submodule.span K (Set.range w) = ⊤) :
    ∃ I : Fin n → Fin g, (Matrix.of fun i => w (I i)).det ≠ 0 := by
  classical
  obtain ⟨b, hbw, h_mem_hyp_2074, hli⟩ := exists_linearIndependent K (Set.range w)
  have mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → Fin n → K)) := by
    rw [Subtype.range_coe, h_mem_hyp_2074, hw]
  let e : b ≃ Fin n := (Basis.mk hli mvpoly_poly_submodule_exists_lem_6).indexEquiv (Pi.basisFun K (Fin n))
  have hmem : ∀ i : Fin n, ∃ j, w j = (e.symm i : Fin n → K) := fun i => hbw (e.symm i).2
  refine ⟨fun i => (hmem i).choose, ?_⟩
  have artin_galois_le_lem_3434 : (Matrix.of fun i => w ((hmem i).choose)).row = fun i => (e.symm i : Fin n → K) :=
    funext fun i => (hmem i).choose_spec
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp (by
    rw [artin_galois_le_lem_3434]; exact hli.comp _ e.symm.injective)
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit).ne_zero

end Corollaries.GeneratedCotangent
