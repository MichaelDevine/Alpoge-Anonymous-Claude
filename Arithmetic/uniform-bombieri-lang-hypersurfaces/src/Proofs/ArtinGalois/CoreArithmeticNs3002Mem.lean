import Proofs.MatrixLinear.UniformBoundsArtinGaloisNs1316
import Proofs.PolynomialRings.CoreArithmeticNs3002RatNormSumLe
set_option autoImplicit false

namespace UniformBounds.CoreArithmeticNs3002
open GT

theorem val_mem_lem (sub : UniformBounds.IsMatrixLinearEqPred912) (add : UniformBounds.IsArtinGaloisEqPred1032) : UniformBounds.IsMatrixLinearEqPred1446 := by
  classical
  intro k L _ _ _ _ ι _ W h
  let _ := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, GeneralType k (s.sup W : IntermediateField k L) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact ⟨(polynomial_rings_iff_lem_4 _).2 IntermediateField.fg_bot, 0, Fin.elim0, Fin.elim0, 1, 1, artin_galois_eq_lem_8102, Subsingleton.elim _ _, one_pos,
        one_ne_zero, fun O _ _ => ⟨1, Fin.elim0, by simp⟩, fun i => i.elim0⟩
    | insert i s _ ih =>
      rw [Finset.sup_insert]
      obtain ⟨_, _, j, f, a⟩ := matrix_linear_eq_lem_192 (W i) (s.sup W) ((polynomial_rings_iff_lem_4 _).1 (h i).1) ((polynomial_rings_iff_lem_4 _).1 ih.1)
      exact add k (W i) _ (h i) (sub k (W i) _ _ j ih f a)
  rw [← Finset.sup_univ_eq_iSup]
  exact key _

end UniformBounds.CoreArithmeticNs3002
