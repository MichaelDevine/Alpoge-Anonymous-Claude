import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

theorem submodule_abs_eq_zero_lem : IsArtinGaloisEqPred1520 := by
  intro hM hA hC k F _ _ _ _ E f
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => intro P; exact Or.inl rfl
    | add x y _ _ hx hy => intro P; exact hA k F P _ x y (hx P) (hy P)
    | smul c x _ hx =>
      intro P
      rw [Algebra.smul_def]
      by_cases hc : c = 0
      · left; simp [hc]
      · rcases hx P with h | h
        · left; simp [h]
        · right; rw [P.matrix_linear_eq_lem_1704 hM hC hc]; exact h
  · intro h
    exact Submodule.subset_span h

end Arithmetic2.CoreArithmeticNs3662
