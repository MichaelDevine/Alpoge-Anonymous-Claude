import Proofs.MvPolynomial.MvpolyPolyFinset31
import Proofs.Polynomial.PolyMatrixSubmodule20
import Proofs.Matrix.MatrixLinearMapSubalgebra2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs3411
open aux_sym_4729.aux_sym_10314 aux_sym_4729.aux_sym_10314.AuxNs1994
theorem aux_lem_29235 [Sc] (pos : auxDef_2938) (D₀ m₀ ρ₀ h_step_36782 a₀ z₀ y₀ t₀ e₀) (d : aux_sym_10278.AuxStruct249 (D := D₀) (m := m₀) ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀) :
    aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_9732 ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀) (aux_sym_326 8) aux_sym_9554 fun η => η > 0 ∧ aux_sym_10304 ρ₀ h_step_36782 a₀ z₀ y₀ t₀ e₀ η :=
  .up (.aux_sym_7269 (j := 9) (aux_sym_3984 pos _ _ _ _ _ _ _ _ _ d) fun R b ⟨⟨⟨s1, _⟩, s2, aux_sym_7098⟩, aux_sym_9858, aux_sym_4813, aux_sym_2697, aux_sym_6329, _, h_step_12797⟩ =>
    have g := aux_lt_lem_897 _ _ _ _ _ _ _ pos aux_lem_24470 (aux_sym_4729.AuxNs915.AuxNs3591.aux_sym_36 aux_lem_24470) b (aux_sym_120 s1) aux_sym_9858 (aux_lem_27691.1 s2) (by
      rintro (⟨i, a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨i, a, b, _⟩ | ⟨i, a, b, _⟩)
      exacts [aux_lem_22498 (aux_sym_4813 i a b), aux_lem_22498 (aux_sym_2697 a b), aux_lem_22498 (aux_sym_6329 a b), aux_lem_22498 (aux_sym_7098 i a b), aux_lem_22498 (h_step_12797 i a b)]) d
    ⟨_, ((congrArg abs (inv_inv _)).trans (Nat.abs_cast _)).le, inv_pos.2 (Nat.cast_pos.2 g.1), g.2⟩)
end aux_sym_6671.aux_sym_6529.AuxNs3411
