module

public import Proofs.Derivation.DerivationMvpolyMatrix54

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open Matrix

theorem aux_lem_25857 : matrixDetRingHomDef_4 := by
  intro g n n' r ι B S R K J L A _ _ _ _ _ _ _ 𝒟 μ y β γ u N
  simp only [aux_sym_2482.aux_sym_5061.auxDef_11137]
  set w : Fin r → L → A := fun b => μ.aux_sym_77 y (𝒟.linearMapDef_2 (μ.func (β b)))
  have h : (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim (fun a => ∑ c, N c a • u c) w j (γ i)) =
      (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim u w j (γ i)) * fromBlocks N 0 0 1 := by
    ext i (a | b)
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_apply, mul_comm]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [h, det_mul, det_fromBlocks_zero₂₁, det_one, mul_one, mul_comm]

end aux_sym_5167.aux_sym_6953.AuxNs60
