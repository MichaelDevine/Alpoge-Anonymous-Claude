module
public import Proofs.AbelianHeights.MatrixLinearNs1572DefsPrimeSpectrumPrime

@[expose] public section

noncomputable section

namespace Corollaries.MatrixLinearNs1572

open Polynomial Module

private theorem irred_deg_eq_zero_lem : Irreducible (X ^ 2 + C 1 : ℚ[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp) fun x hx => ?_
  have : x ^ 2 + 1 = 0 := by simpa using hx
  nlinarith [sq_nonneg x]

theorem polynomial_rings_eq_lem_2090 : FinrankStruct20 := by
  set f : ℚ[X] := X ^ 2 + C 1 with hf
  have : Fact (Irreducible f) := ⟨irred_deg_eq_zero_lem⟩
  let pb := AdjoinRoot.powerBasis irred_deg_eq_zero_lem.ne_zero
  have : FiniteDimensional ℚ (AdjoinRoot f) := pb.finite
  have : NumberField (AdjoinRoot f) := ⟨⟩
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : AdjoinRoot.root f ^ 2 = -1 := by
    have := AdjoinRoot.eval₂_root f
    simp only [hf, map_one, eval₂_add, eval₂_X_pow, eval₂_one] at this
    exact eq_neg_of_add_eq_zero_left this
  let σ : AdjoinRoot f →+* AdjoinRoot f :=
    AdjoinRoot.lift (AdjoinRoot.of f) (-AdjoinRoot.root f) (by simp [hf, witt_subspace_prop_of_mvpoly_poly_lem_138])
  have hσ : σ (AdjoinRoot.root f) = -AdjoinRoot.root f := AdjoinRoot.lift_root _
  have h_step_hyp_29738 : σ.comp σ = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change σ (σ (AdjoinRoot.mk f (C a))) = AdjoinRoot.mk f (C a)
      simp only [AdjoinRoot.mk_C, σ, AdjoinRoot.lift_of]
    · change σ (σ (AdjoinRoot.mk f X)) = AdjoinRoot.mk f X
      rw [AdjoinRoot.mk_X, hσ, map_neg, hσ, neg_neg]
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, ?_,
    (RingEquiv.ofRingHom σ σ h_step_hyp_29738 h_step_hyp_29738).toRatAlgEquiv, AdjoinRoot.root f, witt_subspace_prop_of_mvpoly_poly_lem_138, hσ⟩
  rw [pb.finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_add_C]

end Corollaries.MatrixLinearNs1572
