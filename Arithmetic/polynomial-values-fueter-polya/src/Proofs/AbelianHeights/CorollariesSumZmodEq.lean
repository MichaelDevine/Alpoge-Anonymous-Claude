module
public import Proofs.AbelianHeights.CorollariesConvexMeasure76

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

private lemma sum_zmod_eq_zero_lem_4 (a : Fin 2 → ZMod p) : p • a = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma sum_zmod_eq_lem_36 (a : Fin 2 → ZMod p) :
    a = ∑ j, (a j).val • (Pi.single j 1 : Fin 2 → ZMod p) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, nsmul_one,
    ZMod.natCast_zmod_val, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma abelian_heights_eq_lem_2448 (h₂ : IsZmodPropPred20 W₂ p e₂)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point) (j : Fin 2) :
    e₂ ((matrixZmodZmodDef_6 e₁ e₂ f).mulVec (Pi.single j 1)) = f (e₁ (Pi.single j 1)) := by
  have hp : p • f (e₁ (Pi.single j 1)) = 0 := by
    rw [← map_nsmul, ← map_nsmul, sum_zmod_eq_zero_lem_4, map_zero, map_zero]
  have h : ∃ b, e₂ b = f (e₁ (Pi.single j 1)) := h₂.2 _ hp
  have hcol : (matrixZmodZmodDef_6 e₁ e₂ f).mulVec (Pi.single j 1) = Classical.choose h := by
    funext i
    simp [Matrix.mulVec_single, matrixZmodZmodDef_6, h]
  rw [hcol, Classical.choose_spec h]

private lemma abelian_heights_eq_of_matrix_zmod_lem (h₂ : IsZmodPropPred20 W₂ p e₂)
    {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : ∀ a, e₂ (M.mulVec a) = e₂ (N.mulVec a)) :
    M = N := by
  ext i j
  have := congrFun (h₂.1 (h (Pi.single j 1))) i
  simpa [Matrix.mulVec_single] using this

theorem abelian_heights_eq_of_zmod_lem_10 (h₂ : IsZmodPropPred20 W₂ p e₂)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point)
    (a : Fin 2 → ZMod p) : e₂ ((matrixZmodZmodDef_6 e₁ e₂ f).mulVec a) = f (e₁ a) := by
  rw [sum_zmod_eq_lem_36 a, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, map_sum, map_nsmul, abelian_heights_eq_lem_2448 h₂]

theorem abelian_heights_iff_lem_94 (h₂ : IsZmodPropPred20 W₂ p e₂)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point) :
    matrixZmodZmodDef_6 e₁ e₂ f = 0 ↔ ∀ a, f (e₁ a) = 0 := by
  constructor
  · intro h a
    rw [← abelian_heights_eq_of_zmod_lem_10 h₂, h, Matrix.zero_mulVec, map_zero]
  · intro h
    refine abelian_heights_eq_of_matrix_zmod_lem h₂ fun a => ?_
    rw [abelian_heights_eq_of_zmod_lem_10 h₂, h, Matrix.zero_mulVec, map_zero]

theorem abelian_heights_eq_of_zmod_lem_8 {W₃ : WeierstrassCurve ℂ}
    {e₃ : (Fin 2 → ZMod p) →+ W₃.toAffine.Point}
    (h₂ : IsZmodPropPred20 W₂ p e₂) (h₃ : IsZmodPropPred20 W₃ p e₃)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point)
    (f' : W₂.toAffine.Point →+ W₃.toAffine.Point) :
    matrixZmodZmodDef_6 e₁ e₃ (f'.comp f) = matrixZmodZmodDef_6 e₂ e₃ f' * matrixZmodZmodDef_6 e₁ e₂ f := by
  refine abelian_heights_eq_of_matrix_zmod_lem h₃ fun a => ?_
  rw [← Matrix.mulVec_mulVec, abelian_heights_eq_of_zmod_lem_10 h₃, abelian_heights_eq_of_zmod_lem_10 h₃,
    abelian_heights_eq_of_zmod_lem_10 h₂, AddMonoidHom.comp_apply]

end Corollaries
