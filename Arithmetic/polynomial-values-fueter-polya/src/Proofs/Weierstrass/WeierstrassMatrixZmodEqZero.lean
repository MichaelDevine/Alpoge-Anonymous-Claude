module
public import Proofs.Weierstrass.WeierstrassMatrixZmod3

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

private lemma eq_zero_of_zmod_lem_31 (a : Fin 2 → ZMod p) : p • a = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma zmod_sum_eq_lem_10 (a : Fin 2 → ZMod p) :
    a = ∑ j, (a j).val • (Pi.single j 1 : Fin 2 → ZMod p) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, nsmul_one,
    ZMod.natCast_zmod_val, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma matrix_eq_lem_264 (h₂ : weierstrassZmodComplexDef_5 W₂ p e₂)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point) (j : Fin 2) :
    e₂ ((weierstrassMatrixZmodDef e₁ e₂ f).mulVec (Pi.single j 1)) = f (e₁ (Pi.single j 1)) := by
  have hp : p • f (e₁ (Pi.single j 1)) = 0 := by
    rw [← map_nsmul, ← map_nsmul, eq_zero_of_zmod_lem_31, map_zero, map_zero]
  have h : ∃ b, e₂ b = f (e₁ (Pi.single j 1)) := h₂.2 _ hp
  have hcol : (weierstrassMatrixZmodDef e₁ e₂ f).mulVec (Pi.single j 1) = Classical.choose h := by
    funext i
    simp [Matrix.mulVec_single, weierstrassMatrixZmodDef, h]
  rw [hcol, Classical.choose_spec h]

private lemma eq_of_matrix_zmod_lem_5 (h₂ : weierstrassZmodComplexDef_5 W₂ p e₂)
    {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : ∀ a, e₂ (M.mulVec a) = e₂ (N.mulVec a)) :
    M = N := by
  ext i j
  have := congrFun (h₂.1 (h (Pi.single j 1))) i
  simpa [Matrix.mulVec_single] using this

theorem matrix_eq_of_zmod_lem_4 (h₂ : weierstrassZmodComplexDef_5 W₂ p e₂)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point)
    (a : Fin 2 → ZMod p) : e₂ ((weierstrassMatrixZmodDef e₁ e₂ f).mulVec a) = f (e₁ a) := by
  rw [zmod_sum_eq_lem_10 a, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, map_sum, map_nsmul, matrix_eq_lem_264 h₂]

theorem aux_iff_lem_1149 (h₂ : weierstrassZmodComplexDef_5 W₂ p e₂)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point) :
    weierstrassMatrixZmodDef e₁ e₂ f = 0 ↔ ∀ a, f (e₁ a) = 0 := by
  constructor
  · intro h a
    rw [← matrix_eq_of_zmod_lem_4 h₂, h, Matrix.zero_mulVec, map_zero]
  · intro h
    refine eq_of_matrix_zmod_lem_5 h₂ fun a => ?_
    rw [matrix_eq_of_zmod_lem_4 h₂, h, Matrix.zero_mulVec, map_zero]

theorem eq_of_weierstrass_zmod_lem_3 {W₃ : WeierstrassCurve ℂ}
    {e₃ : (Fin 2 → ZMod p) →+ W₃.toAffine.Point}
    (h₂ : weierstrassZmodComplexDef_5 W₂ p e₂) (h₃ : weierstrassZmodComplexDef_5 W₃ p e₃)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point)
    (f' : W₂.toAffine.Point →+ W₃.toAffine.Point) :
    weierstrassMatrixZmodDef e₁ e₃ (f'.comp f) = weierstrassMatrixZmodDef e₂ e₃ f' * weierstrassMatrixZmodDef e₁ e₂ f := by
  refine eq_of_matrix_zmod_lem_5 h₃ fun a => ?_
  rw [← Matrix.mulVec_mulVec, matrix_eq_of_zmod_lem_4 h₃, matrix_eq_of_zmod_lem_4 h₃,
    matrix_eq_of_zmod_lem_4 h₂, AddMonoidHom.comp_apply]

end AuxNs3019
