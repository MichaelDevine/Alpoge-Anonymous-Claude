module
public import Proofs.WittSubspace.CorollariesAbelianHeights798

@[expose] public section

namespace Corollaries

open WeierstrassCurve

private lemma abelian_heights_eq_lem_2826 (A B : ℤ) (x : ℚ) :
    (12 * x ^ 2 + 16 * A) * wittSubspaceDef_58 A B ![x, 1] 0 -
      (3 * x ^ 3 - 5 * A * x - 27 * B) * wittSubspaceDef_58 A B ![x, 1] 1 =
        4 * (wittSubspaceDef_222 A B : ℚ) := by
  simp only [wittSubspaceDef_58, wittSubspaceDef_222, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma abelian_heights_ne_zero_lem_310 (A B : ℤ) (hD : wittSubspaceDef_222 A B ≠ 0) (x : ℚ)
    (hV : wittSubspaceDef_58 A B ![x, 1] 1 = 0) : wittSubspaceDef_58 A B ![x, 1] 0 ≠ 0 := by
  intro hU
  have h := abelian_heights_eq_lem_2826 A B x
  rw [hU, hV] at h
  have : (wittSubspaceDef_222 A B : ℚ) ≠ 0 := by exact_mod_cast hD
  exact this (by linarith)

private lemma abelian_heights_eq_lem_2960 (A B : ℤ) (x : ℚ) :
    wittSubspaceDef_58 A B ![x, 1] 1 = 4 * (x ^ 3 + A * x + B) := by
  simp [wittSubspaceDef_58]

private lemma abelian_heights_eq_lem_2848 (A B : ℤ) (x : ℚ) :
    wittSubspaceDef_58 A B ![x, 1] 0 = x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2 := by
  simp [wittSubspaceDef_58]

private lemma abelian_heights_eq_lem_2098 {A B : ℤ} {x y : ℚ}
    (h : (abelianHeightsDef_798 A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simp only [abelianHeightsDef_798] at h1
  linear_combination h1

theorem abs_lt_lem_488 : IsWittSubspaceExistsPred218 := by
  intro A B hD P
  classical
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    change (2 • (0 : WittSubspaceStruct44 A B)).xRep = (1 : ℚ) • wittSubspaceDef_58 A B (0 : WittSubspaceStruct44 A B).xRep
    rw [smul_zero, Affine.Point.xRep_zero]
    ext i
    fin_cases i <;> simp [wittSubspaceDef_58]
  · rw [two_nsmul, Affine.Point.xRep_some]
    have hy := abelian_heights_eq_lem_2098 h
    by_cases hn : y = (abelianHeightsDef_798 A B).toAffine.negY x y
    · have hy0 : y = 0 := by
        simp only [Affine.negY, abelianHeightsDef_798] at hn
        linarith
      have hV : wittSubspaceDef_58 A B ![x, 1] 1 = 0 := by
        rw [abelian_heights_eq_lem_2960, ← hy, hy0]
        ring
      have hU := abelian_heights_ne_zero_lem_310 A B hD x hV
      refine ⟨(wittSubspaceDef_58 A B ![x, 1] 0)⁻¹, inv_ne_zero hU, ?_⟩
      rw [Affine.Point.xRep_add_self_of_Y_eq h hn]
      ext i
      fin_cases i
      · simp [hU]
      · simp [hV]
    · have hy0 : y ≠ 0 := by
        intro hy0
        apply hn
        simp [Affine.negY, abelianHeightsDef_798, hy0]
      have hV : wittSubspaceDef_58 A B ![x, 1] 1 ≠ 0 := by
        rw [abelian_heights_eq_lem_2960, ← hy]
        exact mul_ne_zero four_ne_zero (pow_ne_zero 2 hy0)
      refine ⟨(wittSubspaceDef_58 A B ![x, 1] 1)⁻¹, inv_ne_zero hV, ?_⟩
      rw [Affine.Point.xRep_add_self_of_Y_ne h hn]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
        rw [abelian_heights_eq_lem_2848, abelian_heights_eq_lem_2960]
        rw [eq_comm, inv_mul_eq_div]
        congr 1 <;> simp only [abelianHeightsDef_798, b₂, b₄, b₆, b₈] <;> ring
      · simp [hV]

end Corollaries
