module
public import Proofs.Weierstrass.WeierstrassMvpolyMatrix

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

private lemma aux_lem_29141 (A B : ℤ) (x : ℚ) :
    (12 * x ^ 2 + 16 * A) * aux_sym_689 A B ![x, 1] 0 -
      (3 * x ^ 3 - 5 * A * x - 27 * B) * aux_sym_689 A B ![x, 1] 1 =
        4 * (aux_sym_2112 A B : ℚ) := by
  simp only [aux_sym_689, aux_sym_2112, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma aux_ne_zero_lem_950 (A B : ℤ) (hD : aux_sym_2112 A B ≠ 0) (x : ℚ)
    (hV : aux_sym_689 A B ![x, 1] 1 = 0) : aux_sym_689 A B ![x, 1] 0 ≠ 0 := by
  intro hU
  have h := aux_lem_29141 A B x
  rw [hU, hV] at h
  have : (aux_sym_2112 A B : ℚ) ≠ 0 := by exact_mod_cast hD
  exact this (by linarith)

private lemma aux_eq_lem_15163 (A B : ℤ) (x : ℚ) :
    aux_sym_689 A B ![x, 1] 1 = 4 * (x ^ 3 + A * x + B) := by
  simp [aux_sym_689]

private lemma aux_eq_lem_14668 (A B : ℤ) (x : ℚ) :
    aux_sym_689 A B ![x, 1] 0 = x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2 := by
  simp [aux_sym_689]

private lemma aux_eq_lem_10793 {A B : ℤ} {x y : ℚ}
    (h : (weierstrassDef_71 A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simp only [weierstrassDef_71] at h1
  linear_combination h1

theorem aux_sym_9664 : auxDef_9523 := by
  intro A B hD P
  classical
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    change (2 • (0 : auxDef_2138 A B)).xRep = (1 : ℚ) • aux_sym_689 A B (0 : auxDef_2138 A B).xRep
    rw [smul_zero, Affine.Point.xRep_zero]
    ext i
    fin_cases i <;> simp [aux_sym_689]
  · rw [two_nsmul, Affine.Point.xRep_some]
    have hy := aux_eq_lem_10793 h
    by_cases hn : y = (weierstrassDef_71 A B).toAffine.negY x y
    · have hy0 : y = 0 := by
        simp only [Affine.negY, weierstrassDef_71] at hn
        linarith
      have hV : aux_sym_689 A B ![x, 1] 1 = 0 := by
        rw [aux_eq_lem_15163, ← hy, hy0]
        ring
      have hU := aux_ne_zero_lem_950 A B hD x hV
      refine ⟨(aux_sym_689 A B ![x, 1] 0)⁻¹, inv_ne_zero hU, ?_⟩
      rw [Affine.Point.xRep_add_self_of_Y_eq h hn]
      ext i
      fin_cases i
      · simp [hU]
      · simp [hV]
    · have hy0 : y ≠ 0 := by
        intro hy0
        apply hn
        simp [Affine.negY, weierstrassDef_71, hy0]
      have hV : aux_sym_689 A B ![x, 1] 1 ≠ 0 := by
        rw [aux_eq_lem_15163, ← hy]
        exact mul_ne_zero four_ne_zero (pow_ne_zero 2 hy0)
      refine ⟨(aux_sym_689 A B ![x, 1] 1)⁻¹, inv_ne_zero hV, ?_⟩
      rw [Affine.Point.xRep_add_self_of_Y_ne h hn]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
        rw [aux_eq_lem_14668, aux_eq_lem_15163]
        rw [eq_comm, inv_mul_eq_div]
        congr 1 <;> simp only [weierstrassDef_71, b₂, b₄, b₆, b₈] <;> ring
      · simp [hV]

end AuxNs3019
