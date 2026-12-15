module
public import Proofs.AbelianHeights.CorollariesMatrixDet74

public import Proofs.WittSubspace.CorollariesWittSubspaceExistsPart2

@[expose] public section

namespace Corollaries

open CongruenceSubgroup Matrix
open scoped MatrixGroups

private lemma matrix_zmod_iff_lem_14 (N : ℕ) (g : SL(2, ℤ)) : g ∈ Gamma0 N ↔ (N : ℤ) ∣ g 1 0 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma matrix_eq_lem_894 (N : ℕ) :
    ((matrixDetDef_74 N : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (N : ℤ), 1] := rfl

private lemma matrix_eq_lem_402 (N n : ℕ) :
    ((matrixDetDef_74 N ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (N : ℤ) * n, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ]
    change ((matrixDetDef_74 N ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      ((matrixDetDef_74 N : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = _
    rw [ih, matrix_eq_lem_894]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

private lemma matrix_linear_eq_lem_12840 (N n : ℕ) (g : SL(2, ℤ)) :
    (matrixDetDef_74 N ^ n * g) 1 0 = (N : ℤ) * n * g 0 0 + g 1 0 := by
  change (((matrixDetDef_74 N ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
    (g : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
  rw [matrix_eq_lem_402]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma matrix_linear_mem_of_prime_zmod_lem (N p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (hg : g ∈ Gamma0 N)
    (ha : ((g 0 0 : ℤ) : ZMod p) ≠ 0) : ∃ n : ℕ, matrixDetDef_74 N ^ n * g ∈ Gamma0 (p * N) := by
  obtain ⟨c, hc⟩ := (matrix_zmod_iff_lem_14 N g).1 hg
  set n : ℕ := (-(c : ZMod p) * ((g 0 0 : ℤ) : ZMod p)⁻¹).val with hn
  have hk : (p : ℤ) ∣ (n : ℤ) * g 0 0 + c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hn, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ ha, neg_add_cancel]
  refine ⟨n, ?_⟩
  rw [matrix_zmod_iff_lem_14, matrix_linear_eq_lem_12840, hc]
  obtain ⟨m, hm⟩ := hk
  exact ⟨m, by push_cast; linear_combination (N : ℤ) * hm⟩

private lemma prime_zmod_ne_zero_lem_2 (M : ℕ) : ModularGroup.T ∈ Gamma0 M := by
  rw [matrix_zmod_iff_lem_14, ModularGroup.coe_T]
  simp

private lemma zmod_ne_zero_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ))
    (ha : ((g 0 0 : ℤ) : ZMod p) = 0) : (((ModularGroup.T * g) 0 0 : ℤ) : ZMod p) ≠ 0 := by
  have diff_det_eq_of_matrix_lem_6 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hcast := congrArg (Int.cast : ℤ → ZMod p) diff_det_eq_of_matrix_lem_6
  change (((((ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
    (g : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 : ℤ) : ZMod p) ≠ 0
  rw [ModularGroup.coe_T]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, one_mul]
  intro h
  push_cast at h hcast
  rw [ha, zero_add] at h
  rw [ha, h] at hcast
  simp at hcast

theorem matrix_linear_eq_lem_946 : IsPrimeEqPred64 := by
  intro N p hp
  have := Fact.mk hp
  apply le_antisymm
  · refine sup_le ?_ ?_
    · intro g hg
      rw [matrix_zmod_iff_lem_14] at hg ⊢
      exact dvd_trans ⟨p, by push_cast; ring⟩ hg
    · rw [Subgroup.zpowers_le, matrix_zmod_iff_lem_14, matrix_eq_lem_894]
      simp
  · intro g hg
    set H := Gamma0 (p * N) ⊔ Subgroup.zpowers (matrixDetDef_74 N)
    have core_arithmetic_eq_lem_15176 : ∀ n : ℕ, matrixDetDef_74 N ^ n ∈ H := fun n =>
      Subgroup.mem_sup_right (Subgroup.npow_mem_zpowers _ n)
    have hG : ∀ x ∈ Gamma0 (p * N), x ∈ H := fun x hx => Subgroup.mem_sup_left hx
    by_cases ha : ((g 0 0 : ℤ) : ZMod p) = 0
    · have h_step_hyp_8726 : ModularGroup.T * g ∈ Gamma0 N :=
        (Gamma0 N).mul_mem (prime_zmod_ne_zero_lem_2 N) hg
      obtain ⟨n, hn⟩ := matrix_linear_mem_of_prime_zmod_lem N p _ h_step_hyp_8726 (zmod_ne_zero_of_prime_lem_2 p g ha)
      have hg' : g = ModularGroup.T⁻¹ *
          ((matrixDetDef_74 N ^ n)⁻¹ * (matrixDetDef_74 N ^ n * (ModularGroup.T * g))) := by group
      rw [hg']
      exact H.mul_mem (H.inv_mem (hG _ (prime_zmod_ne_zero_lem_2 _)))
        (H.mul_mem (H.inv_mem (core_arithmetic_eq_lem_15176 n)) (hG _ hn))
    · obtain ⟨n, hn⟩ := matrix_linear_mem_of_prime_zmod_lem N p g hg ha
      have hg' : g = (matrixDetDef_74 N ^ n)⁻¹ * (matrixDetDef_74 N ^ n * g) := by group
      rw [hg']
      exact H.mul_mem (H.inv_mem (core_arithmetic_eq_lem_15176 n)) (hG _ hn)

end Corollaries
