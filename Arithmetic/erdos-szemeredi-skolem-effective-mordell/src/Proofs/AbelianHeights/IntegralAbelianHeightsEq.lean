module
public import Proofs.WittSubspace.IntegralDefsArtinGaloisMem

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic2.V AbcStatement Corollaries.Curves

private lemma abelian_heights_eq_lem_650 {F : Type} [Field F] [NumberField F] (t : F) :
    logHeightFinrankDef_6 1 (t ^ 2) 0 = ht t / 3 := by
  have core_arithmetic_eq_lem_15176 : ![(0 : F) ^ 6, 1 ^ 3, (t ^ 2) ^ 2] = ![0, 1, t ^ 4] := by
    ext i; fin_cases i <;> simp; ring
  unfold logHeightFinrankDef_6 ht
  rw [core_arithmetic_eq_lem_15176, logHeight_cons_zero, logHeight_swap, ← logHeight₁_eq_logHeight, logHeight₁_pow]
  push_cast
  field_simp
  ring

private lemma abelian_heights_eq_lem_2552 (matrixDef_584 : IsWittSubspaceExistsPred60) {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] (f : F →+* E) (t : F) (matrix_linear_exists_lem_1318 : 4 + 27 * t ^ 4 ≠ 0) : ht (f t) = ht t := by
  obtain ⟨C, -, h⟩ := matrixDef_584
  have hd : 4 * (1 : F) ^ 3 + 27 * (t ^ 2) ^ 2 ≠ 0 := by
    convert matrix_linear_exists_lem_1318 using 1; ring
  have h1 := (h F 1 (t ^ 2) 0 t (by ring) hd).2.2.2.2 E f
  rw [map_one, map_pow, map_zero, abelian_heights_eq_lem_650, abelian_heights_eq_lem_650] at h1
  linarith

theorem abelian_heights_eq_lem_2120 (matrixDef_584 : IsWittSubspaceExistsPred60) {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] (f : F →+* E) (z : F) : ht (f z) = ht z := by
  by_cases h0 : 4 + 27 * z ^ 4 = 0
  · have hz : z ≠ 0 := by
      rintro rfl; norm_num at h0
    have hi : 4 + 27 * z⁻¹ ^ 4 ≠ 0 := by
      intro h'
      have h'' : 4 * z ^ 4 + 27 = 0 := by
        have h_step_hyp_11988 : z ^ 4 ≠ 0 := pow_ne_zero 4 hz
        field_simp at h'
        linear_combination h'
      have h_eq_zero_hyp_12 : (713 : F) = 0 := by linear_combination 27 * h'' - 4 * h0
      norm_num at h_eq_zero_hyp_12
    have key := abelian_heights_eq_lem_2552 matrixDef_584 f z⁻¹ hi
    rw [map_inv₀] at key
    unfold ht at key ⊢
    rwa [logHeight₁_inv, logHeight₁_inv] at key
  · exact abelian_heights_eq_lem_2552 matrixDef_584 f z h0

end Corollaries.Integral
