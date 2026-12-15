import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticEqPart2
import Proofs.CoreArithmetic.VojtaEffectiveCoreArithmetic2072
import Proofs.AbelianHeights.EffectiveFormLogHeightFinrank
import Proofs.AbelianHeights.FieldWittSubspaceMvpoly
import Proofs.ArtinGalois.CoreArithmeticNs3310WittSubspaceMvpoly

namespace Corollaries.LogCotangent
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Arithmetic2.CoreArithmeticNs1306.GeneratedCotangent

private theorem core_arithmetic_le_lem_2838 : CoreArithmeticNs3170 (baseBound E.constantZero blockSize) :=
  (core_arithmetic_le_lem_3196 E.constantZero blockSize core_arithmetic_eq_lem_1372 core_arithmetic_prop_lem_326).1

private theorem core_arithmetic_prop_lem_916 (i j k : ℕ) (h : i + j = k) :
    CoreArithmeticNs78 i (Arithmetic2.V.EffectiveForm.jump^[j] (baseBound E.constantZero blockSize)) (Arithmetic2.V.EffectiveForm.jump^[k] (baseBound E.constantZero blockSize)) :=
  ⟨core_arithmetic_le_lem_2838.abs_le_lem_2052 j, fun b => le_of_eq (by rw [← h, Function.iterate_add_apply])⟩

private theorem core_arithmetic_prop_lem_2460 {G' : ℕ → ℕ} (h : ∀ b, Arithmetic2.V.EffectiveForm.jump vojtaConst b ≤ G' b) : Lift vojtaConst G' :=
  have matrix_eq_zero_lem_168 : Lift vojtaConst (Arithmetic2.V.EffectiveForm.jump vojtaConst) :=
    CoreArithmeticNs78.lift (i := 0) ⟨core_arithmetic_eq_lem_9540, fun b => by rw [zero_add, Function.iterate_one]⟩
  ⟨core_arithmetic_eq_lem_9540, fun b => (matrix_eq_zero_lem_168.2 b).trans (h b)⟩

theorem core_arithmetic_eq_lem_19090 : CoreArithmeticNs3494 (Arithmetic2.V.EffectiveForm.jump vojtaConst) PolynomialRingsNs54 := by
  intro G' h
  have core_arithmetic_eq_lem_15176 : vojtaConst = Arithmetic2.V.EffectiveForm.jump^[7] (baseBound E.constantZero blockSize) := rfl
  have hle : ∀ b, vojtaConst b ≤ G' b := fun b => (core_arithmetic_eq_lem_9540.core_arithmetic_le_lem_3312 b).trans (h b)
  have hL := core_arithmetic_prop_lem_2460 h
  have hsize : PolynomialRingsNs10.CoreArithmeticNs134 vojtaConst := core_arithmetic_eq_lem_7556 _ fun _ => le_rfl
  have h_step_hyp_2558 : PolynomialRingsNs10.CoreArithmeticNs134 (Arithmetic2.V.EffectiveForm.jump^[6] (baseBound E.constantZero blockSize)) := core_arithmetic_eq_lem_17696 _ _ (core_arithmetic_prop_lem_916 3 3 6 rfl)
  have h_step_hyp_19276 : IsSumLePred28 (Arithmetic2.V.EffectiveForm.jump^[6] (baseBound E.constantZero blockSize)) :=
    finrank_lt_lem_22 _ _ (CoreArithmeticNs78.lift (i := 0) (core_arithmetic_prop_lem_916 1 5 6 rfl))
  have h_step_hyp_6238 : Lift (Arithmetic2.V.EffectiveForm.jump^[6] (baseBound E.constantZero blockSize)) vojtaConst := by
    rw [core_arithmetic_eq_lem_15176]; exact CoreArithmeticNs78.lift (i := 0) (core_arithmetic_prop_lem_916 1 6 7 rfl)
  have hquot : IsSumLePred28 vojtaConst := finrank_lt_lem_22 _ _ h_step_hyp_6238
  have log_height_finrank_le_lem_62 : Field.IsSumExistsPred92 vojtaConst := Field.abelian_heights_mem_lem_28 _ _ h_step_hyp_6238 h_step_hyp_2558 h_step_hyp_19276
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Lang.AbelianHeightsNs158 vojtaConst := Lang.mvpoly_poly_exists_lem_202 _ _ h_step_hyp_6238 h_step_hyp_19276
  have h_step_hyp_18460 : Field.IsMvpolyPolyExistsPred206 vojtaConst := core_arithmetic_eq_lem_25260 _ fun _ => le_rfl
  exact ⟨core_arithmetic_eq_lem_7556 G' hle, Field.polynomial_rings_eq_lem_4634, core_arithmetic_eq_lem_25260 G' hle,
    core_arithmetic_eq_lem_12002 G' hle, Field.abelian_heights_mem_lem_28 _ _ hL hsize hquot, finrank_lt_lem_22 _ _ hL,
    Lang.mvpoly_poly_exists_lem_202 _ _ hL hquot, Lang.artin_galois_eq_lem_434 _ _ hL hsize h_step_hyp_18460 witt_subspace_prop_of_mvpoly_poly_lem_138,
    CoreArithmeticNs3310.artin_galois_eq_lem_2486 _ _ hL hsize log_height_finrank_le_lem_62 core_arithmetic_eq_lem_15724⟩

theorem core_arithmetic_prop_lem_3844 {i j : ℕ} (hij : i < j) :
    CoreArithmeticNs78 1 (Arithmetic2.V.EffectiveForm.jump^[i] vojtaConst) (Arithmetic2.V.EffectiveForm.jump^[j] vojtaConst) := by
  refine ⟨core_arithmetic_eq_lem_9540.abs_le_lem_2052 i, fun b => ?_⟩
  rw [Function.iterate_one, ← Function.iterate_succ_apply' Arithmetic2.V.EffectiveForm.jump i vojtaConst]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact core_arithmetic_eq_lem_9540.core_arithmetic_le_lem_2706 (i + 1) d b

end Corollaries.LogCotangent
