import Mathlib
import Proofs.ArtinGalois.DeductionArtinGaloisExistsPart3
import Proofs.ArtinGalois.DeductionArtinGaloisExistsPart2
import Proofs.AbelianHeights.DeductionAbsPrimeSpectrum
import Proofs.CoreArithmetic.DeductionMatrixSumEq

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem artin_galois_le_lem_1458 (hcyc : IsCyclic Gal(M/K)) :
    ∃ κ : ℕ, ∀ k, κ ≤ k → IsAbsPrimeSpectrumLePred K v k ≤ IsAbsExistsPred168 K M v := by
  classical
  obtain ⟨d, core_arithmetic_exists_lem_828, h_step_hyp_11206⟩ := IsAlgebraic.exists_integral_multiple
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (IsGalois.normalBasis K M 1)))
  set α₀ : M := IsGalois.normalBasis K M 1 with hα₀
  have h_det_mem_hyp : (d : K) ≠ 0 := Int.cast_ne_zero.mpr core_arithmetic_exists_lem_828
  have matrixLinearDef_1242 : LinearIndependent K fun τ : Gal(M/K) => τ (d • α₀) := by
    have h0 := (IsGalois.normalBasis K M).linearIndependent.units_smul
      (fun _ : Gal(M/K) => Units.mk0 (d : K) h_det_mem_hyp)
    convert h0 using 1
    funext τ
    show τ (d • α₀) = Units.mk0 (d : K) h_det_mem_hyp • (IsGalois.normalBasis K M τ)
    rw [IsGalois.normalBasis_apply, map_zsmul, Units.smul_mk0, Int.cast_smul_eq_zsmul]
  obtain ⟨c, h1, hmul⟩ := artin_galois_mem_of_lin_indep_lem_4 (v := v) (d • α₀) matrixLinearDef_1242 h_step_hyp_11206
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  refine ⟨2 * c + 1, fun k hk => ?_⟩
  rw [IsAbsPrimeSpectrumLePred, Subgroup.closure_le]
  rintro u ⟨-, hu1⟩
  set F := v.adicCompletion K
  set U : (F ⊗[K] M)ˣ := Units.map (algebraMap F (F ⊗[K] M)).toMonoidHom u with hU
  have hUc : (U : F ⊗[K] M) = algebraMap F (F ⊗[K] M) (u : F) := rfl
  have h_step_hyp_7594 : (U : F ⊗[K] M) - 1 ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v (d • α₀) ((c : ℤ) + 1) := by
    have hs := matrix_linear_mem_lem_158 (v := v) (d • α₀) (k : ℤ) (-(c : ℤ)) ((u : F) - 1) hu1 1 h1
    have heq : ((u : F) - 1) • (1 : F ⊗[K] M) = (U : F ⊗[K] M) - 1 := by
      rw [hUc, sub_smul, one_smul, Algebra.algebraMap_eq_smul_one]
    rw [heq] at hs
    exact artin_galois_le_lem_1070 (d • α₀) (by omega) hs
  have hfix : arithmeticAction K M F σ U = U := by
    rw [hUc]; exact matrix_linear_eq_of_matrix_lem_798 σ _
  obtain ⟨w, -, hw⟩ := (artin_galois_exists_of_lin_indep_lem_2 (d • α₀) matrixLinearDef_1242 c hmul ((c : ℤ) + 1) (by omega) σ hσ).1
    U h_step_hyp_7594 hfix
  exact Subgroup.subset_closure ⟨w, by rw [hw, hUc]⟩

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
