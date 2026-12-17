import Mathlib
import Proofs.Galois.GaloisNumberFieldPlaceEq40
import Proofs.Galois.GaloisNumberFieldPlaceEq31
import Proofs.NumberField.NumberFieldValuationSubgroup
import Proofs.General.AlgHomEq3

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem aux_le_lem_4276 (hcyc : IsCyclic Gal(M/K)) :
    ∃ κ : ℕ, ∀ k, κ ≤ k → valuationSubgroupDef K v k ≤ algHomSubgroupDef_3 K M v := by
  classical
  obtain ⟨d, aux_sym_6653, h_step_9836⟩ := IsAlgebraic.exists_integral_multiple
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (IsGalois.normalBasis K M 1)))
  set α₀ : M := IsGalois.normalBasis K M 1 with hα₀
  have h_step_2288 : (d : K) ≠ 0 := Int.cast_ne_zero.mpr aux_sym_6653
  have aux_sym_8385 : LinearIndependent K fun τ : Gal(M/K) => τ (d • α₀) := by
    have h0 := (IsGalois.normalBasis K M).linearIndependent.units_smul
      (fun _ : Gal(M/K) => Units.mk0 (d : K) h_step_2288)
    convert h0 using 1
    funext τ
    show τ (d • α₀) = Units.mk0 (d : K) h_step_2288 • (IsGalois.normalBasis K M τ)
    rw [IsGalois.normalBasis_apply, map_zsmul, Units.smul_mk0, Int.cast_smul_eq_zsmul]
  obtain ⟨c, h1, hmul⟩ := mem_of_lin_indep_lem_2 (v := v) (d • α₀) aux_sym_8385 h_step_9836
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  refine ⟨2 * c + 1, fun k hk => ?_⟩
  rw [valuationSubgroupDef, Subgroup.closure_le]
  rintro u ⟨-, hu1⟩
  set F := v.adicCompletion K
  set U : (F ⊗[K] M)ˣ := Units.map (algebraMap F (F ⊗[K] M)).toMonoidHom u with hU
  have hUc : (U : F ⊗[K] M) = algebraMap F (F ⊗[K] M) (u : F) := rfl
  have h_step_6662 : (U : F ⊗[K] M) - 1 ∈ aux_sym_5846 K M v (d • α₀) ((c : ℤ) + 1) := by
    have hs := aux_mem_lem_170 (v := v) (d • α₀) (k : ℤ) (-(c : ℤ)) ((u : F) - 1) hu1 1 h1
    have heq : ((u : F) - 1) • (1 : F ⊗[K] M) = (U : F ⊗[K] M) - 1 := by
      rw [hUc, sub_smul, one_smul, Algebra.algebraMap_eq_smul_one]
    rw [heq] at hs
    exact aux_le_lem_3120 (d • α₀) (by omega) hs
  have hfix : aux_sym_47 K M F σ U = U := by
    rw [hUc]; exact alg_hom_eq_lem_229 σ _
  obtain ⟨w, -, hw⟩ := (eq_of_lin_indep_subgroup_lem (d • α₀) aux_sym_8385 c hmul ((c : ℤ) + 1) (by omega) σ hσ).1
    U h_step_6662 hfix
  exact Subgroup.subset_closure ⟨w, by rw [hw, hUc]⟩

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
