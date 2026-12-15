import Proofs.WittSubspace.FixedDegreeDefsMatrixMatrix268

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory
open Arithmetic2.Roth.Subspace2 (wittSubspaceDef_798 witt_subspace_eq_lem_494)
open scoped Classical Kronecker

namespace WittSubspaceNs532

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

def finrankDef_14 : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ index F :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
      ← NumberField.mixedEmbedding.finrank (K := F),
      Module.finrank_eq_card_basis (mixedEmbedding.stdBasis F)])

def infPlaceDiscrMatrixDef : Matrix (index F) (index F) ℝ :=
  (mixedEmbedding.stdBasis F).toMatrix ((latticeBasis F).reindex (finrankDef_14 F))

theorem inf_place_discr_det_eq_lem :
    |(infPlaceDiscrMatrixDef F).det| = (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| := by
  have h := ZSpan.measure_fundamentalDomain ((latticeBasis F).reindex (finrankDef_14 F))
    volume (mixedEmbedding.stdBasis F)
  rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_latticeBasis,
    volume_fundamentalDomain_stdBasis, mul_one] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  rw [infPlaceDiscrMatrixDef, ← Module.Basis.det_apply, ← h2, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm,
    Int.norm_eq_abs]

theorem det_ne_zero_lem_168 : (infPlaceDiscrMatrixDef F).det ≠ 0 := by
  intro h
  have h1 := inf_place_discr_det_eq_lem F
  rw [h, abs_zero] at h1
  have hD : (0 : ℝ) < |(discr F : ℝ)| :=
    abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero (K := F))
  have h2 : 0 < (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| :=
    mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.2 hD)
  linarith

def coreArithmeticDef_2416 (p : index F × Fin n) : index F × Fin n → ℝ :=
  wittSubspaceDef_798 F n (Pi.single p.2 (integralBasis F ((finrankDef_14 F).symm p.1)))

theorem matrix_eq_lem_1756 :
    Matrix.of (coreArithmeticDef_2416 F n) = (infPlaceDiscrMatrixDef F)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨τ, k⟩ ⟨τ', k'⟩
  simp only [Matrix.of_apply, coreArithmeticDef_2416, witt_subspace_eq_lem_494, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, infPlaceDiscrMatrixDef, Module.Basis.toMatrix_apply,
    Module.Basis.reindex_apply, latticeBasis_apply, Pi.single_apply]
  by_cases h : k' = k
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem matrix_det_card_eq_lem_10 : (Matrix.of (coreArithmeticDef_2416 F n)).det = (infPlaceDiscrMatrixDef F).det ^ n := by
  rw [matrix_eq_lem_1756, det_kronecker, det_transpose, det_one, one_pow, mul_one, Fintype.card_fin]

def matrixDetDef_30 : Module.Basis (index F × Fin n) ℝ (index F × Fin n → ℝ) :=
  (Pi.basisFun ℝ _).map (Matrix.toLinearEquiv' (Matrix.of (coreArithmeticDef_2416 F n))ᵀ
    (Matrix.invertibleOfIsUnitDet _ (by
      rw [det_transpose, matrix_det_card_eq_lem_10]
      exact (pow_ne_zero _ (det_ne_zero_lem_168 F)).isUnit)))

theorem submodule_matrix_det_eq_lem (p : index F × Fin n) : matrixDetDef_30 F n p = coreArithmeticDef_2416 F n p := by
  rw [matrixDetDef_30, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.toLin' (Matrix.of (coreArithmeticDef_2416 F n))ᵀ (Pi.single p 1) = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp

theorem submodule_det_abs_eq_lem :
    ZLattice.covolume (Submodule.span ℤ (Set.range (matrixDetDef_30 F n))) = |(infPlaceDiscrMatrixDef F).det| ^ n := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (matrixDetDef_30 F n) volume), ZSpan.volume_real_fundamentalDomain]
  have h : Matrix.of ⇑(matrixDetDef_30 F n) = Matrix.of (coreArithmeticDef_2416 F n) := by
    ext p q
    rw [Matrix.of_apply, Matrix.of_apply, submodule_matrix_det_eq_lem]
  rw [h, matrix_det_card_eq_lem_10, abs_pow]

def wittSubspaceDef_148 : (Fin n → 𝓞 F) →ₗ[ℤ] (index F × Fin n → ℝ) :=
  ((wittSubspaceDef_798 F n).comp ((algebraMap (𝓞 F) F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap

theorem witt_subspace_eq_lem_1970 (y : Fin n → 𝓞 F) :
    wittSubspaceDef_148 F n y = wittSubspaceDef_798 F n fun k => algebraMap (𝓞 F) F (y k) := rfl

omit [NumberField F] in
theorem witt_subspace_eq_lem_1794 (k : Fin n) (x : 𝓞 F) :
    (fun j => algebraMap (𝓞 F) F ((Pi.single k x : Fin n → 𝓞 F) j)) =
      Pi.single k (algebraMap (𝓞 F) F x) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem submodule_eq_lem_54 :
    LinearMap.range (wittSubspaceDef_148 F n) = Submodule.span ℤ (Set.range (matrixDetDef_30 F n)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    let IsCoreArithmeticLePred324 := Pi.basis fun _ : Fin n => RingOfIntegers.basis F
    rw [← IsCoreArithmeticLePred324.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(finrankDef_14 F q.2, q.1), ?_⟩)
    rw [submodule_matrix_det_eq_lem, coreArithmeticDef_2416, witt_subspace_eq_lem_1970, Pi.basis_apply, witt_subspace_eq_lem_1794,
      Equiv.symm_apply_apply, integralBasis_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨Pi.single p.2 (RingOfIntegers.basis F ((finrankDef_14 F).symm p.1)), ?_⟩
    rw [submodule_matrix_det_eq_lem, coreArithmeticDef_2416, witt_subspace_eq_lem_1970, witt_subspace_eq_lem_1794, integralBasis_apply]

theorem inj_eq_zero_lem_26 : Function.Injective (wittSubspaceDef_798 F n) := by
  refine (injective_iff_map_eq_zero (wittSubspaceDef_798 F n)).2 fun z hz => ?_
  funext k
  have h_step_hyp_16344 : mixedEmbedding F (z k) = 0 := by
    apply (mixedEmbedding.stdBasis F).repr.injective
    ext τ
    have := congrFun hz (τ, k)
    simpa [witt_subspace_eq_lem_494] using this
  simpa using (map_eq_zero_iff _ (mixedEmbedding F).injective).1 h_step_hyp_16344

theorem submodule_eq_lem_94 :
    (Submodule.span ℤ (Set.range (matrixDetDef_30 F n))).toAddSubgroup =
      (wittSubspaceDef_674 F n).map (wittSubspaceDef_798 F n) := by
  rw [← submodule_eq_lem_54]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun k => algebraMap (𝓞 F) F (x k), fun k => (x k).isIntegral_coe, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun k => ⟨z k, hz k⟩, rfl⟩

end WittSubspaceNs532

open WittSubspaceNs532 in
theorem witt_subspace_eq_lem_3068 : WittSubspaceNs532 := by
  intro F _ _ n Λ N hN hle hden
  set L₀ := Submodule.span ℤ (Set.range (matrixDetDef_30 F n)) with h_lt_hyp_1648
  set L := (Λ.map (wittSubspaceDef_798 F n)).toIntSubmodule with hL
  have h_le_hyp_14422 : L₀ ≤ L := by
    intro y hy
    have hy' : y ∈ L₀.toAddSubgroup := hy
    rw [h_lt_hyp_1648, submodule_eq_lem_94] at hy'
    exact AddSubgroup.map_mono hle hy'
  have hmul : ∀ y ∈ L, (N : ℤ) • y ∈ L₀ := by
    rintro _ ⟨z, hz, rfl⟩
    have h : (N : ℤ) • wittSubspaceDef_798 F n z ∈ L₀.toAddSubgroup := by
      rw [h_lt_hyp_1648, submodule_eq_lem_94, ← map_zsmul]
      refine ⟨(N : ℤ) • z, fun k => ?_, rfl⟩
      simpa [Pi.smul_apply, zsmul_eq_mul] using hden z hz k
    exact h
  have : DiscreteTopology L := by
    refine DiscreteTopology.of_continuous_injective
      (f := fun y : L => (⟨(N : ℤ) • (y : index F × Fin n → ℝ), hmul y y.2⟩ : L₀))
      ((continuous_const_smul _).comp continuous_subtype_val |>.subtype_mk _) ?_
    intro y y' h
    have h' : (N : ℤ) • (y : index F × Fin n → ℝ) = (N : ℤ) • (y' : index F × Fin n → ℝ) :=
      congrArg Subtype.val h
    exact Subtype.ext (smul_right_injective _ (by exact_mod_cast hN.ne') h')
  have : IsZLattice ℝ L := ⟨by
    refine eq_top_iff.2 ?_
    rw [← (IsZLattice.span_top : Submodule.span ℝ (L₀ : Set (index F × Fin n → ℝ)) = ⊤)]
    exact Submodule.span_mono h_le_hyp_14422⟩
  refine ⟨L, inferInstance, inferInstance, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · have hrel : L₀.toAddSubgroup.relIndex L.toAddSubgroup =
        ((wittSubspaceDef_674 F n).addSubgroupOf Λ).index := by
      rw [submodule_eq_lem_94]
      exact AddSubgroup.relIndex_map_map_of_injective _ _ (inj_eq_zero_lem_26 F n)
    have hcov := ZLattice.covolume_div_covolume_eq_relIndex L₀ L h_le_hyp_14422
    rw [hrel, div_eq_iff (ZLattice.covolume_pos L volume).ne'] at hcov
    rw [mul_comm, ← hcov, submodule_det_abs_eq_lem, inf_place_discr_det_eq_lem]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))

end Arithmetic2.FixedDegree
