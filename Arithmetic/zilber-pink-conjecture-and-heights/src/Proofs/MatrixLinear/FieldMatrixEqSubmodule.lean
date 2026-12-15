module
public import Proofs.CoreArithmetic.FieldMatrixLinearNs44

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

attribute [local instance 2000] Pi.Function.module CoreArithmeticNs170.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem matrix_eq_of_submodule_lem_18 (t : Matrix κ' κ ℤ) (A : Submodule ℤ (κ → MatrixLinearNs44 ω W)) :
    (A.map (arithmeticAction (MatrixLinearNs44 ω W) t)).map (prodDef_68 ω W κ' : (κ' → MatrixLinearNs44 ω W) →ₗ[ℤ] (κ' × D → W)) =
      (A.map (prodDef_68 ω W κ : (κ → MatrixLinearNs44 ω W) →ₗ[ℤ] (κ × D → W))).map
        (arithmeticAction W (matrixDef_8 ω (toCoreArithmeticNs16 t : Matrix κ' κ O))) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, ← matrix_eq_lem_1092,
    core_arithmetic_eq_of_matrix_lem_176]

theorem matrix_eq_of_submodule_lem_10 (t : Matrix κ' κ ℤ) (B : Submodule ℤ (κ' → MatrixLinearNs44 ω W)) :
    (B.comap (arithmeticAction (MatrixLinearNs44 ω W) t)).map (prodDef_68 ω W κ : (κ → MatrixLinearNs44 ω W) →ₗ[ℤ] (κ × D → W)) =
      (B.map (prodDef_68 ω W κ' : (κ' → MatrixLinearNs44 ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (arithmeticAction W (matrixDef_8 ω (toCoreArithmeticNs16 t : Matrix κ' κ O))) := by
  ext y
  have h : (prodDef_68 ω W κ').symm (arithmeticAction W (matrixDef_8 ω (toCoreArithmeticNs16 t : Matrix κ' κ O)) y) =
      arithmeticAction (MatrixLinearNs44 ω W) t ((prodDef_68 ω W κ).symm y) := by
    apply (prodDef_68 ω W κ').injective
    rw [LinearEquiv.apply_symm_apply, ← matrix_eq_lem_1092, core_arithmetic_eq_of_matrix_lem_176, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, h]

theorem matrix_linear_eq_of_submodule_matrix_lem_18 (t : Matrix κ' κ O) (S : Submodule O (κ → MatrixLinearNs44 ω W)) :
    ((S.map (arithmeticAction (MatrixLinearNs44 ω W) t)).restrictScalars ℤ).map (prodDef_68 ω W κ' : (κ' → MatrixLinearNs44 ω W) →ₗ[ℤ] (κ' × D → W)) =
      ((S.restrictScalars ℤ).map (prodDef_68 ω W κ : (κ → MatrixLinearNs44 ω W) →ₗ[ℤ] (κ × D → W))).map (arithmeticAction W (matrixDef_8 ω t)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [Submodule.restrictScalars_mem] at hz
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨prodDef_68 ω W κ x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩, (core_arithmetic_eq_of_matrix_lem_176 ω W t x).symm⟩
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    refine Submodule.mem_map.mpr ⟨arithmeticAction (MatrixLinearNs44 ω W) t x, ?_, core_arithmetic_eq_of_matrix_lem_176 ω W t x⟩
    rw [Submodule.restrictScalars_mem]
    exact Submodule.mem_map_of_mem hx

theorem matrix_linear_eq_of_submodule_matrix_lem_6 (t : Matrix κ' κ O) (S : Submodule O (κ' → MatrixLinearNs44 ω W)) :
    ((S.comap (arithmeticAction (MatrixLinearNs44 ω W) t)).restrictScalars ℤ).map (prodDef_68 ω W κ : (κ → MatrixLinearNs44 ω W) →ₗ[ℤ] (κ × D → W)) =
      ((S.restrictScalars ℤ).map (prodDef_68 ω W κ' : (κ' → MatrixLinearNs44 ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (arithmeticAction W (matrixDef_8 ω t)) := by
  ext y
  have h : (prodDef_68 ω W κ').symm (arithmeticAction W (matrixDef_8 ω t) y) = arithmeticAction (MatrixLinearNs44 ω W) t ((prodDef_68 ω W κ).symm y) := by
    apply (prodDef_68 ω W κ').injective
    rw [LinearEquiv.apply_symm_apply, core_arithmetic_eq_of_matrix_lem_176, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.restrictScalars_mem, h]

theorem matrix_linear_eq_lem_2104 [DecidableEq ((κ ⊕ κ') × D)] (y : (κ × D) ⊕ (κ' × D) → W) :
    arithmeticAction W (matrixDef_788 (Equiv.sumProdDistrib κ κ' D).symm) y = y ∘ Equiv.sumProdDistrib κ κ' D := by
  funext b
  rw [matrix_sum_iff_lem_12, Function.comp_apply, Fintype.sum_eq_single (Equiv.sumProdDistrib κ κ' D b)]
  · rw [matrixDef_788, if_pos (Equiv.symm_apply_apply _ _)]
    exact (‹Module ℤ W›).one_smul _
  · intro a ha
    rw [matrixDef_788, if_neg]
    · exact (‹Module ℤ W›).zero_smul _
    intro h
    exact ha (by rw [← h, Equiv.apply_symm_apply])

theorem matrix_linear_eq_of_submodule_lem_114 [DecidableEq ((κ ⊕ κ') × D)] (A : Submodule ℤ (κ → MatrixLinearNs44 ω W))
    (B : Submodule ℤ (κ' → MatrixLinearNs44 ω W)) :
    (PlacedTensorLiouville.convex_measure_eq_lem_4092 A B).map (prodDef_68 ω W (κ ⊕ κ') : (κ ⊕ κ' → MatrixLinearNs44 ω W) →ₗ[ℤ] ((κ ⊕ κ') × D → W)) =
      (PlacedTensorLiouville.convex_measure_eq_lem_4092 (A.map (prodDef_68 ω W κ : (κ → MatrixLinearNs44 ω W) →ₗ[ℤ] (κ × D → W)))
        (B.map (prodDef_68 ω W κ' : (κ' → MatrixLinearNs44 ω W) →ₗ[ℤ] (κ' × D → W)))).map
          (arithmeticAction W (matrixDef_788 (Equiv.sumProdDistrib κ κ' D).symm)) := by
  ext y
  constructor
  · intro hy
    rw [Submodule.mem_map_equiv] at hy
    refine Submodule.mem_map.mpr ⟨y ∘ (Equiv.sumProdDistrib κ κ' D).symm, ?_, ?_⟩
    · simp only [PlacedTensorLiouville.convex_measure_eq_lem_4092, Submodule.mem_inf, Submodule.mem_comap, LinearMap.funLeft_apply,
        Submodule.mem_map_equiv] at hy ⊢
      exact hy
    · rw [matrix_linear_eq_lem_2104]
      funext b
      simp
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [matrix_linear_eq_lem_2104, Submodule.mem_map_equiv]
    simp only [PlacedTensorLiouville.convex_measure_eq_lem_4092, Submodule.mem_inf, Submodule.mem_comap, LinearMap.funLeft_apply,
      Submodule.mem_map_equiv] at hz ⊢
    exact hz

end AnalyticZeroFree.Field
