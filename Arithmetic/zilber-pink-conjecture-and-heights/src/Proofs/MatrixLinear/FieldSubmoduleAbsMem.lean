module
public import Proofs.MatrixLinear.FieldMatrixEqSubmodule

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

attribute [local instance 2000] Pi.Function.module CoreArithmeticNs170.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : Closed2)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def IsSubmoduleAbsMemPred (κ : Type) : Set (Submodule ℤ (κ → MatrixLinearNs44 ω T.W)) :=
  {A | A.map (prodDef_68 ω T.W κ : (κ → MatrixLinearNs44 ω T.W) →ₗ[ℤ] (κ × D → T.W)) ∈ T.D (κ × D) ∧
    ∀ a : O, ∀ x ∈ A, a • x ∈ A}

theorem matrix_linear_prop_lem_2264 : SubmoduleStruct54 ℤ (MatrixLinearNs44 ω T.W) (IsSubmoduleAbsMemPred ω T) where
  bot_mem ι _ := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [Submodule.map_bot]
      exact T.bot_mem (ι × D)
    · rw [(Submodule.mem_bot ℤ).mp hx, smul_zero]
      exact Submodule.zero_mem _
  inf_mem hA hB := by
    refine ⟨?_, fun a x hx => ⟨hA.2 a x hx.1, hB.2 a x hx.2⟩⟩
    rw [Submodule.map_inf _ (prodDef_68 ω T.W _).injective]
    exact T.inf_mem hA.1 hB.1
  sup_mem hA hB := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [Submodule.map_sup]
      exact T.sup_mem hA.1 hB.1
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [smul_add]
      exact Submodule.add_mem_sup (hA.2 a y hy) (hB.2 a z hz)
  map_mem t A hA := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [matrix_eq_of_submodule_lem_18]
      exact T.map_mem _ hA.1
    · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      rw [core_arithmetic_eq_of_matrix_lem_48]
      exact Submodule.mem_map_of_mem (hA.2 a y hy)
  polynomial_rings_mem_lem_380 t B hB := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [matrix_eq_of_submodule_lem_10]
      exact T.polynomial_rings_mem_lem_380 _ hB.1
    · rw [Submodule.mem_comap, ← core_arithmetic_eq_of_matrix_lem_48]
      exact hB.2 a _ hx

def matrixLinearDef_1354 : CoreArithmeticNs170 ℤ := CoreArithmeticNs170.convexMeasureDef_16 (MatrixLinearNs44 ω T.W) (IsSubmoduleAbsMemPred ω T) (matrix_linear_prop_lem_2264 ω T)

def IsMatrixLinearIffPred54 (κ : Type) [Fintype κ] (A : (matrixLinearDef_1354 ω T).Sub κ) : T.Sub (κ × D) :=
  ⟨A.1.map (prodDef_68 ω T.W κ : (κ → MatrixLinearNs44 ω T.W) →ₗ[ℤ] (κ × D → T.W)), A.2.1⟩

theorem submodule_iff_lem_36 {A B : (matrixLinearDef_1354 ω T).Sub κ} : IsMatrixLinearIffPred54 ω T κ A ≤ IsMatrixLinearIffPred54 ω T κ B ↔ A ≤ B :=
  Submodule.map_le_map_iff_of_injective (prodDef_68 ω T.W κ).injective _ _

theorem submodule_eq_lem_296 (A B : (matrixLinearDef_1354 ω T).Sub κ) : IsMatrixLinearIffPred54 ω T κ (A ⊓ B) = IsMatrixLinearIffPred54 ω T κ A ⊓ IsMatrixLinearIffPred54 ω T κ B :=
  Subtype.ext (Submodule.map_inf _ (prodDef_68 ω T.W κ).injective)

theorem submodule_matrix_eq_lem (A B : (matrixLinearDef_1354 ω T).Sub κ) : IsMatrixLinearIffPred54 ω T κ (A ⊔ B) = IsMatrixLinearIffPred54 ω T κ A ⊔ IsMatrixLinearIffPred54 ω T κ B :=
  Subtype.ext (Submodule.map_sup _ _ _)

theorem matrix_linear_eq_of_matrix_lem_1152 (t : Matrix κ' κ ℤ) (A : (matrixLinearDef_1354 ω T).Sub κ) :
    IsMatrixLinearIffPred54 ω T κ' (A.map t) = matrixMatrixDef_244 T ω (toCoreArithmeticNs16 t) (IsMatrixLinearIffPred54 ω T κ A) :=
  Subtype.ext (matrix_eq_of_submodule_lem_18 ω T.W t A.1)

theorem matrix_linear_eq_of_matrix_lem_978 (t : Matrix κ' κ ℤ) (B : (matrixLinearDef_1354 ω T).Sub κ') :
    IsMatrixLinearIffPred54 ω T κ (B.tensorLiouvilleDef_10 t) = matrixDef_162 T ω (toCoreArithmeticNs16 t) (IsMatrixLinearIffPred54 ω T κ' B) :=
  Subtype.ext (matrix_eq_of_submodule_lem_10 ω T.W t B.1)

theorem matrix_linear_eq_lem_5528 [DecidableEq ((κ ⊕ κ') × D)] (A : (matrixLinearDef_1354 ω T).Sub κ) (B : (matrixLinearDef_1354 ω T).Sub κ') :
    IsMatrixLinearIffPred54 ω T (κ ⊕ κ') (A.convex_measure_eq_lem_4092 B) =
      ((IsMatrixLinearIffPred54 ω T κ A).convex_measure_eq_lem_4092 (IsMatrixLinearIffPred54 ω T κ' B)).map (matrixDef_788 (Equiv.sumProdDistrib κ κ' D).symm) :=
  Subtype.ext (matrix_linear_eq_of_submodule_lem_114 ω T.W A.1 B.1)

theorem matrix_linear_iff_lem_434 [DecidableEq κ] (S : T.Sub (κ × D)) : S ∈ Set.range (IsMatrixLinearIffPred54 ω T κ) ↔ IsMatrixLePred38 T ω S := by
  constructor
  · rintro ⟨A, rfl⟩ a y hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨a • x, A.2.2 a x hx, matrix_eq_lem_1232 ω T.W a x⟩
  · intro hS
    have hA : (S.1.map ((prodDef_68 ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → MatrixLinearNs44 ω T.W))).map
        (prodDef_68 ω T.W κ : (κ → MatrixLinearNs44 ω T.W) →ₗ[ℤ] (κ × D → T.W)) = S.1 := by
      ext y
      rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply]
    refine ⟨⟨S.1.map ((prodDef_68 ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → MatrixLinearNs44 ω T.W)), ⟨?_, fun a x hx => ?_⟩⟩,
      Subtype.ext hA⟩
    · have h2 := S.2
      rw [← hA] at h2
      exact h2
    · obtain ⟨y, hy, rfl⟩ :=
        (Submodule.mem_map (f := ((prodDef_68 ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → MatrixLinearNs44 ω T.W)))).mp hx
      refine (Submodule.mem_map (f := ((prodDef_68 ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → MatrixLinearNs44 ω T.W)))).mpr
        ⟨arithmeticAction T.W (matrixDef_8 ω (a • (1 : Matrix κ κ O))) y, hS a (Submodule.mem_map_of_mem hy), ?_⟩
      apply (prodDef_68 ω T.W κ).injective
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, matrix_eq_lem_1232, LinearEquiv.apply_symm_apply]

end AnalyticZeroFree.Field
