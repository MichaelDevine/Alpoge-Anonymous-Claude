module
public import Proofs.Matrix.MatrixSubmoduleLinearMap42

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

attribute [local instance 2000] Pi.Function.module AuxStruct26.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : aux_sym_223)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def submoduleLinearMapDef_4 (κ : Type) : Set (Submodule ℤ (κ → AuxNs165 ω T.W)) :=
  {A | A.map (aux_decl_679 ω T.W κ : (κ → AuxNs165 ω T.W) →ₗ[ℤ] (κ × D → T.W)) ∈ T.D (κ × D) ∧
    ∀ a : O, ∀ x ∈ A, a • x ∈ A}

theorem aux_lem_29590 : MatrixSubmoduleComapStruct ℤ (AuxNs165 ω T.W) (submoduleLinearMapDef_4 ω T) where
  bot_mem ι _ := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [Submodule.map_bot]
      exact T.bot_mem (ι × D)
    · rw [(Submodule.mem_bot ℤ).mp hx, smul_zero]
      exact Submodule.zero_mem _
  inf_mem hA hB := by
    refine ⟨?_, fun a x hx => ⟨hA.2 a x hx.1, hB.2 a x hx.2⟩⟩
    rw [Submodule.map_inf _ (aux_decl_679 ω T.W _).injective]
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
    · rw [matrix_linear_map_of_submodule_lem_2]
      exact T.map_mem _ hA.1
    · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      rw [eq_of_matrix_lem_49]
      exact Submodule.mem_map_of_mem (hA.2 a y hy)
  aux_sym_6550 t B hB := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [matrix_linear_map_of_submodule_lem]
      exact T.aux_sym_6550 _ hB.1
    · rw [Submodule.mem_comap, ← eq_of_matrix_lem_49]
      exact hB.2 a _ hx

def auxDef_11831 : AuxStruct26 ℤ := AuxStruct26.aux_decl_157 (AuxNs165 ω T.W) (submoduleLinearMapDef_4 ω T) (aux_lem_29590 ω T)

def linearMapDef_59 (κ : Type) [Fintype κ] (A : (auxDef_11831 ω T).Sub κ) : T.Sub (κ × D) :=
  ⟨A.1.map (aux_decl_679 ω T.W κ : (κ → AuxNs165 ω T.W) →ₗ[ℤ] (κ × D → T.W)), A.2.1⟩

theorem aux_iff_lem_360 {A B : (auxDef_11831 ω T).Sub κ} : linearMapDef_59 ω T κ A ≤ linearMapDef_59 ω T κ B ↔ A ≤ B :=
  Submodule.map_le_map_iff_of_injective (aux_decl_679 ω T.W κ).injective _ _

theorem aux_eq_lem_10735 (A B : (auxDef_11831 ω T).Sub κ) : linearMapDef_59 ω T κ (A ⊓ B) = linearMapDef_59 ω T κ A ⊓ linearMapDef_59 ω T κ B :=
  Subtype.ext (Submodule.map_inf _ (aux_decl_679 ω T.W κ).injective)

theorem aux_eq_lem_928 (A B : (auxDef_11831 ω T).Sub κ) : linearMapDef_59 ω T κ (A ⊔ B) = linearMapDef_59 ω T κ A ⊔ linearMapDef_59 ω T κ B :=
  Subtype.ext (Submodule.map_sup _ _ _)

theorem eq_of_matrix_lem_756 (t : Matrix κ' κ ℤ) (A : (auxDef_11831 ω T).Sub κ) :
    linearMapDef_59 ω T κ' (A.map t) = matrixDef_296 T ω (toAuxStruct4 t) (linearMapDef_59 ω T κ A) :=
  Subtype.ext (matrix_linear_map_of_submodule_lem_2 ω T.W t A.1)

theorem eq_of_matrix_lem_647 (t : Matrix κ' κ ℤ) (B : (auxDef_11831 ω T).Sub κ') :
    linearMapDef_59 ω T κ (B.aux_sym_254 t) = matrixDef_54 T ω (toAuxStruct4 t) (linearMapDef_59 ω T κ' B) :=
  Subtype.ext (matrix_linear_map_of_submodule_lem ω T.W t B.1)

theorem aux_lem_13153 [DecidableEq ((κ ⊕ κ') × D)] (A : (auxDef_11831 ω T).Sub κ) (B : (auxDef_11831 ω T).Sub κ') :
    linearMapDef_59 ω T (κ ⊕ κ') (A.aux_sym_6126 B) =
      ((linearMapDef_59 ω T κ A).aux_sym_6126 (linearMapDef_59 ω T κ' B)).map (matrixDef_300 (Equiv.sumProdDistrib κ κ' D).symm) :=
  Subtype.ext (linear_map_of_submodule_lem_3 ω T.W A.1 B.1)

theorem aux_iff_lem_759 [DecidableEq κ] (S : T.Sub (κ × D)) : S ∈ Set.range (linearMapDef_59 ω T κ) ↔ auxDef_13445 T ω S := by
  constructor
  · rintro ⟨A, rfl⟩ a y hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨a • x, A.2.2 a x hx, matrix_eq_lem_146 ω T.W a x⟩
  · intro hS
    have hA : (S.1.map ((aux_decl_679 ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → AuxNs165 ω T.W))).map
        (aux_decl_679 ω T.W κ : (κ → AuxNs165 ω T.W) →ₗ[ℤ] (κ × D → T.W)) = S.1 := by
      ext y
      rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply]
    refine ⟨⟨S.1.map ((aux_decl_679 ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → AuxNs165 ω T.W)), ⟨?_, fun a x hx => ?_⟩⟩,
      Subtype.ext hA⟩
    · have h2 := S.2
      rw [← hA] at h2
      exact h2
    · obtain ⟨y, hy, rfl⟩ :=
        (Submodule.mem_map (f := ((aux_decl_679 ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → AuxNs165 ω T.W)))).mp hx
      refine (Submodule.mem_map (f := ((aux_decl_679 ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → AuxNs165 ω T.W)))).mpr
        ⟨aux_sym_47 T.W (aux_decl_305 ω (a • (1 : Matrix κ κ O))) y, hS a (Submodule.mem_map_of_mem hy), ?_⟩
      apply (aux_decl_679 ω T.W κ).injective
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, matrix_eq_lem_146, LinearEquiv.apply_symm_apply]

end aux_sym_9833.Field
