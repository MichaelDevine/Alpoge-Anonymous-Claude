module
public import Proofs.Matrix.MatrixLinearMapFinset

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249

attribute [local instance 2000] Pi.Function.module AuxStruct26.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem matrix_linear_map_of_submodule_lem_2 (t : Matrix κ' κ ℤ) (A : Submodule ℤ (κ → AuxNs165 ω W)) :
    (A.map (aux_sym_47 (AuxNs165 ω W) t)).map (aux_decl_679 ω W κ' : (κ' → AuxNs165 ω W) →ₗ[ℤ] (κ' × D → W)) =
      (A.map (aux_decl_679 ω W κ : (κ → AuxNs165 ω W) →ₗ[ℤ] (κ × D → W))).map
        (aux_sym_47 W (aux_decl_305 ω (toAuxStruct4 t : Matrix κ' κ O))) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, ← matrix_eq_lem_124,
    eq_of_matrix_lem_180]

theorem matrix_linear_map_of_submodule_lem (t : Matrix κ' κ ℤ) (B : Submodule ℤ (κ' → AuxNs165 ω W)) :
    (B.comap (aux_sym_47 (AuxNs165 ω W) t)).map (aux_decl_679 ω W κ : (κ → AuxNs165 ω W) →ₗ[ℤ] (κ × D → W)) =
      (B.map (aux_decl_679 ω W κ' : (κ' → AuxNs165 ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (aux_sym_47 W (aux_decl_305 ω (toAuxStruct4 t : Matrix κ' κ O))) := by
  ext y
  have h : (aux_decl_679 ω W κ').symm (aux_sym_47 W (aux_decl_305 ω (toAuxStruct4 t : Matrix κ' κ O)) y) =
      aux_sym_47 (AuxNs165 ω W) t ((aux_decl_679 ω W κ).symm y) := by
    apply (aux_decl_679 ω W κ').injective
    rw [LinearEquiv.apply_symm_apply, ← matrix_eq_lem_124, eq_of_matrix_lem_180, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, h]

theorem linear_map_of_matrix_submodule_lem (t : Matrix κ' κ O) (S : Submodule O (κ → AuxNs165 ω W)) :
    ((S.map (aux_sym_47 (AuxNs165 ω W) t)).restrictScalars ℤ).map (aux_decl_679 ω W κ' : (κ' → AuxNs165 ω W) →ₗ[ℤ] (κ' × D → W)) =
      ((S.restrictScalars ℤ).map (aux_decl_679 ω W κ : (κ → AuxNs165 ω W) →ₗ[ℤ] (κ × D → W))).map (aux_sym_47 W (aux_decl_305 ω t)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [Submodule.restrictScalars_mem] at hz
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨aux_decl_679 ω W κ x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩, (eq_of_matrix_lem_180 ω W t x).symm⟩
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    refine Submodule.mem_map.mpr ⟨aux_sym_47 (AuxNs165 ω W) t x, ?_, eq_of_matrix_lem_180 ω W t x⟩
    rw [Submodule.restrictScalars_mem]
    exact Submodule.mem_map_of_mem hx

theorem linear_map_comap_of_matrix_lem (t : Matrix κ' κ O) (S : Submodule O (κ' → AuxNs165 ω W)) :
    ((S.comap (aux_sym_47 (AuxNs165 ω W) t)).restrictScalars ℤ).map (aux_decl_679 ω W κ : (κ → AuxNs165 ω W) →ₗ[ℤ] (κ × D → W)) =
      ((S.restrictScalars ℤ).map (aux_decl_679 ω W κ' : (κ' → AuxNs165 ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (aux_sym_47 W (aux_decl_305 ω t)) := by
  ext y
  have h : (aux_decl_679 ω W κ').symm (aux_sym_47 W (aux_decl_305 ω t) y) = aux_sym_47 (AuxNs165 ω W) t ((aux_decl_679 ω W κ).symm y) := by
    apply (aux_decl_679 ω W κ').injective
    rw [LinearEquiv.apply_symm_apply, eq_of_matrix_lem_180, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.restrictScalars_mem, h]

theorem aux_eq_lem_2598 [DecidableEq ((κ ⊕ κ') × D)] (y : (κ × D) ⊕ (κ' × D) → W) :
    aux_sym_47 W (matrixDef_300 (Equiv.sumProdDistrib κ κ' D).symm) y = y ∘ Equiv.sumProdDistrib κ κ' D := by
  funext b
  rw [aux_sym_9294, Function.comp_apply, Fintype.sum_eq_single (Equiv.sumProdDistrib κ κ' D b)]
  · rw [matrixDef_300, if_pos (Equiv.symm_apply_apply _ _)]
    exact (‹Module ℤ W›).one_smul _
  · intro a ha
    rw [matrixDef_300, if_neg]
    · exact (‹Module ℤ W›).zero_smul _
    intro h
    exact ha (by rw [← h, Equiv.apply_symm_apply])

theorem linear_map_of_submodule_lem_3 [DecidableEq ((κ ⊕ κ') × D)] (A : Submodule ℤ (κ → AuxNs165 ω W))
    (B : Submodule ℤ (κ' → AuxNs165 ω W)) :
    (aux_sym_4249.aux_sym_6126 A B).map (aux_decl_679 ω W (κ ⊕ κ') : (κ ⊕ κ' → AuxNs165 ω W) →ₗ[ℤ] ((κ ⊕ κ') × D → W)) =
      (aux_sym_4249.aux_sym_6126 (A.map (aux_decl_679 ω W κ : (κ → AuxNs165 ω W) →ₗ[ℤ] (κ × D → W)))
        (B.map (aux_decl_679 ω W κ' : (κ' → AuxNs165 ω W) →ₗ[ℤ] (κ' × D → W)))).map
          (aux_sym_47 W (matrixDef_300 (Equiv.sumProdDistrib κ κ' D).symm)) := by
  ext y
  constructor
  · intro hy
    rw [Submodule.mem_map_equiv] at hy
    refine Submodule.mem_map.mpr ⟨y ∘ (Equiv.sumProdDistrib κ κ' D).symm, ?_, ?_⟩
    · simp only [aux_sym_4249.aux_sym_6126, Submodule.mem_inf, Submodule.mem_comap, LinearMap.funLeft_apply,
        Submodule.mem_map_equiv] at hy ⊢
      exact hy
    · rw [aux_eq_lem_2598]
      funext b
      simp
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [aux_eq_lem_2598, Submodule.mem_map_equiv]
    simp only [aux_sym_4249.aux_sym_6126, Submodule.mem_inf, Submodule.mem_comap, LinearMap.funLeft_apply,
      Submodule.mem_map_equiv] at hz ⊢
    exact hz

end aux_sym_9833.Field
