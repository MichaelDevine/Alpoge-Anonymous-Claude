module
public import Proofs.Topology.TendstoNhdsFilter22

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

attribute [local instance 2000] Pi.Function.module AuxStruct26.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : aux_sym_223)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def submoduleDef_149 (κ : Type) : Set (Submodule O (κ → AuxNs165 ω T.W)) :=
  {S | S.restrictScalars ℤ ∈ submoduleLinearMapDef_4 ω T κ}

theorem linear_map_iff_of_submodule_lem_2 {S : Submodule O (κ → AuxNs165 ω T.W)} :
    S ∈ submoduleDef_149 ω T κ ↔
      (S.restrictScalars ℤ).map (aux_decl_679 ω T.W κ : (κ → AuxNs165 ω T.W) →ₗ[ℤ] (κ × D → T.W)) ∈ T.D (κ × D) :=
  ⟨fun h => h.1, fun h => ⟨h, fun a _ hx => S.smul_mem a hx⟩⟩

theorem aux_lem_32885 : MatrixSubmoduleComapStruct O (AuxNs165 ω T.W) (submoduleDef_149 ω T) where
  bot_mem ι _ := by
    change (⊥ : Submodule O (ι → AuxNs165 ω T.W)).restrictScalars ℤ ∈ submoduleLinearMapDef_4 ω T ι
    rw [Submodule.restrictScalars_bot]
    exact (aux_lem_29590 ω T).bot_mem ι
  inf_mem {ι} _ S S' hS hS' := by
    change (S ⊓ S').restrictScalars ℤ ∈ submoduleLinearMapDef_4 ω T ι
    have e : (S ⊓ S').restrictScalars ℤ = S.restrictScalars ℤ ⊓ S'.restrictScalars ℤ :=
      Submodule.ext fun _ => Iff.rfl
    rw [e]
    exact (aux_lem_29590 ω T).inf_mem hS hS'
  sup_mem {ι} _ S S' hS hS' := by
    change (S ⊔ S').restrictScalars ℤ ∈ submoduleLinearMapDef_4 ω T ι
    have e : (S ⊔ S').restrictScalars ℤ = S.restrictScalars ℤ ⊔ S'.restrictScalars ℤ := by
      ext x
      simp only [Submodule.restrictScalars_mem, Submodule.mem_sup]
    rw [e]
    exact (aux_lem_29590 ω T).sup_mem hS hS'
  map_mem t S hS := by
    rw [linear_map_iff_of_submodule_lem_2, linear_map_of_matrix_submodule_lem]
    exact T.map_mem _ ((linear_map_iff_of_submodule_lem_2 ω T).mp hS)
  aux_sym_6550 t S hS := by
    rw [linear_map_iff_of_submodule_lem_2, linear_map_comap_of_matrix_lem]
    exact T.aux_sym_6550 _ ((linear_map_iff_of_submodule_lem_2 ω T).mp hS)

def auxDef_1523 : AuxStruct26 O := AuxStruct26.aux_decl_157 (AuxNs165 ω T.W) (submoduleDef_149 ω T) (aux_lem_32885 ω T)

def submoduleDef_50 (A : (auxDef_11831 ω T).Sub κ) : Submodule O (κ → AuxNs165 ω T.W) where
  carrier := ((A.1 : Submodule ℤ (κ → (auxDef_11831 ω T).W)) : Set (κ → (auxDef_11831 ω T).W))
  add_mem' hx hy := A.1.add_mem hx hy
  zero_mem' := A.1.zero_mem
  smul_mem' a x hx := A.2.2 a x hx

def submoduleDef_95 (κ : Type) [Fintype κ] : (auxDef_1523 ω T).Sub κ ≃o (auxDef_11831 ω T).Sub κ where
  toFun S := ⟨S.1.restrictScalars ℤ, S.2⟩
  invFun A := ⟨submoduleDef_50 ω T A, by
    change (submoduleDef_50 ω T A).restrictScalars ℤ ∈ submoduleLinearMapDef_4 ω T κ
    have e : (submoduleDef_50 ω T A).restrictScalars ℤ = A.1 := Submodule.ext fun _ => Iff.rfl
    rw [e]
    exact A.2⟩
  left_inv _ := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
  right_inv _ := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
  map_rel_iff' := Iff.rfl

def ennrealNnrealDef_7 (f : ℕ) {κ : Type} [Fintype κ] (A B : (auxDef_1523 ω T).Sub κ) : ℝ≥0∞ :=
  ennrealNnrealDef_3 ω T f (submoduleDef_95 ω T κ A) (submoduleDef_95 ω T κ B)

theorem eq_of_matrix_lem_685 (t : Matrix κ' κ O) (A : (auxDef_1523 ω T).Sub κ) :
    linearMapDef_59 ω T κ' (submoduleDef_95 ω T κ' (A.map t)) = matrixDef_296 T ω t (linearMapDef_59 ω T κ (submoduleDef_95 ω T κ A)) :=
  Subtype.ext (linear_map_of_matrix_submodule_lem ω T.W t A.1)

theorem eq_of_matrix_lem_494 (t : Matrix κ' κ O) (B : (auxDef_1523 ω T).Sub κ') :
    linearMapDef_59 ω T κ (submoduleDef_95 ω T κ (B.aux_sym_254 t)) = matrixDef_54 T ω t (linearMapDef_59 ω T κ' (submoduleDef_95 ω T κ' B)) :=
  Subtype.ext (linear_map_comap_of_matrix_lem ω T.W t B.1)

theorem aux_lem_20149 (f : ℕ) : MatrixEnnrealNnrealStruct (auxDef_1523 ω T) (ennrealNnrealDef_7 ω T f) where
  aux_sym_7315 h := (aux_lem_5747 ω T f).aux_sym_7315 ((submoduleDef_95 ω T _).monotone h)
  fld_2898 A B := by
    rw [ennrealNnrealDef_7, ennrealNnrealDef_7, map_inf]
    exact (aux_lem_5747 ω T f).fld_2898 _ _
  rel_add hCB hBA := (aux_lem_5747 ω T f).rel_add ((submoduleDef_95 ω T _).monotone hCB) ((submoduleDef_95 ω T _).monotone hBA)
  rel_map t A B := by
    rw [ennrealNnrealDef_7, ennrealNnrealDef_7, ennrealNnrealDef_3, ennrealNnrealDef_3, map_sup, aux_eq_lem_928, eq_of_matrix_lem_685, eq_of_matrix_lem_494, matrixDef_296, matrixDef_54, T.rel_map]

def auxDef_5880 (f : ℕ) : AuxStruct318 O := AuxStruct318.aux_decl_157 (auxDef_1523 ω T) (ennrealNnrealDef_7 ω T f) (aux_lem_20149 ω T f)

theorem matrix_of_submodule_lem_4 (t : Matrix κ' κ ℤ) (S : Submodule O (κ → AuxNs165 ω T.W)) :
    (S.map (aux_sym_47 (AuxNs165 ω T.W) (toAuxStruct4 t : Matrix κ' κ O))).restrictScalars ℤ =
      (S.restrictScalars ℤ).map (aux_sym_47 (AuxNs165 ω T.W) t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, matrix_eq_lem_124]

theorem matrix_comap_of_submodule_lem (t : Matrix κ' κ ℤ) (S : Submodule O (κ' → AuxNs165 ω T.W)) :
    (S.comap (aux_sym_47 (AuxNs165 ω T.W) (toAuxStruct4 t : Matrix κ' κ O))).restrictScalars ℤ =
      (S.restrictScalars ℤ).comap (aux_sym_47 (AuxNs165 ω T.W) t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, matrix_eq_lem_124]

theorem eq_of_matrix_lem_745 (t : Matrix κ' κ ℤ) (A : (auxDef_1523 ω T).Sub κ) :
    submoduleDef_95 ω T κ' (A.map (toAuxStruct4 t)) = (submoduleDef_95 ω T κ A).map t :=
  Subtype.ext (matrix_of_submodule_lem_4 ω T t A.1)

theorem eq_of_matrix_lem_472 (t : Matrix κ' κ ℤ) (B : (auxDef_1523 ω T).Sub κ') :
    submoduleDef_95 ω T κ (B.aux_sym_254 (toAuxStruct4 t)) = (submoduleDef_95 ω T κ' B).aux_sym_254 t :=
  Subtype.ext (matrix_comap_of_submodule_lem ω T t B.1)

theorem aux_eq_lem_9981 (A : (auxDef_1523 ω T).Sub κ) (B : (auxDef_1523 ω T).Sub κ') :
    submoduleDef_95 ω T (κ ⊕ κ') (A.aux_sym_6126 B) = (submoduleDef_95 ω T κ A).aux_sym_6126 (submoduleDef_95 ω T κ' B) :=
  Subtype.ext (Submodule.ext fun _ => Iff.rfl)

end aux_sym_9833.Field
