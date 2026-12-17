module
public import Proofs.NumberField.NumberFieldMatrixSubmodule10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

namespace AuxNs3450

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable {W : Type} [AddCommGroup W] [Module ℚ W]

variable (A : aux_sym_279)

def aux_sym_205 (κ : Type) : Set (Submodule L (κ → auxDef_7069 b A.M.W)) := {S | submoduleDef_72 b S ∈ A.M.D (κ × D)}

theorem aux_lem_25469 : MatrixSubmoduleComapStruct L (auxDef_7069 b A.M.W) (aux_sym_205 b A) where
  bot_mem κ _ := by
    show submoduleDef_72 b ⊥ ∈ A.M.D (κ × D)
    rw [submodule_eq_lem_42]; exact A.M.bot_mem _
  inf_mem := by
    intro κ _ S T hS hT
    show submoduleDef_72 b (S ⊓ T) ∈ A.M.D (κ × D)
    rw [eq_of_submodule_lem_31]; exact A.M.inf_mem hS hT
  sup_mem := by
    intro κ _ S T hS hT
    show submoduleDef_72 b (S ⊔ T) ∈ A.M.D (κ × D)
    rw [eq_of_submodule_lem_42]; exact A.M.sup_mem hS hT
  map_mem := by
    intro κ κ' _ _ t S hS
    show submoduleDef_72 b (S.map (aux_sym_47 (auxDef_7069 b A.M.W) t)) ∈ A.M.D (κ' × D)
    rw [of_matrix_submodule_lem_14]; exact A.M.map_mem _ hS
  aux_sym_6550 := by
    intro κ κ' _ _ t S hS
    show submoduleDef_72 b (S.comap (aux_sym_47 (auxDef_7069 b A.M.W) t)) ∈ A.M.D (κ × D)
    rw [comap_of_matrix_submodule_lem]; exact A.M.aux_sym_6550 _ hS

def auxDef_2523 : AuxStruct26.{0} L := AuxStruct26.aux_decl_157 (auxDef_7069 b A.M.W) (aux_sym_205 b A) (aux_lem_25469 b A)

def auxDef_18 {κ : Type} (S : (auxDef_2523 b A).Sub κ) : A.M.Sub (κ × D) := ⟨submoduleDef_72 b S.1, S.2⟩

variable {b A}

theorem aux_iff_lem_115 {κ : Type} [Fintype κ] {S T : (auxDef_2523 b A).Sub κ} : auxDef_18 b A S ≤ auxDef_18 b A T ↔ S ≤ T :=
  iff_of_submodule_lem_8 b

theorem aux_injective_lem_333 {κ : Type} [Fintype κ] : Function.Injective (auxDef_18 b A (κ := κ)) := fun _ _ h =>
  le_antisymm (aux_iff_lem_115.1 h.le) (aux_iff_lem_115.1 h.ge)

theorem aux_eq_lem_2692 {κ : Type} [Fintype κ] (S T : (auxDef_2523 b A).Sub κ) :
    auxDef_18 b A (S ⊓ T) = auxDef_18 b A S ⊓ auxDef_18 b A T := Subtype.ext (eq_of_submodule_lem_31 b S.1 T.1)

theorem aux_eq_lem_4478 {κ : Type} [Fintype κ] (S T : (auxDef_2523 b A).Sub κ) :
    auxDef_18 b A (S ⊔ T) = auxDef_18 b A S ⊔ auxDef_18 b A T := Subtype.ext (eq_of_submodule_lem_42 b S.1 T.1)

theorem aux_eq_lem_15410 {κ : Type} [Fintype κ] : auxDef_18 b A (⊥ : (auxDef_2523 b A).Sub κ) = ⊥ :=
  Subtype.ext (submodule_eq_lem_42 b)

theorem aux_eq_lem_4443 {κ : Type} [Fintype κ] : auxDef_18 b A (⊤ : (auxDef_2523 b A).Sub κ) = ⊤ :=
  Subtype.ext (submodule_eq_lem_45 b)

theorem eq_of_matrix_lem_148 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (auxDef_2523 b A).Sub κ) :
    auxDef_18 b A (S.map t) = (auxDef_18 b A S).map (aux_decl_305 b t) := Subtype.ext (of_matrix_submodule_lem_14 b t S.1)

theorem eq_of_matrix_lem_808 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (auxDef_2523 b A).Sub κ') :
    auxDef_18 b A (S.aux_sym_254 t) = (auxDef_18 b A S).aux_sym_254 (aux_decl_305 b t) := Subtype.ext (comap_of_matrix_submodule_lem b t S.1)

theorem matrix_le_of_submodule_lem_2 {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (S : Submodule L (κ → auxDef_7069 b W)) :
    S.map (aux_sym_47 (auxDef_7069 b W) (a • (1 : Matrix κ κ L))) ≤ S := by
  rintro y ⟨x, hx, rfl⟩
  rw [matrix_eq_lem_110]
  exact S.smul_mem a hx

theorem matrix_le_lem_53 {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (S : (auxDef_2523 b A).Sub κ) :
    S.map (a • (1 : Matrix κ κ L)) ≤ S :=
  matrix_le_of_submodule_lem_2 a S.1

theorem aux_lem_9278 {κ : Type} [Fintype κ] [DecidableEq κ] (S : (auxDef_2523 b A).Sub κ) :
    AuxNs99 b A (auxDef_18 b A S) := fun a => by
  rw [← eq_of_matrix_lem_148]
  exact aux_iff_lem_115.2 (matrix_le_lem_53 a S)

theorem matrix_submodule_le_lem {κ : Type} [Fintype κ] [DecidableEq κ] {S : A.M.Sub (κ × D)} (h : AuxNs99 b A S) (a : L) :
    (S.1 : Submodule ℚ (κ × D → A.M.W)).map (aux_sym_47 A.M.W (aux_decl_305 b (a • (1 : Matrix κ κ L)))) ≤ S.1 :=
  h a

def submoduleDef_117 {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : AuxNs99 b A S) :
    (auxDef_2523 b A).Sub κ :=
  ⟨matrixSubmoduleDef_8 b (S.1 : Submodule ℚ (κ × D → A.M.W)) (matrix_submodule_le_lem h),
    (congrArg (· ∈ A.M.D (κ × D)) (eq_of_matrix_submodule_lem b (S.1 : Submodule ℚ (κ × D → A.M.W)) (matrix_submodule_le_lem h))).mpr
      S.2⟩

theorem aux_eq_lem_16073 {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : AuxNs99 b A S) :
    auxDef_18 b A (submoduleDef_117 S h) = S :=
  Subtype.ext (eq_of_matrix_submodule_lem b (S.1 : Submodule ℚ (κ × D → A.M.W)) (matrix_submodule_le_lem h))

variable (b A)

end AuxNs3450

end aux_sym_9833.Field
