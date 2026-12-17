module

public import Proofs.Measure.MeasureMatrixTendsto2
public import Proofs.General.AuxModule21

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u
variable {R : Type} [CommRing R] {ι ι' : Type}

open Classical in
def matrixDef_320 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if q.2 = p.2 then t p.1 q.1 else 0

section Module
variable {W : Type u} [AddCommGroup W] [Module R W] {κ : Type}

def submoduleLinearMapDef_11 : Submodule R (ι → κ → W) ≃o Submodule R (ι × κ → W) :=
  (Submodule.orderIsoMapComap (LinearEquiv.curry R W ι κ)).symm

theorem iff_of_submodule_lem_9 {A : Submodule R (ι → κ → W)} {x : ι × κ → W} :
    x ∈ submoduleLinearMapDef_11 A ↔ (fun i k => x (i, k)) ∈ A := Iff.rfl

variable [Fintype ι] [Fintype κ]

theorem eq_of_matrix_lem_766 (t : Matrix ι' ι R) (x : ι × κ → W) :
    (fun j k => aux_sym_47 W (matrixDef_320 κ t) x (j, k)) = aux_sym_47 (κ → W) t fun i k => x (i, k) := by
  classical
  funext j k
  simp [aux_sym_9294, matrixDef_320, Fintype.sum_prod_type, Finset.sum_apply]

theorem comap_eq_of_matrix_submodule_lem (t : Matrix ι' ι R) (B : Submodule R (ι' → κ → W)) :
    submoduleLinearMapDef_11 (B.comap (aux_sym_47 (κ → W) t)) = (submoduleLinearMapDef_11 B).comap (aux_sym_47 W (matrixDef_320 κ t)) := by
  ext x
  rw [iff_of_submodule_lem_9, Submodule.mem_comap, Submodule.mem_comap, iff_of_submodule_lem_9, eq_of_matrix_lem_766]

theorem eq_of_matrix_submodule_lem_12 (t : Matrix ι' ι R) (A : Submodule R (ι → κ → W)) :
    submoduleLinearMapDef_11 (A.map (aux_sym_47 (κ → W) t)) = (submoduleLinearMapDef_11 A).map (aux_sym_47 W (matrixDef_320 κ t)) := by
  ext y
  constructor
  · rintro ⟨x, hx, e⟩
    refine ⟨fun p => x p.1 p.2, hx, funext fun p => ?_⟩
    exact (congrFun₂ (eq_of_matrix_lem_766 t fun p => x p.1 p.2) p.1 p.2).trans (congrFun₂ e p.1 p.2)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (eq_of_matrix_lem_766 t x).symm⟩
end Module

namespace AuxStruct26
variable (M : AuxStruct26.{u} R) (κ : Type) [Fintype κ]

theorem aux_mem_lem_275 : MatrixSubmoduleComapStruct R (κ → M.W) fun ι => {A | submoduleLinearMapDef_11 A ∈ M.D (ι × κ)} where
  bot_mem ι _ := by
    rw [Set.mem_ofPred_eq, OrderIso.map_bot]; exact M.bot_mem _
  inf_mem hA hB := by
    rw [Set.mem_ofPred_eq, OrderIso.map_inf]; exact M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, OrderIso.map_sup]; exact M.sup_mem hA hB
  map_mem t _ hA := by
    rw [Set.mem_ofPred_eq, eq_of_matrix_submodule_lem_12]; exact M.map_mem _ hA
  aux_sym_6550 t _ hB := by
    rw [Set.mem_ofPred_eq, comap_eq_of_matrix_submodule_lem]; exact M.aux_sym_6550 _ hB

def aux_decl_196 : AuxStruct26.{u} R := aux_decl_157 (κ → M.W) (fun ι => {A | submoduleLinearMapDef_11 A ∈ M.D (ι × κ)}) (aux_mem_lem_275 M κ)

variable {M κ} [Fintype ι] [Fintype ι']

def flat : (M.aux_decl_196 κ).Sub ι ≃o M.Sub (ι × κ) where
  toFun A := ⟨submoduleLinearMapDef_11 (W := M.W) A.1, A.2⟩
  invFun B := ⟨(submoduleLinearMapDef_11 (W := M.W)).symm B.1, (congrArg (· ∈ M.D _) (submoduleLinearMapDef_11.apply_symm_apply B.1)).mpr B.2⟩
  left_inv A := Subtype.ext ((submoduleLinearMapDef_11 (W := M.W)).symm_apply_apply A.1)
  right_inv B := Subtype.ext ((submoduleLinearMapDef_11 (W := M.W)).apply_symm_apply B.1)
  map_rel_iff' := (submoduleLinearMapDef_11 (W := M.W)).le_iff_le

theorem aux_iff_lem_1693 {A : (M.aux_decl_196 κ).Sub ι} {x : ι × κ → M.W} : x ∈ (flat A).1 ↔ (fun i k => x (i, k)) ∈ A.1 :=
  Iff.rfl

theorem aux_iff_lem_1215 {B : M.Sub (ι × κ)} {x : ι → κ → M.W} :
    x ∈ (flat.symm B : (M.aux_decl_196 κ).Sub ι).1 ↔ (fun p : ι × κ => x p.1 p.2) ∈ B.1 := by
  rw [← flat.apply_symm_apply B, aux_iff_lem_1693, flat.symm_apply_apply]

theorem aux_lem_31348 (t : Matrix ι' ι R) (A : (M.aux_decl_196 κ).Sub ι) : flat (A.map t) = (flat A).map (matrixDef_320 κ t) :=
  Subtype.ext (eq_of_matrix_submodule_lem_12 (W := M.W) t A.1)

theorem eq_of_matrix_lem_597 (t : Matrix ι' ι R) (B : (M.aux_decl_196 κ).Sub ι') :
    flat (B.aux_sym_254 t) = (flat B).aux_sym_254 (matrixDef_320 κ t) := Subtype.ext (comap_eq_of_matrix_submodule_lem (W := M.W) t B.1)

def auxDef_6996 (κ : Type) [Fintype κ] (A : M.Sub ι) : (M.aux_decl_196 κ).Sub ι := flat.symm (Sub.aux_decl_151 fun _ : κ => A)

theorem aux_eq_lem_9799 (A : M.Sub ι) : flat (auxDef_6996 κ A) = Sub.aux_decl_151 fun _ : κ => A := flat.apply_symm_apply _

theorem aux_iff_lem_688 {A : M.Sub ι} {x : ι → κ → M.W} : x ∈ (auxDef_6996 κ A).1 ↔ ∀ k, (fun i => x i k) ∈ A.1 :=
  aux_iff_lem_1215.trans Sub.aux_sym_46

omit [Fintype κ] [Fintype ι'] in
theorem eq_of_matrix_lem_407 (t : Matrix ι' ι R) (x : ι → κ → M.W) (k : κ) :
    (fun j => aux_sym_47 (κ → M.W) t x j k) = aux_sym_47 M.W t fun i => x i k := by
  funext j
  simp [aux_sym_9294, Finset.sum_apply]

theorem eq_of_matrix_lem_455 (t : Matrix ι' ι R) (B : M.Sub ι') : auxDef_6996 κ (B.aux_sym_254 t) = (auxDef_6996 κ B).aux_sym_254 t :=
  Sub.ext fun x => aux_iff_lem_688.trans <| Iff.symm <| aux_iff_lem_688.trans <| forall_congr' fun k =>
    iff_of_eq (congrArg (· ∈ B.1) (eq_of_matrix_lem_407 t x k))

theorem eq_of_matrix_lem_802 (t : Matrix ι' ι R) (A : M.Sub ι) : auxDef_6996 κ (A.map t) = (auxDef_6996 κ A).map t := by
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun k => Sub.aux_sym_206.1 (aux_iff_lem_688.1 hy k)
    exact ⟨fun i k => x k i, aux_iff_lem_688.2 hx,
      funext fun j => funext fun k => congrFun ((eq_of_matrix_lem_407 t (fun i k => x k i) k).trans (e k)) j⟩
  · rintro ⟨x, hx, rfl⟩
    exact aux_iff_lem_688.2 fun k => ⟨_, aux_iff_lem_688.1 hx k, (eq_of_matrix_lem_407 t x k).symm⟩

def auxDef_775 (M : AuxStruct26.{u} R) (κ : Type) [Fintype κ] : M.Hom (M.aux_decl_196 κ) where
  app _ _ :=
    { toFun := auxDef_6996 κ
      map_sup' A B := by rw [auxDef_6996, Sub.aux_eq_lem_14642, OrderIso.map_sup]; rfl
      map_inf' A B := by rw [auxDef_6996, Sub.aux_eq_lem_2226, OrderIso.map_inf]; rfl
      map_top' := by rw [auxDef_6996, Sub.aux_eq_lem_347, OrderIso.map_top]
      map_bot' := by rw [auxDef_6996, Sub.aux_eq_lem_14133, OrderIso.map_bot] }
  aux_sym_2216 := eq_of_matrix_lem_802
  matrix_fld_24 := eq_of_matrix_lem_455
end AuxStruct26

namespace aux_sym_3844
variable (M : aux_sym_3844.{u} R) (κ : Type) [Fintype κ]
open AuxStruct26

theorem aux_lem_13429 : MatrixEnnrealNnrealStruct (M.toAuxStruct26.aux_decl_196 κ) fun A B => M.rel (flat A) (flat B) where
  aux_sym_7315 h := M.aux_sym_7315 (flat.monotone h)
  fld_2898 A B := by rw [OrderIso.map_inf, M.fld_2898]
  rel_add h h' := M.rel_add (flat.monotone h) (flat.monotone h')
  rel_map t A B := by rw [OrderIso.map_sup, aux_lem_31348, eq_of_matrix_lem_597, M.rel_map]

theorem aux_lem_32828 :
    AuxStruct279 (AuxStruct318.aux_decl_157 (M.toAuxStruct26.aux_decl_196 κ) (fun A B => M.rel (flat A) (flat B)) (aux_lem_13429 M κ)) where
  strict h := flat.le_iff_le.1 (M.strict h)
  complete :=
    { up A mono fin := by
        obtain ⟨B, hB⟩ := M.complete.up (fun n => flat (A n)) (flat.monotone.comp mono) fin
        exact ⟨flat.symm B, by simpa only [OrderIso.apply_symm_apply] using hB⟩
      down A anti fin := by
        obtain ⟨B, hB⟩ := M.complete.down (fun n => flat (A n)) (flat.monotone.comp_antitone anti) fin
        exact ⟨flat.symm B, by simpa only [OrderIso.apply_symm_apply] using hB⟩ }
  fin := aux_ne_lem_71 _ _

def aux_decl_196 : aux_sym_3844.{u} R :=
  aux_sym_3844.aux_decl_157 (AuxStruct318.aux_decl_157 (M.toAuxStruct26.aux_decl_196 κ) (fun A B => M.rel (flat A) (flat B)) (aux_lem_13429 M κ)) (aux_lem_32828 M κ)

variable {M κ} [Fintype ι]

theorem aux_eq_lem_1920 (A : (M.toAuxStruct26.aux_decl_196 κ).Sub ι) : aux_sym_6360 (M := M.aux_decl_196 κ) A = aux_sym_6360 (M := M) (flat A) := by
  change (M.rel (flat A) (flat ⊥)).toReal = _
  rw [OrderIso.map_bot, aux_sym_6360]
end aux_sym_3844
end aux_sym_4249
