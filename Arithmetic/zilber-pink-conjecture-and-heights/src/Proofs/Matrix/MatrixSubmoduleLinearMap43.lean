module

public import Proofs.Measure.MeasureMatrixTendsto10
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
  funext j k
  classical
  simp [aux_sym_9294, matrixDef_320, Finset.sum_apply, Fintype.sum_prod_type, ite_smul]

theorem comap_eq_of_matrix_submodule_lem (t : Matrix ι' ι R) (B : Submodule R (ι' → κ → W)) :
    submoduleLinearMapDef_11 (B.comap (aux_sym_47 (κ → W) t)) = (submoduleLinearMapDef_11 B).comap (aux_sym_47 W (matrixDef_320 κ t)) := by
  ext x
  simp only [iff_of_submodule_lem_9, Submodule.mem_comap, eq_of_matrix_lem_766]

theorem eq_of_matrix_submodule_lem_12 (t : Matrix ι' ι R) (A : Submodule R (ι → κ → W)) :
    submoduleLinearMapDef_11 (A.map (aux_sym_47 (κ → W) t)) = (submoduleLinearMapDef_11 A).map (aux_sym_47 W (matrixDef_320 κ t)) := by
  ext x
  simp only [iff_of_submodule_lem_9, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨fun p => y p.1 p.2, hy, funext fun (j, k) =>
      congrFun (congrFun ((eq_of_matrix_lem_766 t fun p => y p.1 p.2).trans hyx) j) k⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, (eq_of_matrix_lem_766 t z).symm⟩
end Module

namespace AuxStruct26
variable (M : AuxStruct26.{u} R) (κ : Type) [Fintype κ]

theorem aux_mem_lem_275 : MatrixSubmoduleComapStruct R (κ → M.W) fun ι => {A | submoduleLinearMapDef_11 A ∈ M.D (ι × κ)} where
  bot_mem ι _ := by simpa using M.bot_mem _
  inf_mem hA hB := by simpa using M.inf_mem hA hB
  sup_mem hA hB := by simpa using M.sup_mem hA hB
  map_mem t _ hA := by simpa [eq_of_matrix_submodule_lem_12] using M.map_mem _ hA
  aux_sym_6550 t _ hB := by simpa [comap_eq_of_matrix_submodule_lem] using M.aux_sym_6550 _ hB

def aux_decl_196 : AuxStruct26.{u} R := aux_decl_157 (κ → M.W) (fun ι => {A | submoduleLinearMapDef_11 A ∈ M.D (ι × κ)}) (aux_mem_lem_275 M κ)

variable {M κ} [Fintype ι] [Fintype ι']

def flat : (M.aux_decl_196 κ).Sub ι ≃o M.Sub (ι × κ) where
  toFun A := ⟨submoduleLinearMapDef_11 (W := M.W) A.1, A.2⟩
  invFun B := ⟨(submoduleLinearMapDef_11 (W := M.W)).symm B.1, 
    (congrArg (· ∈ M.D _) (submoduleLinearMapDef_11.apply_symm_apply B.1)).mpr B.2⟩
  left_inv A := Subtype.ext (submoduleLinearMapDef_11.symm_apply_apply A.1)
  right_inv B := Subtype.ext (submoduleLinearMapDef_11.apply_symm_apply B.1)
  map_rel_iff' := submoduleLinearMapDef_11.le_iff_le

theorem aux_iff_lem_1693 {A : (M.aux_decl_196 κ).Sub ι} {x : ι × κ → M.W} :
    x ∈ (flat A).1 ↔ (fun i k => x (i, k)) ∈ A.1 := Iff.rfl

theorem aux_iff_lem_1215 {B : M.Sub (ι × κ)} {x : ι → κ → M.W} :
    x ∈ (flat.symm B : (M.aux_decl_196 κ).Sub ι).1 ↔ (fun p : ι × κ => x p.1 p.2) ∈ B.1 := by
  simpa using (aux_iff_lem_1693 (A := flat.symm B) (x := fun p : ι × κ => x p.1 p.2)).symm

theorem aux_lem_31348 (t : Matrix ι' ι R) (A : (M.aux_decl_196 κ).Sub ι) :
    flat (A.map t) = (flat A).map (matrixDef_320 κ t) :=
  Subtype.ext (eq_of_matrix_submodule_lem_12 t A.1)

theorem eq_of_matrix_lem_597 (t : Matrix ι' ι R) (B : (M.aux_decl_196 κ).Sub ι') :
    flat (B.aux_sym_254 t) = (flat B).aux_sym_254 (matrixDef_320 κ t) :=
  Subtype.ext (comap_eq_of_matrix_submodule_lem t B.1)

def auxDef_6996 (κ : Type) [Fintype κ] (A : M.Sub ι) : (M.aux_decl_196 κ).Sub ι :=
  flat.symm (Sub.aux_decl_151 fun _ : κ => A)

theorem aux_eq_lem_9799 (A : M.Sub ι) : flat (auxDef_6996 κ A) = Sub.aux_decl_151 fun _ : κ => A :=
  flat.apply_symm_apply _

theorem aux_iff_lem_688 {A : M.Sub ι} {x : ι → κ → M.W} :
    x ∈ (auxDef_6996 κ A).1 ↔ ∀ k, (fun i => x i k) ∈ A.1 := by
  rw [auxDef_6996, aux_iff_lem_1215, Sub.aux_sym_46]

omit [Fintype κ] [Fintype ι'] in
theorem eq_of_matrix_lem_407 (t : Matrix ι' ι R) (x : ι → κ → M.W) (k : κ) :
    (fun j => aux_sym_47 (κ → M.W) t x j k) = aux_sym_47 M.W t fun i => x i k := by
  funext j
  simp only [aux_sym_9294, Finset.sum_apply, Pi.smul_apply]

theorem eq_of_matrix_lem_455 (t : Matrix ι' ι R) (B : M.Sub ι') :
    auxDef_6996 κ (B.aux_sym_254 t) = (auxDef_6996 κ B).aux_sym_254 t := by
  ext x
  exact aux_iff_lem_688.trans ((Sub.iff_of_matrix_lem.trans aux_iff_lem_688).trans (forall_congr' fun k =>
    (congrArg (· ∈ B.1) (eq_of_matrix_lem_407 t x k)).to_iff.trans Sub.iff_of_matrix_lem.symm)).symm

theorem eq_of_matrix_lem_802 (t : Matrix ι' ι R) (A : M.Sub ι) :
    auxDef_6996 κ (A.map t) = (auxDef_6996 κ A).map t := by
  refine Sub.ext fun x => ⟨fun h => ?_, fun h => ?_⟩
  · choose y hy hyx using fun k => Sub.aux_sym_206.mp (aux_iff_lem_688.mp h k)
    refine Sub.aux_sym_206.mpr ⟨fun i k => y k i, aux_iff_lem_688.mpr hy, ?_⟩
    exact funext fun j => funext fun k =>
      (congrFun (eq_of_matrix_lem_407 t (fun i k => y k i) k) j).trans (congrFun (hyx k) j)
  · obtain ⟨z, hz, rfl⟩ := Sub.aux_sym_206.mp h
    exact aux_iff_lem_688.mpr fun k =>
      Sub.aux_sym_206.mpr ⟨_, aux_iff_lem_688.mp hz k, (eq_of_matrix_lem_407 t z k).symm⟩

def auxDef_775 (M : AuxStruct26.{u} R) (κ : Type) [Fintype κ] : M.Hom (M.aux_decl_196 κ) where
  app _ _ :=
    { toFun := auxDef_6996 κ
      map_sup' A B := flat.injective <| by simp [aux_eq_lem_9799, Sub.aux_eq_lem_14642]
      map_inf' A B := flat.injective <| by simp [aux_eq_lem_9799, Sub.aux_eq_lem_2226]
      map_top' := flat.injective <| by simp [aux_eq_lem_9799]
      map_bot' := flat.injective <| by simp [aux_eq_lem_9799] }
  aux_sym_2216 := eq_of_matrix_lem_802
  matrix_fld_24 := eq_of_matrix_lem_455
end AuxStruct26

namespace aux_sym_3844
variable (M : aux_sym_3844.{u} R) (κ : Type) [Fintype κ]
open AuxStruct26

theorem aux_lem_13429 : MatrixEnnrealNnrealStruct (M.toAuxStruct26.aux_decl_196 κ) fun A B => M.rel (flat A) (flat B) where
  aux_sym_7315 h := M.aux_sym_7315 (flat.monotone h)
  fld_2898 A B := by simpa using M.fld_2898 (flat A) (flat B)
  rel_add hCB hBA := M.rel_add (flat.monotone hCB) (flat.monotone hBA)
  rel_map t A B := by simpa [aux_lem_31348, eq_of_matrix_lem_597] using M.rel_map (matrixDef_320 κ t) (flat A) (flat B)

theorem aux_lem_32828 :
    AuxStruct279 (AuxStruct318.aux_decl_157 (M.toAuxStruct26.aux_decl_196 κ) (fun A B => M.rel (flat A) (flat B))
      (aux_lem_13429 M κ)) where
  strict h := flat.le_iff_le.mp (M.strict h)
  complete :=
    { up := fun A hA h => by
        obtain ⟨B, h1, h2⟩ := M.complete.up (fun n => flat (A n)) (flat.monotone.comp hA) h
        rw [← flat.apply_symm_apply B] at h1 h2
        exact ⟨_, h1, h2⟩
      down := fun A hA h => by
        obtain ⟨B, h1, h2⟩ :=
          M.complete.down (fun n => flat (A n)) (flat.monotone.comp_antitone hA) h
        rw [← flat.apply_symm_apply B] at h1 h2
        exact ⟨_, h1, h2⟩ }
  fin := aux_sym_3844.aux_ne_lem_71 _ _

def aux_decl_196 : aux_sym_3844.{u} R :=
  aux_sym_3844.aux_decl_157 (AuxStruct318.aux_decl_157 (M.toAuxStruct26.aux_decl_196 κ) (fun A B => M.rel (flat A) (flat B)) (aux_lem_13429 M κ))
    (aux_lem_32828 M κ)

variable {M κ} [Fintype ι]

theorem aux_eq_lem_1920 (A : (M.toAuxStruct26.aux_decl_196 κ).Sub ι) : aux_sym_6360 (M := M.aux_decl_196 κ) A = aux_sym_6360 (M := M) (flat A) :=
  congrArg (fun B => (M.rel (flat A) B).toReal) flat.map_bot
end aux_sym_3844
end aux_sym_4249
