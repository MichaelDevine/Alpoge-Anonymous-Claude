module
public import Proofs.Galois.GaloisNumberFieldMatrix39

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

def matrixAlgHomDef_4 (W : Type) [AddCommGroup W] [Module ℚ W] : Matrix D D ℚ →ₐ[ℚ] Module.End ℚ (D → W) where
  toFun t := aux_sym_47 W t
  map_one' := aux_eq_lem_2299
  map_mul' s t := aux_eq_lem_2185 s t
  map_zero' := matrix_eq_zero_lem_16
  map_add' s t := eq_of_matrix_lem_489 s t
  commutes' r := by
    show aux_sym_47 W (algebraMap ℚ (Matrix D D ℚ) r) = algebraMap ℚ (Module.End ℚ (D → W)) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, eq_of_matrix_lem_88, aux_eq_lem_2299]
    rfl

def auxDef_7069 (_b : Module.Basis D ℚ L) (W : Type) : Type := D → W

variable (W : Type) [AddCommGroup W] [Module ℚ W]

instance : AddCommGroup (auxDef_7069 b W) := inferInstanceAs (AddCommGroup (D → W))

instance : Module ℚ (auxDef_7069 b W) := inferInstanceAs (Module ℚ (D → W))

def ringHomDef_33 : L →+* Module.End ℚ (auxDef_7069 b W) :=
  ((matrixAlgHomDef_4 (D := D) W).comp (Algebra.leftMulMatrix b)).toRingHom

instance : Module L (auxDef_7069 b W) := Module.compHom (auxDef_7069 b W) (ringHomDef_33 b W)

variable {W}

theorem aux_eq_lem_22 (a : L) (y : auxDef_7069 b W) :
    a • y = (aux_sym_47 W (Algebra.leftMulMatrix b a) (y : D → W) : D → W) := rfl

instance : IsScalarTower ℚ L (auxDef_7069 b W) where
  smul_assoc q a y := by
    show aux_sym_47 W (Algebra.leftMulMatrix b (q • a)) (y : D → W) = q • aux_sym_47 W (Algebra.leftMulMatrix b a) y
    rw [map_smul]
    exact aux_eq_lem_12521 (W := W) q _ (y : D → W)

variable (W) in
def aux_decl_191 (κ : Type) : (κ → auxDef_7069 b W) ≃ₗ[ℚ] (κ × D → W) where
  toFun x p := (x p.1 : D → W) p.2
  invFun y k := (fun c => y (k, c) : D → W)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem aux_eq_lem_14266 {κ : Type} (x : κ → auxDef_7069 b W) (k : κ) (c : D) :
    aux_decl_191 b W κ x (k, c) = (x k : D → W) c := rfl

theorem sum_eq_of_finset_lem_59 {ι : Type} (s : Finset ι) (f : ι → auxDef_7069 b W) (c : D) :
    ((∑ i ∈ s, f i : auxDef_7069 b W) : D → W) c = ∑ i ∈ s, (f i : D → W) c :=
  Finset.sum_apply c s f

theorem eq_of_matrix_lem_454 {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (x : κ → auxDef_7069 b W) :
    aux_decl_191 b W κ' (aux_sym_47 (auxDef_7069 b W) t x) = aux_sym_47 W (aux_decl_305 b t) (aux_decl_191 b W κ x) := by
  funext p
  obtain ⟨k, c⟩ := p
  rw [aux_eq_lem_14266, aux_sym_9294, aux_sym_9294, Fintype.sum_prod_type, sum_eq_of_finset_lem_59]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (∑ c', Algebra.leftMulMatrix b (t k i) c c' • (x i : D → W) c') = _
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem matrix_eq_lem_110 {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (x : κ → auxDef_7069 b W) :
    aux_sym_47 (auxDef_7069 b W) (a • (1 : Matrix κ κ L)) x = a • x := by
  rw [aux_eq_lem_12521, aux_sym_324]

def submoduleDef_72 {κ : Type} (S : Submodule L (κ → auxDef_7069 b W)) : Submodule ℚ (κ × D → W) :=
  (S.restrictScalars ℚ).map (aux_decl_191 b W κ : (κ → auxDef_7069 b W) →ₗ[ℚ] (κ × D → W))

theorem iff_of_submodule_lem_5 {κ : Type} {S : Submodule L (κ → auxDef_7069 b W)} {y : κ × D → W} :
    y ∈ submoduleDef_72 b S ↔ (aux_decl_191 b W κ).symm y ∈ S := by
  rw [submoduleDef_72, Submodule.mem_map_equiv, Submodule.restrictScalars_mem]

theorem iff_of_submodule_lem_8 {κ : Type} {S T : Submodule L (κ → auxDef_7069 b W)} :
    submoduleDef_72 b S ≤ submoduleDef_72 b T ↔ S ≤ T := by
  constructor
  · intro h x hx
    have hy : aux_decl_191 b W κ x ∈ submoduleDef_72 b S := by
      rw [iff_of_submodule_lem_5, LinearEquiv.symm_apply_apply]; exact hx
    have := h hy
    rwa [iff_of_submodule_lem_5, LinearEquiv.symm_apply_apply] at this
  · intro h y hy
    rw [iff_of_submodule_lem_5] at hy ⊢
    exact h hy

theorem eq_of_submodule_lem_31 {κ : Type} (S T : Submodule L (κ → auxDef_7069 b W)) :
    submoduleDef_72 b (S ⊓ T) = submoduleDef_72 b S ⊓ submoduleDef_72 b T := by
  ext y
  simp only [Submodule.mem_inf, iff_of_submodule_lem_5]

theorem eq_of_submodule_lem_42 {κ : Type} (S T : Submodule L (κ → auxDef_7069 b W)) :
    submoduleDef_72 b (S ⊔ T) = submoduleDef_72 b S ⊔ submoduleDef_72 b T := by
  have h : (S ⊔ T).restrictScalars ℚ = S.restrictScalars ℚ ⊔ T.restrictScalars ℚ :=
    map_sup (Submodule.restrictScalarsLatticeHom ℚ L (κ → auxDef_7069 b W)) S T
  rw [submoduleDef_72, submoduleDef_72, submoduleDef_72, h, Submodule.map_sup]

theorem submodule_eq_lem_42 {κ : Type} : submoduleDef_72 b (⊥ : Submodule L (κ → auxDef_7069 b W)) = ⊥ := by
  ext y
  rw [iff_of_submodule_lem_5, Submodule.mem_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]

theorem submodule_eq_lem_45 {κ : Type} : submoduleDef_72 b (⊤ : Submodule L (κ → auxDef_7069 b W)) = ⊤ := by
  ext y
  simp only [iff_of_submodule_lem_5, Submodule.mem_top]

theorem of_matrix_submodule_lem_14 {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (S : Submodule L (κ → auxDef_7069 b W)) :
    submoduleDef_72 b (S.map (aux_sym_47 (auxDef_7069 b W) t)) = (submoduleDef_72 b S).map (aux_sym_47 W (aux_decl_305 b t)) := by
  ext y
  rw [iff_of_submodule_lem_5, Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨aux_decl_191 b W κ x, ?_, ?_⟩
    · rw [iff_of_submodule_lem_5, LinearEquiv.symm_apply_apply]; exact hx
    · rw [← eq_of_matrix_lem_454, hxy, LinearEquiv.apply_symm_apply]
  · rintro ⟨z, hz, hzy⟩
    rw [iff_of_submodule_lem_5] at hz
    refine ⟨(aux_decl_191 b W κ).symm z, hz, ?_⟩
    rw [← hzy, LinearEquiv.eq_symm_apply, eq_of_matrix_lem_454, LinearEquiv.apply_symm_apply]

theorem comap_of_matrix_submodule_lem {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (S : Submodule L (κ' → auxDef_7069 b W)) :
    submoduleDef_72 b (S.comap (aux_sym_47 (auxDef_7069 b W) t)) = (submoduleDef_72 b S).comap (aux_sym_47 W (aux_decl_305 b t)) := by
  ext y
  rw [iff_of_submodule_lem_5, Submodule.mem_comap, Submodule.mem_comap, iff_of_submodule_lem_5]
  have h : (aux_decl_191 b W κ').symm (aux_sym_47 W (aux_decl_305 b t) y) = aux_sym_47 (auxDef_7069 b W) t ((aux_decl_191 b W κ).symm y) := by
    rw [LinearEquiv.symm_apply_eq, eq_of_matrix_lem_454, LinearEquiv.apply_symm_apply]
  rw [h]

def matrixSubmoduleDef_8 {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (aux_sym_47 W (aux_decl_305 b (a • (1 : Matrix κ κ L)))) ≤ S) : Submodule L (κ → auxDef_7069 b W) where
  carrier := {x | aux_decl_191 b W κ x ∈ S}
  add_mem' := by
    intro x y hx hy
    show aux_decl_191 b W κ (x + y) ∈ S
    rw [map_add]; exact S.add_mem hx hy
  zero_mem' := by
    show aux_decl_191 b W κ 0 ∈ S
    rw [map_zero]; exact S.zero_mem
  smul_mem' := by
    intro a x hx
    show aux_decl_191 b W κ (a • x) ∈ S
    rw [← matrix_eq_lem_110, eq_of_matrix_lem_454]
    exact h a (Submodule.mem_map_of_mem hx)

theorem eq_of_matrix_submodule_lem {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (aux_sym_47 W (aux_decl_305 b (a • (1 : Matrix κ κ L)))) ≤ S) : submoduleDef_72 b (matrixSubmoduleDef_8 b S h) = S := by
  ext y
  rw [iff_of_submodule_lem_5]
  show aux_decl_191 b W κ ((aux_decl_191 b W κ).symm y) ∈ S ↔ y ∈ S
  rw [LinearEquiv.apply_symm_apply]

end AuxNs3450

end aux_sym_9833.Field
