module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs50

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace MatrixLinearNs1390


variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

def matrixDef_568 (W : Type) [AddCommGroup W] [Module ℚ W] : Matrix D D ℚ →ₐ[ℚ] Module.End ℚ (D → W) where
  toFun t := arithmeticAction W t
  map_one' := polynomial_rings_mem_lem_82
  map_mul' s t := polynomial_rings_eq_lem_878 s t
  map_zero' := matrix_eq_zero_lem_194
  map_add' s t := matrix_eq_lem_1630 s t
  commutes' r := by
    show arithmeticAction W (algebraMap ℚ (Matrix D D ℚ) r) = algebraMap ℚ (Module.End ℚ (D → W)) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, matrix_eq_zero_lem_30, polynomial_rings_mem_lem_82]
    rfl

def IsMvpolyPolyLogHeightExistsPred22 (_b : Module.Basis D ℚ L) (W : Type) : Type := D → W

variable (W : Type) [AddCommGroup W] [Module ℚ W]

instance : AddCommGroup (IsMvpolyPolyLogHeightExistsPred22 b W) := inferInstanceAs (AddCommGroup (D → W))

instance : Module ℚ (IsMvpolyPolyLogHeightExistsPred22 b W) := inferInstanceAs (Module ℚ (D → W))

def matrixLinearDef_368 : L →+* Module.End ℚ (IsMvpolyPolyLogHeightExistsPred22 b W) :=
  ((matrixDef_568 (D := D) W).comp (Algebra.leftMulMatrix b)).toRingHom

instance : Module L (IsMvpolyPolyLogHeightExistsPred22 b W) := Module.compHom (IsMvpolyPolyLogHeightExistsPred22 b W) (matrixLinearDef_368 b W)

variable {W}

theorem convex_measure_eq_lem_14 (a : L) (y : IsMvpolyPolyLogHeightExistsPred22 b W) :
    a • y = (arithmeticAction W (Algebra.leftMulMatrix b a) (y : D → W) : D → W) := rfl

instance : IsScalarTower ℚ L (IsMvpolyPolyLogHeightExistsPred22 b W) where
  smul_assoc q a y := by
    show arithmeticAction W (Algebra.leftMulMatrix b (q • a)) (y : D → W) = q • arithmeticAction W (Algebra.leftMulMatrix b a) y
    rw [map_smul]
    exact convex_measure_eq_lem_5700 (W := W) q _ (y : D → W)

variable (W) in
def matrixMatrixDef_8 (κ : Type) : (κ → IsMvpolyPolyLogHeightExistsPred22 b W) ≃ₗ[ℚ] (κ × D → W) where
  toFun x p := (x p.1 : D → W) p.2
  invFun y k := (fun c => y (k, c) : D → W)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem matrix_linear_eq_lem_12062 {κ : Type} (x : κ → IsMvpolyPolyLogHeightExistsPred22 b W) (k : κ) (c : D) :
    matrixMatrixDef_8 b W κ x (k, c) = (x k : D → W) c := rfl

theorem sum_mem_lem_758 {ι : Type} (s : Finset ι) (f : ι → IsMvpolyPolyLogHeightExistsPred22 b W) (c : D) :
    ((∑ i ∈ s, f i : IsMvpolyPolyLogHeightExistsPred22 b W) : D → W) c = ∑ i ∈ s, (f i : D → W) c :=
  Finset.sum_apply c s f

theorem matrix_linear_eq_of_matrix_lem_700 {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (x : κ → IsMvpolyPolyLogHeightExistsPred22 b W) :
    matrixMatrixDef_8 b W κ' (arithmeticAction (IsMvpolyPolyLogHeightExistsPred22 b W) t x) = arithmeticAction W (matrixDef_8 b t) (matrixMatrixDef_8 b W κ x) := by
  funext p
  obtain ⟨k, c⟩ := p
  rw [matrix_linear_eq_lem_12062, matrix_sum_iff_lem_12, matrix_sum_iff_lem_12, Fintype.sum_prod_type, sum_mem_lem_758]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (∑ c', Algebra.leftMulMatrix b (t k i) c c' • (x i : D → W) c') = _
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem matrix_eq_lem_974 {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (x : κ → IsMvpolyPolyLogHeightExistsPred22 b W) :
    arithmeticAction (IsMvpolyPolyLogHeightExistsPred22 b W) (a • (1 : Matrix κ κ L)) x = a • x := by
  rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]

def IsSubmoduleSubmoduleIffPred2 {κ : Type} (S : Submodule L (κ → IsMvpolyPolyLogHeightExistsPred22 b W)) : Submodule ℚ (κ × D → W) :=
  (S.restrictScalars ℚ).map (matrixMatrixDef_8 b W κ : (κ → IsMvpolyPolyLogHeightExistsPred22 b W) →ₗ[ℚ] (κ × D → W))

theorem matrix_linear_iff_of_submodule_lem_8 {κ : Type} {S : Submodule L (κ → IsMvpolyPolyLogHeightExistsPred22 b W)} {y : κ × D → W} :
    y ∈ IsSubmoduleSubmoduleIffPred2 b S ↔ (matrixMatrixDef_8 b W κ).symm y ∈ S := by
  rw [IsSubmoduleSubmoduleIffPred2, Submodule.mem_map_equiv, Submodule.restrictScalars_mem]

theorem submodule_iff_lem_88 {κ : Type} {S T : Submodule L (κ → IsMvpolyPolyLogHeightExistsPred22 b W)} :
    IsSubmoduleSubmoduleIffPred2 b S ≤ IsSubmoduleSubmoduleIffPred2 b T ↔ S ≤ T := by
  constructor
  · intro h x hx
    have hy : matrixMatrixDef_8 b W κ x ∈ IsSubmoduleSubmoduleIffPred2 b S := by
      rw [matrix_linear_iff_of_submodule_lem_8, LinearEquiv.symm_apply_apply]; exact hx
    have := h hy
    rwa [matrix_linear_iff_of_submodule_lem_8, LinearEquiv.symm_apply_apply] at this
  · intro h y hy
    rw [matrix_linear_iff_of_submodule_lem_8] at hy ⊢
    exact h hy

theorem matrix_linear_eq_of_submodule_lem_58 {κ : Type} (S T : Submodule L (κ → IsMvpolyPolyLogHeightExistsPred22 b W)) :
    IsSubmoduleSubmoduleIffPred2 b (S ⊓ T) = IsSubmoduleSubmoduleIffPred2 b S ⊓ IsSubmoduleSubmoduleIffPred2 b T := by
  ext y
  simp only [Submodule.mem_inf, matrix_linear_iff_of_submodule_lem_8]

theorem matrix_linear_eq_of_submodule_lem_102 {κ : Type} (S T : Submodule L (κ → IsMvpolyPolyLogHeightExistsPred22 b W)) :
    IsSubmoduleSubmoduleIffPred2 b (S ⊔ T) = IsSubmoduleSubmoduleIffPred2 b S ⊔ IsSubmoduleSubmoduleIffPred2 b T := by
  have h : (S ⊔ T).restrictScalars ℚ = S.restrictScalars ℚ ⊔ T.restrictScalars ℚ :=
    map_sup (Submodule.restrictScalarsLatticeHom ℚ L (κ → IsMvpolyPolyLogHeightExistsPred22 b W)) S T
  rw [IsSubmoduleSubmoduleIffPred2, IsSubmoduleSubmoduleIffPred2, IsSubmoduleSubmoduleIffPred2, h, Submodule.map_sup]

theorem submodule_eq_lem_308 {κ : Type} : IsSubmoduleSubmoduleIffPred2 b (⊥ : Submodule L (κ → IsMvpolyPolyLogHeightExistsPred22 b W)) = ⊥ := by
  ext y
  rw [matrix_linear_iff_of_submodule_lem_8, Submodule.mem_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]

theorem submodule_eq_lem_328 {κ : Type} : IsSubmoduleSubmoduleIffPred2 b (⊤ : Submodule L (κ → IsMvpolyPolyLogHeightExistsPred22 b W)) = ⊤ := by
  ext y
  simp only [matrix_linear_iff_of_submodule_lem_8, Submodule.mem_top]

theorem matrix_linear_eq_of_submodule_matrix_lem_32 {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (S : Submodule L (κ → IsMvpolyPolyLogHeightExistsPred22 b W)) :
    IsSubmoduleSubmoduleIffPred2 b (S.map (arithmeticAction (IsMvpolyPolyLogHeightExistsPred22 b W) t)) = (IsSubmoduleSubmoduleIffPred2 b S).map (arithmeticAction W (matrixDef_8 b t)) := by
  ext y
  rw [matrix_linear_iff_of_submodule_lem_8, Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨matrixMatrixDef_8 b W κ x, ?_, ?_⟩
    · rw [matrix_linear_iff_of_submodule_lem_8, LinearEquiv.symm_apply_apply]; exact hx
    · rw [← matrix_linear_eq_of_matrix_lem_700, hxy, LinearEquiv.apply_symm_apply]
  · rintro ⟨z, hz, hzy⟩
    rw [matrix_linear_iff_of_submodule_lem_8] at hz
    refine ⟨(matrixMatrixDef_8 b W κ).symm z, hz, ?_⟩
    rw [← hzy, LinearEquiv.eq_symm_apply, matrix_linear_eq_of_matrix_lem_700, LinearEquiv.apply_symm_apply]

theorem matrix_linear_eq_of_submodule_matrix_lem_28 {κ κ' : Type} [Fintype κ] (t : Matrix κ' κ L) (S : Submodule L (κ' → IsMvpolyPolyLogHeightExistsPred22 b W)) :
    IsSubmoduleSubmoduleIffPred2 b (S.comap (arithmeticAction (IsMvpolyPolyLogHeightExistsPred22 b W) t)) = (IsSubmoduleSubmoduleIffPred2 b S).comap (arithmeticAction W (matrixDef_8 b t)) := by
  ext y
  rw [matrix_linear_iff_of_submodule_lem_8, Submodule.mem_comap, Submodule.mem_comap, matrix_linear_iff_of_submodule_lem_8]
  have h : (matrixMatrixDef_8 b W κ').symm (arithmeticAction W (matrixDef_8 b t) y) = arithmeticAction (IsMvpolyPolyLogHeightExistsPred22 b W) t ((matrixMatrixDef_8 b W κ).symm y) := by
    rw [LinearEquiv.symm_apply_eq, matrix_linear_eq_of_matrix_lem_700, LinearEquiv.apply_symm_apply]
  rw [h]

def submoduleSubmoduleMatrixDef {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (arithmeticAction W (matrixDef_8 b (a • (1 : Matrix κ κ L)))) ≤ S) : Submodule L (κ → IsMvpolyPolyLogHeightExistsPred22 b W) where
  carrier := {x | matrixMatrixDef_8 b W κ x ∈ S}
  add_mem' := by
    intro x y hx hy
    show matrixMatrixDef_8 b W κ (x + y) ∈ S
    rw [map_add]; exact S.add_mem hx hy
  zero_mem' := by
    show matrixMatrixDef_8 b W κ 0 ∈ S
    rw [map_zero]; exact S.zero_mem
  smul_mem' := by
    intro a x hx
    show matrixMatrixDef_8 b W κ (a • x) ∈ S
    rw [← matrix_eq_lem_974, matrix_linear_eq_of_matrix_lem_700]
    exact h a (Submodule.mem_map_of_mem hx)

theorem matrix_linear_eq_of_submodule_matrix_lem_2 {κ : Type} [Fintype κ] [DecidableEq κ] (S : Submodule ℚ (κ × D → W))
    (h : ∀ a : L, S.map (arithmeticAction W (matrixDef_8 b (a • (1 : Matrix κ κ L)))) ≤ S) : IsSubmoduleSubmoduleIffPred2 b (submoduleSubmoduleMatrixDef b S h) = S := by
  ext y
  rw [matrix_linear_iff_of_submodule_lem_8]
  show matrixMatrixDef_8 b W κ ((matrixMatrixDef_8 b W κ).symm y) ∈ S ↔ y ∈ S
  rw [LinearEquiv.apply_symm_apply]

end MatrixLinearNs1390

end AnalyticZeroFree.Field
