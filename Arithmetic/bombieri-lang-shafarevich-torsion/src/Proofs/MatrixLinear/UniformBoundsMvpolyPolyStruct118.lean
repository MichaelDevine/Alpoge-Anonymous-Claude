import Proofs.ArtinGalois.UniformBoundsCoeffStruct6
import Proofs.ArtinGalois.UniformBoundsNcardAbsLe

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set
open DynamicalSetting (ArtinGaloisStruct462)
def MvpolyPolyStruct118 : Prop := IsMatrixLinearEqPred334 fun k F L K _ _ _ _ _ _ _ _ j => CoreArithmeticNs184 k K → WittSubspaceNs64 F j → ∀ (σ ι : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] (z : σ → K) D (x : ι → K) m c g, ArtinGaloisNs k K →
  ArtinGaloisNs1316 (k := F) (j ∘ z) D → ArtinGaloisNs636 D m (fun O => ht (j ∘ x) O ^ c) g → g ∈ span F (range j)
def MvpolyPolyStruct196 : Prop := IsMatrixLinearEqPred334 fun k F L K _ _ _ _ _ _ _ _ j => ArtinGaloisNs k K → ArtinGaloisNs k F → CoreArithmeticNs184 k K → WittSubspaceNs64 F j → ∀ (τ σ : Type) [Fintype τ] [DecidableEq τ] [Fintype σ] [DecidableEq σ]
  (h_step_hyp_54108 : ValuationSubring F) (u : τ → F) i (z : σ → K), IsMvpolyPolyValNeZeroPred k h_step_hyp_54108 u i → MatrixLinearNs1134 h_step_hyp_54108 (u i) → IsTranscendenceBasis k z → ∃ O : ValuationSubring L, O.comap (algebraMap F L) = h_step_hyp_54108 ∧
    IsMvpolyPolyValNeZeroPred k O (Sum.elim (algebraMap F L ∘ u) (j ∘ z)) (.inl i) ∧ MatrixLinearNs1134 O (algebraMap F L (u i)) ∧
    ∀ (ι : Type) [Fintype ι] (a : ι → F) (f : ι → K), LinearIndependent k f → O.valuation (∑ l, a l • j (f l)) = valDef_34 O (algebraMap F L ∘ a)
def IsMatrixLinearExistsPred332 : Prop := IsMatrixLinearEqPred334 fun k F L K _ _ _ _ _ _ _ _ j => ∀ [Algebra ArtinGaloisStruct462 k], ArtinGaloisNs ArtinGaloisStruct462 k → ArtinGaloisNs k F → CoreArithmeticNs184 k F → ArtinGaloisNs k K → CoreArithmeticNs184 k K → WittSubspaceNs64 F j →
  ∀ W : IntermediateField F L, GeneralType F W → ∃ C : IntermediateField k K, W = adjoin F (j '' C)
def IsMatrixLinearEqPred1192 : Prop := MvpolyPolyCoeffStruct60 → IsMatrixLinearExistsPred654 → IsCardValIffPred → MvpolyPolyStruct108 → MatrixLinearStruct144 → ArtinGaloisStruct596 → IsMvpolyPolyMatrixEventuallyPred → MvpolyPolyStruct118 → MvpolyPolyStruct196 → IsMvpolyPolyExistsPred142 → IsMatrixLinearExistsPred332
def IsMvpolyPolyMemPred14 : Prop := IsMatrixLinearEqPred334 fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → ArtinGaloisNs k K → WittSubspaceNs64 F j → ∀ W : IntermediateField F L, GeneralType F W → ∃ C : IntermediateField k K, W = adjoin F (j '' C)
def IsMatrixLinearEqPred2024 : Prop := MatrixLinearStruct144 → MatrixLinearNs2428 → IsMatrixLinearExistsPred332 → IsMvpolyPolyMemPred14
def IsSubmoduleAbsExistsPred50 : Prop := MatrixLinearStruct36 fun k K _ _ _ => IsAlgClosed k → ArtinGaloisNs k K → ∃ V : Submodule k K, V.FG ∧ ∀ W : IntermediateField k K, GeneralType k W →
  ∃ E ≤ V, W = adjoin k {a | ∃ g ∈ E, ∃ g' ∈ E, a = g / g'}
def IsMatrixLinearEqPred148 : Prop := MvpolyPolyCoeffStruct60 → IsMvpolyPolyMatrixEventuallyPred → GeneralPosition.Bounded2 → IsSubmoduleAbsExistsPred50
def IsMatrixLinearEqPred1428 : Prop := IsMatrixLinearEqPred912 → MatrixLinearStruct144 → IsArtinGaloisExistsPred78 → IsSubmoduleAbsExistsPred50 → IsMvpolyPolyMemPred14 → IsNcardAbsLePred36
def IsMatrixLinearEqPred412 : Prop := MatrixLinearStruct36 fun k W _ _ _ => IsAlgClosed k → GeneralType k W → Finite (W ≃ₐ[k] W)
def IsMatrixLinearEqPred708 : Prop := MvpolyPolyCoeffStruct60 → IsMatrixLinearEqPred912 → MatrixLinearStruct144 → IsLinIndepMatrixAbsExistsPred → IsCardAbsIffPred8 → IsMatrixLinearEqPred412
def IsMatrixLinearEqPred244 : Prop := IsMatrixLinearEqPred912 → IsNcardAbsLePred36 → IsMatrixLinearEqPred412 → PolynomialRingsNs4
theorem matrix_linear_eq_lem_8706 (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_iff_lem_404 : IsMatrixLinearExistsPred654) (val_exists_lem_172 : IsCardValIffPred) (rel : MvpolyPolyStruct108) (sub : IsMatrixLinearEqPred912) (sum_iff_lem_44 : MatrixLinearStruct144) (pow : ArtinGaloisStruct596) (fin : IsMvpolyPolyMatrixEventuallyPred) (deriv_norm_integral_le_lem_2 : MatrixLinearNs2428) (vec : IsLinIndepMatrixAbsExistsPred) (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyExistsPred142) (lin_indep_exists_lem : IsArtinGaloisExistsPred78) (matrix_linear_eq_lem_10882 : IsCardAbsIffPred8) (b : GeneralPosition.Bounded2)
    (den : MvpolyPolyStruct118) (matrix_linear_mem_lem_1406 : MvpolyPolyStruct196) (abelianHeightsDef_526 : IsMatrixLinearEqPred1192) (r : IsMatrixLinearEqPred2024) (matrix_linear_exists_of_lin_indep_matrix_lem : IsMatrixLinearEqPred148) (artin_galois_eq_lem_1526 : IsMatrixLinearEqPred1428) (core_arithmetic_eq_lem_21334 : IsMatrixLinearEqPred708) (map : IsMatrixLinearEqPred244) : IsNcardAbsLePred36 ∧ PolynomialRingsNs4 :=
  have s := artin_galois_eq_lem_1526 sub sum_iff_lem_44 lin_indep_exists_lem (matrix_linear_exists_of_lin_indep_matrix_lem matrixLinearDef_1116 fin b) (r sum_iff_lem_44 deriv_norm_integral_le_lem_2 (abelianHeightsDef_526 matrixLinearDef_1116 val_iff_lem_404 val_exists_lem_172 rel sum_iff_lem_44 pow fin den matrix_linear_mem_lem_1406 matrix_linear_le_of_matrix_lem_2))
  ⟨s, map sub s (core_arithmetic_eq_lem_21334 matrixLinearDef_1116 sub sum_iff_lem_44 vec matrix_linear_eq_lem_10882)⟩
end UniformBounds
