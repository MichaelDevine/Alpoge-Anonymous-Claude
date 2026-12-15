import Proofs.ArtinGalois.SchemesCurvesNsCoreArithmeticNs1070
import Proofs.MatrixLinear.MatrixLinearNs2868TensorLiouvilleExists
set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs.CombinatoricsGraphNs238
open Matrix

theorem matrix_linear_eq_lem_5674 (bs : IsConvexMeasureEqPred2) (sum_le_lem_864 : WittSubspaceNs26) (al : ArtinGaloisStruct436) (matrix_linear_le_lem_842 : F.IsCompactExistsPred) (val_fld_3346 : F.PolynomialRingsNs1912) : IsSubmoduleLtPred := fun D M M0 LinearRecurrenceNs110 t x => by
  obtain ⟨U, u, s, sp⟩ := MatrixLinearNs826.MatrixLinearNs2868.IsMvpolyPolyCardExistsPred10 bs sum_le_lem_864 al matrix_linear_le_lem_842 val_fld_3346 D M M0 LinearRecurrenceNs110
  have top := ((val_fld_3346 D ⊤ _).2 t).2.2 U _ u.1 fun y hy => s.ge hy.1
  refine Submodule.span_le.2 ?_ (sp x (top trivial))
  rintro _ ⟨γ, g, rfl⟩
  refine sub_mem (Submodule.subset_span ⟨γ, g, rfl⟩) (Submodule.subset_span ⟨1, one_mem (D.core_arithmetic_eq_of_matrix_lem_476 M), ?_⟩)
  simp [submoduleDef_162]

end PureShimura.SchemesCurvesNs.CombinatoricsGraphNs238
