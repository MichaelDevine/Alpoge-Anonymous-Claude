module
public import Proofs.ConvexMeasure.ConvexMeasureFrameNsIntegrableEqZero
public import Proofs.MatrixLinear.MatrixLinearNs370MonoPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs198TwoConvexMeasureNs90
public import Proofs.ConvexMeasure.MatrixLinearNs1134ConvexMeasure14
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphNs282
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {p : ℕ} [Fact p.Prime]

theorem core_arithmetic_eq_of_zmod_lem_144 (v : ZMod p) :
    sum_eq_lem_32 p (Function.Embedding.refl ℕ) (e p 0 + v • e p 1) = fun ω => artinGaloisDef_50 p 0 ω + v * artinGaloisDef_50 p 1 ω := by
  rw [zmod_eq_lem_1160, norm_eq_lem_112]
  simp only [e, matrix_linear_eq_lem_716]
  rfl

theorem matrix_linear_ne_zero_of_zmod_lem_20 (v : ZMod p) : (e p 0 + v • e p 1 : ArtinGaloisStruct14 p) ≠ 0 := by
  intro h
  have := congrArg (fun f : ArtinGaloisStruct14 p => f 0) h
  simp [e] at this

theorem matrix_linear_prop_of_zmod_lem_22 (v : ZMod p) : MatrixLinearNs1134 fun ω => artinGaloisDef_50 p 0 ω + v * artinGaloisDef_50 p 1 ω := by
  rw [← core_arithmetic_eq_of_zmod_lem_144]
  exact ConvexMeasureNs524.lin_indep_zmod_eq_lem_10 (matrix_linear_ne_zero_of_zmod_lem_20 v)

theorem convex_measure_eq_lem_6372 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_50 p 0) (artinGaloisDef_50 p 1)) := by
  have h := ConvexMeasureNs524.matrix_linear_prop_of_lin_indep_zmod_lem_2 (p := p) (ι := Function.Embedding.refl ℕ) ConvexMeasureNs524.lin_indep_zmod_eq_lem_4
  simpa only [e, matrix_linear_eq_lem_716, Function.Embedding.refl_apply] using h

theorem zmod_eq_lem_902 {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (v : ZMod p) :
    ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 (D.B (Function.Embedding.refl ℕ)) γ (v : OnePoint (ZMod p)) =
      D.zmod_eq_of_measurable_lem_2 γ fun ω => artinGaloisDef_50 p 0 ω + v * artinGaloisDef_50 p 1 ω := by
  show (D.B (Function.Embedding.refl ℕ)).F γ (e p 0 + v • e p 1) = _
  rw [D.link _ γ _ hγ (matrix_linear_ne_zero_of_zmod_lem_20 v), core_arithmetic_eq_of_zmod_lem_144]

end AnalyticZeroFree
