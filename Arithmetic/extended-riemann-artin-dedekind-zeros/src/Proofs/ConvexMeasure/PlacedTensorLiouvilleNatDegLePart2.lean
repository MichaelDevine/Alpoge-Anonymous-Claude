module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1988
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMvpolyPolySuppPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleDirectedCoreArithmeticEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem ConvexMeasureNs1988.ConvexMeasureNs82.nat_deg_le_lem_22 {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) : a.IsMatrixProdNeZeroPred.IsSaturated := CoreArithmeticDirectedNs.nat_deg_le_lem_22 h
theorem ConvexMeasureNs1988.IsSaturated.mul {a : ConvexMeasureNs1988 M} (h : a.IsSaturated) : a.ConvexMeasureNs82 := fun α β e => by
  by_cases coeff_ne_zero_of_val_lem : (α, β) = 0
  · simp [(Prod.mk_eq_zero.1 coeff_ne_zero_of_val_lem).1, (Prod.mk_eq_zero.1 coeff_ne_zero_of_val_lem).2,
      show matrixDef_328 (0 : K) 0 e = 0 by ext; simp [matrixDef_328]]
  · exact CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 (h α β e coeff_ne_zero_of_val_lem).ge
theorem ConvexMeasureNs1988.ConvexMeasureNs82.abs_eq_lem_14 {a a' : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) (h' : a'.ConvexMeasureNs82) : ConvexMeasureNs1988.ConvexMeasureNs82 fun e => a e ⊔ a' e :=
  fun α β e => (CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _).trans_le (sup_le_sup (h α β e) (h' α β e))
theorem ConvexMeasureNs1988.IsSaturated.convex_measure_prop_lem_8 {a a' : ConvexMeasureNs1988 M} (h : a.IsSaturated) (h' : a'.IsSaturated) : ConvexMeasureNs1988.IsSaturated fun e => a e ⊓ a' e :=
  fun α β e coeff_ne_zero_of_val_lem => by
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_32, h α β e coeff_ne_zero_of_val_lem, h' α β e coeff_ne_zero_of_val_lem]
theorem ConvexMeasureNs1988.core_arithmetic_eq_lem_22792 (S : M.Sub Unit) : ConvexMeasureNs1988.IsSaturated fun e => sum_eq_of_has_deriv_lem fun _ : Fin e => S :=
  CoreArithmeticDirectedNs.core_arithmetic_eq_lem_22792 S
theorem ConvexMeasureNs1988.ConvexMeasureNs82.core_arithmetic_le_of_poly_lem_2 {N : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) :
    ConvexMeasureNs1988.ConvexMeasureNs82 fun e => d.matrixLinearDef_1292 (Fin e) (a e) :=
  fun α β e => (d.map_le _ _).trans ((d.matrixLinearDef_1292 _).mono (h α β e))
theorem ConvexMeasureNs1988.IsSaturated.hom {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) {a : ConvexMeasureNs1988 M} (h : a.IsSaturated) :
    ConvexMeasureNs1988.IsSaturated (M := N) fun e => φ.app (Fin e) (a e) := fun α β e coeff_ne_zero_of_val_lem =>
  (φ.matrix_fld_26 _ _).symm.trans (congrArg _ (h α β e coeff_ne_zero_of_val_lem))
theorem ConvexMeasureNs1988.IsSaturated.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ : GL (Fin 2) K) {a : ConvexMeasureNs1988 M} (h : a.IsSaturated) :
    ConvexMeasureNs1988.IsSaturated fun e => (a e).map (matrixDef_736 (γ : Matrix (Fin 2) (Fin 2) K) e) :=
  CoreArithmeticDirectedNs.matrix_eq_lem_2166 γ h
theorem ConvexMeasureNs1988.IsSaturated.pull (Λ : ConvexMeasureNs412 K) {a : ConvexMeasureNs1988 M} (h : a.IsSaturated) : (a.pull Λ.q).IsSaturated :=
  MatrixLinearNs254.nat_deg_ne_zero_lem_30 Λ h

@[ext] structure MatrixLinearNs1896 (M : ConvexMeasureNs826.{0} K) where
  b : ConvexMeasureNs1988 M
  sat : b.IsSaturated

namespace MatrixLinearNs1896
instance : PartialOrder (MatrixLinearNs1896 M) := PartialOrder.lift MatrixLinearNs1896.b fun _ _ => MatrixLinearNs1896.ext
theorem convex_measure_iff_lem {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} : 𝔟 ≤ h_step_hyp_22880 ↔ ∀ e, 𝔟.b e ≤ h_step_hyp_22880.b e := Iff.rfl
def const (S : M.Sub Unit) : MatrixLinearNs1896 M := ⟨_, ConvexMeasureNs1988.core_arithmetic_eq_lem_22792 S⟩
def convex_measure_prop_lem_8 (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) : MatrixLinearNs1896 M := ⟨_, 𝔟.sat.convex_measure_prop_lem_8 h_step_hyp_22880.sat⟩
def gen (a : ConvexMeasureNs1988 M) (h : a.ConvexMeasureNs82) : MatrixLinearNs1896 M := ⟨_, h.nat_deg_le_lem_22⟩
def core_arithmetic_eq_lem_224 (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) : MatrixLinearNs1896 M := gen _ (𝔟.sat.mul.abs_eq_lem_14 h_step_hyp_22880.sat.mul)
def pull (Λ : ConvexMeasureNs412 K) (𝔟 : MatrixLinearNs1896 M) : MatrixLinearNs1896 M := ⟨_, 𝔟.sat.pull Λ⟩
def hom {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (𝔟 : MatrixLinearNs1896 M) : MatrixLinearNs1896 N := ⟨_, 𝔟.sat.hom φ⟩
def artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ : GL (Fin 2) K) (𝔟 : MatrixLinearNs1896 M) : MatrixLinearNs1896 M := ⟨_, 𝔟.sat.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ⟩
def core_arithmetic_le_of_poly_lem_2 {N : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (𝔟 : MatrixLinearNs1896 M) : MatrixLinearNs1896 N := gen _ (𝔟.sat.mul.core_arithmetic_le_of_poly_lem_2 d)

variable (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M)
def convex_measure_eq_lem_120 (p : K × K) : M.Sub Unit := ⨆ e, (𝔟.b e).map (matrixDef_770 p e)
def artinGaloisDef_56 : ℝ := ⨆ e, (ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b (e + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e))
def ConvexMeasureNs128 : Prop := BddAbove (Set.range fun e : ℕ => e * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e))
def matrix_linear_le_lem_12 : ℝ := ⨆ e : ℕ, (e * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e))
def mvpoly_poly_ideal_eq_zero_lem_10 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : M.Sub (Fin q) :=
  ⨆ e, ((𝔟.b e).tensorLiouvilleDef_10 (matrixDef_736 g e)).map (trunc K q e)

end MatrixLinearNs1896
end ConvexMeasureNs2026
end PlacedTensorLiouville
