module

public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCellPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798
import Proofs.MatrixLinear.MatrixLinearNs2354SubmoduleSuppEqPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

section Plane
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)
theorem MatrixLinearNs850.witt_subspace_eq_lem_1062 (v : IsSubmoduleIffPred42 p m) :
    FilteredRingGrading.ConvexMeasureShiftNs (X.ζ (.span _ {convexMeasureDef_40 0 + v.erase 0})) (X.ζ (hyp 1 0)) := by
  have c := MatrixLinearNs2354.submodule_eq_lem_44 (a := 0) (v := convexMeasureDef_40 0 + v.erase 0) (by simp)
  rw [FilteredRingGrading.ConvexMeasureShiftNs, X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod _ _ (.inl (Submodule.fg_span_singleton _))
    (.inr (MatrixLinearNs2354.matrix_linear_eq_lem_1352 0)), c.sup_eq_top, c.inf_eq_bot, X.witt_subspace_eq_of_mvpoly_poly_lem_350.top, X.witt_subspace_eq_of_mvpoly_poly_lem_350.bot,
    convex_measure_eq_lem_2852]
def MatrixLinearNs850.convex_measure_le_lem_54 (v : IsSubmoduleIffPred42 p m) : ConvexMeasureCellNs8 Ω := ⟨_, _, X.witt_subspace_eq_lem_1062 v⟩
def MatrixLinearNs850.CombinatoricsGraphNs350 (z : ZMod (p ^ (m + 1))) : ConvexMeasureCellNs8 Ω := X.convex_measure_le_lem_54 (z • convexMeasureDef_40 1)
theorem MatrixLinearNs850.zmod_eq_lem_862 (z : ZMod (p ^ (m + 1))) :
    (X.CombinatoricsGraphNs350 z).up = X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0 + z • convexMeasureDef_40 1) (m + 1)) := by
  simp [MatrixLinearNs850.CombinatoricsGraphNs350, MatrixLinearNs850.convex_measure_le_lem_54, mvpolyPolyDef_42, Finsupp.erase_single_ne]
theorem MatrixLinearNs850.witt_eq_of_zmod_lem (z : ZMod (p ^ (m + 1))) : (X.CombinatoricsGraphNs350 z).deriv_norm_integral_le_lem_2 = X.ζ (hyp 1 0) := rfl
end Plane

variable {p n : ℕ}
def wittCoeffProdDef (ξ : WittVector p K) (I : Fin n →₀ ℕ) : K :=
  ∏ j : Fin n, (ξ.coeff j ^ p ^ (n - 1 - j)) ^ I j

structure MatrixLinearNs130 (N : ConvexMeasureCellNs8 M) (D : ℕ) (f : WittVector p K → TensorLiouvilleTellNs M) (co : (Fin n →₀ ℕ) → TensorLiouvilleTellNs M) :
    Prop where
  zero : co 0 = 1
  deg : ∀ I a, N.card_abs_prod_le_lem p D a * co I = co I * N.card_abs_prod_le_lem p D (a + I.degree)
  up : ∀ ξ a b, b < a → N.card_abs_prod_le_lem p D a * f ξ * N.card_abs_prod_le_lem p D b = 0
  poly : ∀ ξ a (k : ℕ), N.card_abs_prod_le_lem p D a * f ξ * N.card_abs_prod_le_lem p D (a + k) =
    ∑ I ∈ Finset.finsuppAntidiag Finset.univ k, wittCoeffProdDef ξ I • (co I * N.card_abs_prod_le_lem p D (a + k))

structure WittSubspaceOverNs [Fact p.Prime] (L : ZMod (p ^ n) → ConvexMeasureCellNs8 M) (D : ℕ) (c : ℝ) where
  U : WittVector p K → (TensorLiouvilleTellNs M)ˣ
  U_zero : U 0 = 1
  co : (Fin n →₀ ℕ) → TensorLiouvilleTellNs M
  artin_galois_eq_zero_lem_818 : (Fin n →₀ ℕ) → TensorLiouvilleTellNs M
  IsMatrixLinearIffPred80 : MatrixLinearNs130 (L 0) D (fun ξ => (U ξ).1) co
  prop_fld_630 : MatrixLinearNs130 (L 0) D (fun ξ => (U ξ)⁻¹.1) artin_galois_eq_zero_lem_818
  polynomialRingsDef_124 : ∀ φ, (∀ z, (L z).ConvexMeasureCellNs6 φ) →
    (∀ ξ, Commute φ (U ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (artin_galois_eq_zero_lem_818 I)
  artin_galois_exists_of_submodule_lem : ∀ T, (∀ z, (L z).ConvexMeasureShiftNs2 T) →
    (∀ ξ, Stab (U ξ).1 T ∧ Stab (U ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (artin_galois_eq_zero_lem_818 I) T
  IsAbsPropPred42 : ∀ ξ ε, MatrixLinearExpansionNs (convexMeasureDef_274 ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D)
  pt : ∀ z : ℤ, MatrixLinearExpansionNs (convexMeasureDef_274 (U z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)

end PlacedTensorLiouville.MatrixLinearNs1650
