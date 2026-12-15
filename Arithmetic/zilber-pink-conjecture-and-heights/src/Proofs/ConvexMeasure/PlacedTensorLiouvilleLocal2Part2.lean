module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogCardSumPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart58
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasureNs1244

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

namespace Full
variable (Z : Full)

structure Local2 (ℓ : ℕ) where
  R : ConvexMeasureNs1674 ConvexMeasureNs406.CombinatoricsGraphNs34 (Z.Δ ℓ)
  act : R.T.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16)
  prop_fld_502 : ∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) x, x.CombinatoricsGraphNs34 → act.app g (R.U x) = R.U (x.move g.1)
  primePrimeDef_18 : ConvexMeasureNs1244 Z.M R.T
  prop_fld_1960 : ∀ x b, x.CombinatoricsGraphNs34 → primePrimeDef_18.IsPolynomialRingsExistsPred102 ((Z.F x).step b) = R.convex_measure_eq_lem_4730 x b

theorem prime_eq_lem_58 : Set.range (convexMeasureDef_612 ConvexMeasureNs406.CombinatoricsGraphNs34 Z.F) = convex_measure_le_lem_1932 ConvexMeasureNs406.CombinatoricsGraphNs34 Z.F := by
  ext U
  constructor
  · rintro ⟨⟨⟨x, hx⟩, a⟩, rfl⟩
    exact ⟨x, a, hx, rfl⟩
  · rintro ⟨x, a, hx, rfl⟩
    exact ⟨(⟨x, hx⟩, a), rfl⟩

theorem mvpoly_poly_exists_of_ideal_prime_lem_4 {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.Local2 ℓ) := by
  have hu : CoreArithmeticModelNs2 ConvexMeasureNs406.CombinatoricsGraphNs34 Z.J (Z.Δ ℓ) := ⟨Z.model.convex_measure_prop_of_prime_lem.witt_subspace_eq_of_mvpoly_poly_lem_350 ℓ hℓ, Z.model.convex_measure_prop_of_prime_lem.le ℓ hℓ⟩
  obtain ⟨R⟩ := convex_measure_mem_lem_392 convex_measure_eq_lem_7592 Z.model hu
  obtain ⟨act, hact⟩ := R.convex_measure_eq_lem_5202 convex_measure_eq_lem_7592 hu.witt_subspace_eq_of_mvpoly_poly_lem_350
  have hp := Z.matrix_prime_eq_lem hℓ R
  obtain ⟨b, hb⟩ := convex_measure_eq_of_matrix_lem_46 Z.M Z.rep.mass R.T (convexMeasureDef_612 ConvexMeasureNs406.CombinatoricsGraphNs34 Z.F)
    (fun p => R.convex_measure_eq_lem_4730 p.1.1 p.2) (by rw [prime_eq_lem_58]; exact Z.gen)
    (fun p => (R.convex_measure_eq_lem_5324 convex_measure_eq_lem_7592 hu.witt_subspace_eq_of_mvpoly_poly_lem_350 hp p.1.2 p.2).1)
    ⟨(⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, convex_measure_eq_lem_7592.zero⟩, 0), by simp [convexMeasureDef_612, Z.rep.zero, FilteredRingGrading.convex_measure_ne_zero_lem_168],
      by simp [R.convex_measure_le_lem_3222 convex_measure_eq_lem_7592 hu.witt_subspace_eq_of_mvpoly_poly_lem_350 hp]⟩
    (fun v a => Z.convex_measure_eq_of_matrix_prime_lem hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) (fun i => (a i).1.2))
  exact ⟨{ R := R, act := act, prop_fld_502 := hact, primePrimeDef_18 := b, prop_fld_1960 := fun x c hx => hb (⟨x, hx⟩, c) }⟩

namespace Local2
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ)
include hℓ
theorem witt_subspace_eq_zero_of_prime_lem_2 : D.R.T.MatrixLinearNs ℓ := D.R.witt_subspace_eq_zero_of_prime_lem_2 hℓ convex_measure_eq_lem_7592 Z.model
theorem convex_measure_prop_lem_1384 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 S) = D.primePrimeDef_18.IsPolynomialRingsExistsPred102 ((Z.convexMeasureDef_504.act.hom g).app ι S) := by
  refine D.primePrimeDef_18.convex_measure_prop_lem_1384 Z.rep.mass Z.convexMeasureDef_504.act Z.convexMeasureDef_504.prop_fld_1460 D.act Z.gen ?_ g S
  rintro g U ⟨x, c, hx, rfl⟩
  have hu : CoreArithmeticModelNs2 ConvexMeasureNs406.CombinatoricsGraphNs34 Z.J (Z.Δ ℓ) := ⟨Z.model.convex_measure_prop_of_prime_lem.witt_subspace_eq_of_mvpoly_poly_lem_350 ℓ hℓ, Z.model.convex_measure_prop_of_prime_lem.le ℓ hℓ⟩
  rw [D.prop_fld_1960 x c hx]
  erw [Z.convexMeasureDef_504.core_arithmetic_eq_lem_21950 g x c hx]
  exact (D.R.convex_measure_eq_lem_4014 convex_measure_eq_lem_7592 hu.witt_subspace_eq_of_mvpoly_poly_lem_350 (Z.matrix_prime_eq_lem hℓ D.R) D.act D.prop_fld_502 g hx c).trans
    (D.prop_fld_1960 _ c (convex_measure_eq_lem_7592.move hx g.2)).symm
end Local2
end Full

end PlacedTensorLiouville
