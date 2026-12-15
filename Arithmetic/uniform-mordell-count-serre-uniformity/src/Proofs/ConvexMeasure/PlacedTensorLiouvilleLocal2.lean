module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogCardSum
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart10
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1244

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
  exact ⟨fun ⟨p, h⟩ => ⟨p.1.1, p.2, p.1.2, h.symm⟩, fun ⟨x, a, hx, h⟩ => ⟨(⟨x, hx⟩, a), h.symm⟩⟩

theorem mvpoly_poly_exists_of_ideal_prime_lem_4 {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.Local2 ℓ) := by
  have hf := Z.model.convex_measure_eq_of_prime_lem_4 hℓ
  obtain ⟨R⟩ := convex_measure_mem_lem_392 convex_measure_eq_lem_7592 Z.model hf
  obtain ⟨a, ha⟩ := R.convex_measure_eq_lem_5202 convex_measure_eq_lem_7592 hf.witt_subspace_eq_of_mvpoly_poly_lem_350
  have hp := Z.matrix_prime_eq_lem hℓ R
  obtain ⟨b, hb⟩ := convex_measure_eq_of_matrix_lem_46 Z.M Z.rep.mass R.T (convexMeasureDef_612 ConvexMeasureNs406.CombinatoricsGraphNs34 Z.F) (fun p => R.convex_measure_eq_lem_4730 p.1.1 p.2)
    (fun ι _ => by rw [Z.prime_eq_lem_58]; exact Z.gen ι)
    (fun p => (R.convex_measure_eq_lem_5324 convex_measure_eq_lem_7592 hf.witt_subspace_eq_of_mvpoly_poly_lem_350 hp p.1.2 p.2).1)
    ⟨(⟨_, convex_measure_eq_lem_7592.zero⟩, 0), by
      change (Z.F ConvexMeasureNs406.mvpoly_poly_eq_lem_20).step 0 = ⊤
      rw [Z.rep.zero]
      exact if_pos le_rfl, (R.convex_measure_le_lem_3222 convex_measure_eq_lem_7592 hf.witt_subspace_eq_of_mvpoly_poly_lem_350 hp 0).trans (if_pos le_rfl)⟩
    fun v a => Z.convex_measure_eq_of_matrix_prime_lem hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) fun i => (a i).1.2
  exact ⟨⟨R, a, ha, b, fun x β hx => hb (⟨x, hx⟩, β)⟩⟩

namespace Local2
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ)
include hℓ
theorem witt_subspace_eq_zero_of_prime_lem_2 : D.R.T.MatrixLinearNs ℓ := D.R.witt_subspace_eq_zero_of_prime_lem_2 hℓ convex_measure_eq_lem_7592 Z.model
theorem convex_measure_prop_lem_1384 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 S) = D.primePrimeDef_18.IsPolynomialRingsExistsPred102 ((Z.convexMeasureDef_504.act.hom g).app ι S) := by
  refine D.primePrimeDef_18.convex_measure_prop_lem_1384 Z.rep.mass Z.convexMeasureDef_504.act Z.convexMeasureDef_504.prop_fld_1460 D.act Z.gen ?_ g S
  rintro g _ ⟨x, b, hx, rfl⟩
  have e : (Z.convexMeasureDef_504.act.hom g).app Unit ((Z.F x).step b) = (Z.F (x.move g.1)).step b :=
    Z.convexMeasureDef_504.core_arithmetic_eq_lem_21950 g x b hx
  refine Eq.trans ?_ (congrArg D.primePrimeDef_18.IsPolynomialRingsExistsPred102 e).symm
  rw [D.prop_fld_1960 x b hx, D.prop_fld_1960 _ b (hx.move g.2)]
  exact D.R.convex_measure_eq_lem_4014 convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 (Z.matrix_prime_eq_lem hℓ D.R) D.act D.prop_fld_502 g hx b
end Local2
end Full

end PlacedTensorLiouville
