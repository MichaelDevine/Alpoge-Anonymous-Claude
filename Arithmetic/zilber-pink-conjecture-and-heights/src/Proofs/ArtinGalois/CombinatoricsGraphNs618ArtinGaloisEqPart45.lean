module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyAbsLe1040

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

variable {q : ℕ} (β : L ≃ₐ[ℚ] L)

theorem artin_galois_eq_lem_4590 (x : convexMeasureDef_696 w.D q) (j : w.D) : (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x) j = ((x j).val : ℤ) := by
  rw [core_arithmetic_iff_lem_206, Module.Basis.repr_sum_self]

theorem card_eq_lem_284 {X : towerBound → convexMeasureDef_696 w.D q} (hX : Loc X) : Loc (w.artinGaloisDef_1058 β X) :=
  hX.comp (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β))

theorem card_le_lem_32 [NeZero q] : Fintype.card (convexMeasureDef_696 w.D q) = q ^ Fintype.card w.D := by
  rw [Fintype.card_fun, ZMod.card]

theorem inj_eq_lem_170 [NeZero q] : Function.Injective (fun x : convexMeasureDef_696 w.D q => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x) := by
  intro x y hxy
  funext j
  have h := w.artin_galois_eq_lem_4590 β x j
  rw [show core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x = core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) y from hxy, w.artin_galois_eq_lem_4590 β y j] at h
  exact ZMod.val_injective _ (by exact_mod_cast h.symm)

theorem card_le_lem_210 [NeZero q] (x : convexMeasureDef_696 w.D q) :
    NumberField.house ((core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x : 𝓞 L) : L) ≤ w.artinGaloisDef_1328 * Fintype.card w.D * q := by
  have hc : 0 ≤ w.artinGaloisDef_1328 := by linarith [w.val_fld_6436.hundred]
  have hj : ∀ j, (|(w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x) j| : ℝ) ≤ q := by
    intro j
    rw [w.artin_galois_eq_lem_4590 β x j, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast (ZMod.val_lt (x j)).le
  calc NumberField.house ((core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x : 𝓞 L) : L)
      ≤ w.artinGaloisDef_1328 * ∑ j, (|(w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x) j| : ℝ) := (w.val_fld_6436.house β _).2
    _ ≤ w.artinGaloisDef_1328 * ∑ _j : w.D, (q : ℝ) := by gcongr with j _; exact hj j
    _ = w.artinGaloisDef_1328 * Fintype.card w.D * q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem zmod_le_lem_8 [NeZero q] (x : convexMeasureDef_696 w.D q) : coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x) ≤ q := by
  refine Finset.sup_le fun j _ => ?_
  rw [w.artin_galois_eq_lem_4590 β x j, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
