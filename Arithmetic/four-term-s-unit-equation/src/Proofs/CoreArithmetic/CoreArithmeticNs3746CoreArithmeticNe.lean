module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexLe4
public import Proofs.ConvexMeasure.ConvexMeasureNs56ConvexMeasureMem

@[expose] public section

open scoped ENNReal

noncomputable section

namespace PlacedTensorLiouville.CoreArithmeticNs3746
open Closed2 ConvexMeasureNs56

variable {T : Closed2} {ι : Type} [Fintype ι] {S S' B : T.Sub ι} {φ : ℝ}

theorem core_arithmetic_ne_lem_128 (ho : S ≤ T.o.pow ι) (hφ : 0 ≤ φ) (X : T.Sub ι) : T.rel S (T.coreArithmeticDef_804 φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (core_arithmetic_ne_lem_116 ho hφ) (T.convex_measure_le_lem_3936 S le_sup_right)

theorem core_arithmetic_le_lem_4988 (φ : ℝ) (X Y Z : T.Sub ι) :
    T.rel X (T.coreArithmeticDef_804 φ Z) ≤ T.rel X (T.coreArithmeticDef_804 φ Y) + T.rel Y (T.coreArithmeticDef_804 φ Z) := by
  refine (T.convex_measure_le_lem_2974 X (T.coreArithmeticDef_804 φ Y) _).trans_eq (congrArg _ ?_)
  rw [coreArithmeticDef_804, sup_comm]
  exact T.core_arithmetic_le_lem_3660 le_sup_right Y

theorem core_arithmetic_le_lem_5900 (B S S' X : T.Sub ι) : T.rel B X ≤ T.rel S X + T.rel S' X + T.rel B (S ⊔ S') := by
  rw [add_comm]
  exact (T.convex_measure_le_lem_2974 B (S ⊔ S') X).trans
    (add_le_add le_rfl (le_self_add.trans (T.core_arithmetic_le_lem_324 S S' X)))

private theorem core_arithmetic_le_lem_3182 (X Y Y' : T.Sub ι) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.convex_measure_le_lem_2974 X (X ⊓ Y') _).trans ?_
  rw [T.prop_fld_2318, add_comm]
  exact add_le_add (T.convex_measure_le_lem_3536 X Y Y') le_rfl

private theorem convex_measure_eq_lem_6718 (h : T.ConvexMeasureNs26 S) (hφ : 0 ≤ φ) :
    T.rel S (T.tensorPower φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.artinGaloisDef_56 S) := by
  rw [← convex_measure_eq_lem_1802 h.2.1 hφ, (convex_measure_iff_lem_190 h.1 h.2.1).1 h φ hφ]

private theorem convex_measure_le_lem_1960 (S : T.Sub ι) : 0 ≤ T.artinGaloisDef_56 S := ENNReal.toReal_nonneg

private theorem core_arithmetic_eq_lem_2306 (h : T.ConvexMeasureNs26 S) (h' : T.ConvexMeasureNs26 S') (hB : T.ConvexMeasureNs26 B)
    (rk : T.artinGaloisDef_56 B + T.artinGaloisDef_56 (S ⊓ S') = T.artinGaloisDef_56 S + T.artinGaloisDef_56 S') (hφ : 0 ≤ φ) :
    T.rel B (T.tensorPower φ (T.o.pow ι)) + T.rel (S ⊓ S') (T.tensorPower φ (T.o.pow ι)) =
      T.rel S (T.tensorPower φ (T.o.pow ι)) + T.rel S' (T.tensorPower φ (T.o.pow ι)) := by
  have nonneg := fun X : T.Sub ι => mul_nonneg hφ (convex_measure_le_lem_1960 X)
  rw [convex_measure_eq_lem_6718 h hφ, convex_measure_eq_lem_6718 h' hφ, convex_measure_eq_lem_6718 hB hφ, convex_measure_eq_lem_6718 (h.convex_measure_prop_lem_8 h') hφ,
    ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, rk, mul_add]

private theorem core_arithmetic_le_lem_880 (h : T.ConvexMeasureNs26 S) (h' : T.ConvexMeasureNs26 S') (hB : T.ConvexMeasureNs26 B)
    (rk : T.artinGaloisDef_56 B + T.artinGaloisDef_56 (S ⊓ S') = T.artinGaloisDef_56 S + T.artinGaloisDef_56 S') (hφ : 0 ≤ φ) :
    T.rel (T.coreArithmeticDef_804 φ S ⊓ T.coreArithmeticDef_804 φ S') (T.coreArithmeticDef_804 φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  have split := convex_measure_eq_lem_1932 (S := T.coreArithmeticDef_804 φ S ⊓ T.coreArithmeticDef_804 φ S') (inf_le_inf le_sup_left le_sup_left) φ
  have matrix_linear_exists_of_matrix_lem_30 := T.core_arithmetic_eq_lem_17832 (A := T.coreArithmeticDef_804 φ S) (B := T.coreArithmeticDef_804 φ S') le_sup_right le_sup_right
  rw [sup_idem, inf_idem, split, coreArithmeticDef_804, coreArithmeticDef_804, T.matrix_linear_eq_lem_12718, T.matrix_linear_eq_lem_12718, ← sup_sup_distrib_right, T.matrix_linear_eq_lem_12718,
    ← core_arithmetic_eq_lem_2306 h h' hB rk hφ, ← add_assoc,
    ENNReal.add_left_inj (core_arithmetic_ne_lem_116 (h.convex_measure_prop_lem_8 h').2.1 hφ)] at matrix_linear_exists_of_matrix_lem_30
  have triangle := T.convex_measure_le_lem_2974 B (S ⊔ S') (T.tensorPower φ (T.o.pow ι))
  rw [matrix_linear_exists_of_matrix_lem_30, add_comm] at triangle
  exact (ENNReal.add_le_add_iff_right (core_arithmetic_ne_lem_116 (sup_le h.2.1 h'.2.1) hφ)).1 triangle

theorem core_arithmetic_le_lem_1640 (h : T.ConvexMeasureNs26 S) (h' : T.ConvexMeasureNs26 S') (hB : T.ConvexMeasureNs26 B)
    (rk : T.artinGaloisDef_56 B + T.artinGaloisDef_56 (S ⊓ S') = T.artinGaloisDef_56 S + T.artinGaloisDef_56 S') (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel X (T.coreArithmeticDef_804 φ (S ⊓ S')) ≤ T.rel X (T.coreArithmeticDef_804 φ S) + T.rel X (T.coreArithmeticDef_804 φ S') + T.rel B (S ⊔ S') :=
  (T.convex_measure_le_lem_2974 X (T.coreArithmeticDef_804 φ S ⊓ T.coreArithmeticDef_804 φ S') _).trans
    (add_le_add (core_arithmetic_le_lem_3182 X _ _) (core_arithmetic_le_lem_880 h h' hB rk hφ))

theorem core_arithmetic_le_lem_3184 (h' : T.ConvexMeasureNs26 S') (hB : T.ConvexMeasureNs26 B) (le : S' ≤ B) (hφ : 0 ≤ φ) (S : T.Sub ι) :
    ENNReal.ofReal (φ * (T.artinGaloisDef_56 B - T.artinGaloisDef_56 S')) ≤ T.rel S (T.coreArithmeticDef_804 φ S') + T.rel B (S ⊔ S') := by
  have split := convex_measure_eq_lem_1932 le φ
  rw [convex_measure_eq_lem_6718 hB hφ, convex_measure_eq_lem_6718 h' hφ] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (convex_measure_le_lem_1960 S')), split,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (T.coreArithmeticDef_804 φ S') = 0 := T.convex_measure_eq_zero_lem_766 le_sup_left
  simpa only [zero, add_zero] using core_arithmetic_le_lem_5900 B S S' (T.coreArithmeticDef_804 φ S')

end PlacedTensorLiouville.CoreArithmeticNs3746
