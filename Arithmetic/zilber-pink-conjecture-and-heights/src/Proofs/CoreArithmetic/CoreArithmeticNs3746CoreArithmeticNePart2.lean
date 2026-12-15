module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexLe4Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs56ConvexMeasureMemPart2

@[expose] public section

open scoped ENNReal

noncomputable section

namespace PlacedTensorLiouville.CoreArithmeticNs3746
open Closed2 ConvexMeasureNs56

variable {T : Closed2} {ι : Type} [Fintype ι] {S S' B : T.Sub ι} {φ : ℝ}

theorem core_arithmetic_ne_lem_128 (ho : S ≤ T.o.pow ι) (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel S (T.coreArithmeticDef_804 φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (core_arithmetic_ne_lem_116 ho hφ) (T.convex_measure_le_lem_3936 S le_sup_right)

theorem core_arithmetic_le_lem_4988 (φ : ℝ) (X Y Z : T.Sub ι) :
    T.rel X (T.coreArithmeticDef_804 φ Z) ≤ T.rel X (T.coreArithmeticDef_804 φ Y) + T.rel Y (T.coreArithmeticDef_804 φ Z) :=
  (T.convex_measure_le_lem_2974 X (T.coreArithmeticDef_804 φ Y) _).trans_eq <| by
    rw [show T.coreArithmeticDef_804 φ Y = _ ⊔ Y from sup_comm Y _, T.core_arithmetic_le_lem_3660 (C := T.coreArithmeticDef_804 φ Z) le_sup_right]

theorem core_arithmetic_le_lem_5900 (B S S' X : T.Sub ι) :
    T.rel B X ≤ T.rel S X + T.rel S' X + T.rel B (S ⊔ S') :=
  ((T.convex_measure_le_lem_2974 B (S ⊔ S') X).trans (add_le_add le_rfl
    (le_self_add.trans (T.core_arithmetic_le_lem_324 S S' X)))).trans_eq (add_comm _ _)

private theorem core_arithmetic_le_lem_3182 (X Y Y' : T.Sub ι) :
    T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' :=
  (T.convex_measure_le_lem_2974 X (X ⊓ Y) _).trans
    (add_le_add (T.prop_fld_2318 X Y).le (inf_comm Y Y' ▸ T.convex_measure_le_lem_3536 X Y' Y))

private theorem convex_measure_eq_lem_6718 (h : T.ConvexMeasureNs26 S) (hφ : 0 ≤ φ) :
    T.rel S (T.tensorPower φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.artinGaloisDef_56 S) :=
  (convex_measure_eq_lem_1364 h hφ).trans (convex_measure_eq_lem_3168 h hφ)

private theorem core_arithmetic_le_lem_1216 (hφ : 0 ≤ φ) (S : T.Sub ι) : 0 ≤ φ * T.artinGaloisDef_56 S :=
  mul_nonneg hφ ENNReal.toReal_nonneg

private theorem core_arithmetic_le_lem_880 (h : T.ConvexMeasureNs26 S) (h' : T.ConvexMeasureNs26 S') (hB : T.ConvexMeasureNs26 B)
    (rk : T.artinGaloisDef_56 B + T.artinGaloisDef_56 (S ⊓ S') = T.artinGaloisDef_56 S + T.artinGaloisDef_56 S') (hφ : 0 ≤ φ) :
    T.rel (T.coreArithmeticDef_804 φ S ⊓ T.coreArithmeticDef_804 φ S') (T.coreArithmeticDef_804 φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  unfold Closed2.coreArithmeticDef_804
  have hW := T.rel_add (le_sup_right : T.tensorPower φ (T.o.pow ι) ≤ S ⊓ S' ⊔ _)
    (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _))
  have hm := T.core_arithmetic_eq_lem_17832 (le_sup_right : T.tensorPower φ (T.o.pow ι) ≤ S ⊔ _)
    (le_sup_right : T.tensorPower φ (T.o.pow ι) ≤ S' ⊔ _)
  rw [T.matrix_linear_eq_lem_12718, T.matrix_linear_eq_lem_12718, sup_idem, inf_idem, ← sup_sup_distrib_right,
    T.matrix_linear_eq_lem_12718, hW, T.matrix_linear_eq_lem_12718] at hm
  refine (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2
    ⟨core_arithmetic_ne_lem_116 (sup_le h.2.1 h'.2.1) hφ, core_arithmetic_ne_lem_116 (h.convex_measure_prop_lem_8 h').2.1 hφ⟩)).1 ?_
  rw [add_left_comm, ← hm, convex_measure_eq_lem_6718 h hφ, convex_measure_eq_lem_6718 h' hφ,
    ← ENNReal.ofReal_add (core_arithmetic_le_lem_1216 hφ _) (core_arithmetic_le_lem_1216 hφ _), ← mul_add, ← rk, mul_add,
    ENNReal.ofReal_add (core_arithmetic_le_lem_1216 hφ _) (core_arithmetic_le_lem_1216 hφ _), ← convex_measure_eq_lem_6718 hB hφ,
    ← convex_measure_eq_lem_6718 (h.convex_measure_prop_lem_8 h') hφ]
  exact (add_le_add (T.convex_measure_le_lem_2974 B (S ⊔ S') _) le_rfl).trans_eq (add_assoc _ _ _)

theorem core_arithmetic_le_lem_1640 (h : T.ConvexMeasureNs26 S) (h' : T.ConvexMeasureNs26 S') (hB : T.ConvexMeasureNs26 B)
    (rk : T.artinGaloisDef_56 B + T.artinGaloisDef_56 (S ⊓ S') = T.artinGaloisDef_56 S + T.artinGaloisDef_56 S') (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel X (T.coreArithmeticDef_804 φ (S ⊓ S')) ≤
      T.rel X (T.coreArithmeticDef_804 φ S) + T.rel X (T.coreArithmeticDef_804 φ S') + T.rel B (S ⊔ S') :=
  (T.convex_measure_le_lem_2974 X (T.coreArithmeticDef_804 φ S ⊓ T.coreArithmeticDef_804 φ S') _).trans
    (add_le_add (core_arithmetic_le_lem_3182 _ _ _) (core_arithmetic_le_lem_880 h h' hB rk hφ))

theorem core_arithmetic_le_lem_3184 (h' : T.ConvexMeasureNs26 S') (hB : T.ConvexMeasureNs26 B) (le : S' ≤ B) (hφ : 0 ≤ φ) (S : T.Sub ι) :
    ENNReal.ofReal (φ * (T.artinGaloisDef_56 B - T.artinGaloisDef_56 S')) ≤ T.rel S (T.coreArithmeticDef_804 φ S') + T.rel B (S ⊔ S') := by
  have e := convex_measure_eq_lem_1932 le φ
  rw [convex_measure_eq_lem_6718 hB hφ, convex_measure_eq_lem_6718 h' hφ] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (core_arithmetic_le_lem_1216 hφ _), tsub_le_iff_right, e]
  refine add_le_add ((T.convex_measure_le_lem_2974 B (S ⊔ S') _).trans_eq ?_) le_rfl
  rw [sup_comm S S', T.core_arithmetic_le_lem_3660 (C := T.coreArithmeticDef_804 φ S') le_sup_left, add_comm]

end PlacedTensorLiouville.CoreArithmeticNs3746
