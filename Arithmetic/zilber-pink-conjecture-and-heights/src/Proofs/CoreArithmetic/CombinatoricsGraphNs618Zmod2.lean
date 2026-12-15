module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CombinatoricsGraphLt
import Proofs.CoreArithmetic.CombinatoricsGraphNs618TripleDetEq342
import Proofs.CoreArithmetic.CombinatoricsGraphNs618TopCoreArithmeticEq
import Proofs.ConvexMeasure.CombinatoricsGraphNs104ConeConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace WittSubspaceNs1120

private theorem zmod_prop_lem_2 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => simpa using S.sh γ n j j' 0 hγ hj hj' (by simpa using h)
  | succ i ih =>
    have hk : min (j' + 1) n ≤ n := min_le_right _ _
    have low := ih hk (by omega)
    rw [pow_succ]
    exact CoreArithmeticTripleNs.core_arithmetic_prop_of_zmod_lem_2 (S.convex_measure_le_lem_3974 hγ hj) (S.convex_measure_le_lem_3974 hγ hk) (S.convex_measure_le_lem_3974 hγ hj').eqv low
      (by simpa using S.sh γ n _ j' 1 hγ hk hj' (by simp))

theorem zmod_prop_lem_66 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') :=
  (S.zmod_prop_lem_2 hγ hj hj' h).mul χ

theorem core_arithmetic_eq_of_zmod_lem_106 (hγ : CombinatoricsGraphNs812 p γ) (hj : j + 1 ≤ n) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    absDef_484 (zmodZmodDef p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have hL : MatrixLinearNs1134 (zmodZmodDef p (j + 1) ∘ E) := hE.comp (inj_zmod_eq_lem_18 hj)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : zmodZmodDef p j ∘ (zmodZmodDef p (j + 1) ∘ E) = zmodZmodDef p j ∘ E :=
    funext fun ω => zmod_iff_lem_56 j.le_succ hj (E ω)
  have le := CoreArithmeticTripleNs.core_arithmetic_le_lem_3904 (D := D) (γ := fun _ => γ) (fun _ => hγ.1) hL
    ((S.convex_measure_eq_lem_1910 γ (j + 1) hγ).eqv.polynomial_rings_exists_lem hL) (S.sum_ne_zero_of_abs_lem γ (j + 1) _ hγ hL)
  rw [polynomial_rings_le_of_mvpoly_poly_lem_152, ← (S.sum_ne_zero_of_abs_lem γ j _ hγ (hE.comp (inj_zmod_eq_lem_18 (by omega)))).schemes_curves_eq_lem_2.2.1] at le
  have ge := (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 (X := W.M.F) (zmodZmodDef p j ∘ E)).1 (closed_abs_eq_lem_2 _).2
    (S.G γ n (j + 1) E)).2.2.1 _ (S.zmod_le_lem_40 hγ (by omega) hE)
  have gram := S.gram γ γ n (j + 1) j E hγ hγ hj (by omega) hE
  have sq := S.gram γ γ n j j E hγ hγ (by omega) (by omega) hE
  rw [min_eq_right j.le_succ] at gram
  exact ConvexMeasureNs344.convex_measure_eq_lem_4748 le (by rw [← convex_measure_eq_zero_lem_266, sq, min_self, ← gram]; exact ge)

end WittSubspaceNs1120
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650
