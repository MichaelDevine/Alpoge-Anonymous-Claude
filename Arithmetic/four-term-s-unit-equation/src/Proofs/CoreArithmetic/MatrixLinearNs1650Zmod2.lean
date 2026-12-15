module
public import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphLt
import Proofs.CoreArithmetic.CoreArithmeticTripleNsTripleDetEq342
import Proofs.CoreArithmetic.CoreArithmeticTripleNsTopCoreArithmeticEq
import Proofs.ConvexMeasure.ConvexMeasureNs344ConeConvexMeasureEq

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace WittSubspaceNs1120

private theorem zmod_prop_lem_2 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => exact S.sh γ n j j' 0 hγ hj hj' h
  | succ i ih =>
    rw [pow_succ]
    rcases le_or_gt j (j' + i) with le | lt
    · exact (ih hj' le).mul p
    · have mid : j' + 1 ≤ n := by omega
      have step : CoreArithmeticNs2898.PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ 1) (S.G γ n (j' + 1)) (S.G γ n j') :=
        S.sh γ n (j' + 1) j' 1 hγ mid hj' le_rfl
      rw [pow_one] at step
      exact CoreArithmeticTripleNs.core_arithmetic_prop_of_zmod_lem_2 (S.convex_measure_le_lem_3974 hγ hj) (S.convex_measure_le_lem_3974 hγ mid) (S.convex_measure_le_lem_3974 hγ hj').eqv (ih mid (by omega)) step

theorem zmod_prop_lem_66 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') := (S.zmod_prop_lem_2 hγ hj hj' h).mul χ

theorem core_arithmetic_eq_of_zmod_lem_106 (hγ : CombinatoricsGraphNs812 p γ) (hj : j + 1 ≤ n) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    absDef_484 (zmodZmodDef p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have prop_fld_236 : j ≤ n := j.le_succ.trans hj
  have hL : MatrixLinearNs1134 (zmodZmodDef p (j + 1) ∘ E) := hE.comp (inj_zmod_eq_lem_18 hj)
  have low : zmodZmodDef p j ∘ zmodZmodDef p (j + 1) ∘ E = zmodZmodDef p j ∘ E := funext fun ω => zmod_iff_lem_56 j.le_succ hj _
  have upper := CoreArithmeticTripleNs.core_arithmetic_le_lem_3904 (D := D) (fun _ => hγ.1) hL ((S.convex_measure_eq_lem_1910 γ (j + 1) hγ).eqv.polynomial_rings_exists_lem hL) (S.sum_ne_zero_of_abs_lem γ _ _ hγ hL)
  rw [low, ← (S.sum_ne_zero_of_abs_lem γ j _ hγ (hE.comp (inj_zmod_eq_lem_18 prop_fld_236))).schemes_curves_eq_lem_2.2.1] at upper
  have lower := (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 _).1 (closed_abs_eq_lem_2 _).2 (S.G γ n (j + 1) E)).2.2.1 _ (S.zmod_le_lem_40 hγ prop_fld_236 hE)
  have sq := S.gram γ γ n _ _ E hγ hγ prop_fld_236 prop_fld_236 hE
  rw [min_self, convex_measure_eq_zero_lem_266] at sq
  rw [S.gram γ γ n _ _ E hγ hγ hj prop_fld_236 hE, min_eq_right j.le_succ, ← sq] at lower
  exact ConvexMeasureNs344.convex_measure_eq_lem_4748 upper lower

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
