module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureExistsPart5
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticZmodPart2
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic2112
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart13
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart54
import Proofs.ConvexMeasure.MatrixLinearNs370SurjZmodLe
import Proofs.ConvexMeasure.MatrixLinearNs370ZmodNe10
import all Proofs.ConvexMeasure.WittSubspaceNs122FConvexMeasureNs1340

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {η l η' l' : ℝ} {j : ℕ}
  [W.IsDense] {G G' : ConvexMeasureNs1340 W j} {O : ConvexMeasureNs1798 D η l G} {O' : ConvexMeasureNs1798 D η' l' G'}

private theorem convex_measure_eq_lem_1976 (O : ConvexMeasureNs1798 D η l G) (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l)
    (hG : CoreArithmeticNs3170 D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • convexMeasureDef_394 G E := by
  simpa [Pi.smul_def] using (O.convex_measure_prop_lem_18 h hG).smul h hG c

private theorem convex_measure_le_lem_36 (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') (sub : coreArithmeticDef_804 η' l' ⊆ coreArithmeticDef_804 η l) {μ : ℝ}
    (hμ : 1 ≤ μ) : IsSuppAbsLePred η' l' μ ≤ (PolynomialRingsNs1156 η' l' • convexMeasureDef_566 η l) μ := by
  by_cases hA : μ ∈ coreArithmeticDef_804 η l
  · simp only [Pi.smul_apply, convexMeasureDef_566, Set.indicator_of_mem hA, Pi.one_apply, smul_eq_mul, mul_one]
    exact Real.toNNReal_le_toNNReal ((min_le_left _ _).trans (by linarith))
  · simp [nonpos_iff_eq_zero.1 (not_lt.1 fun e => hA (sub ((h'.convex_measure_le_lem_36 μ).2.1 e)))]

omit [Fact p.Prime] in
private theorem convex_measure_exists_lem_422 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) : l.toNNReal ≤ PolynomialRingsNs1156 η l :=
  Real.toNNReal_le_toNNReal (by rw [polynomial_rings_prop_lem_12]; nlinarith [h.val_fld_3528, h.sum_le_lem_8])

variable (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') (hG : CoreArithmeticNs3170 D η l j G)
  (hG' : CoreArithmeticNs3170 D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem convex_measure_prop_lem_20 (O : ConvexMeasureNs1798 D η l G) {q' : ConvexMeasureNs1340 W (j + 1)}
    (hq' : O'.Lift (PolynomialRingsNs1156 η' l') (IsSuppAbsLePred η' l') q') : ∃ q, O.Lift (PolynomialRingsNs1156 η' l') (IsSuppAbsLePred η' l') q ∧ Le q' q := by
  set c := l'.toNNReal
  have hx := convex_measure_eq_lem_1976 O h hG c
  have hx' := convex_measure_eq_lem_1976 O' h' hG' c
  have y := (O.matrix_linear_le_lem_282 h hG c).convex_measure_eq_lem_1910
  have y' := (O'.matrix_linear_le_lem_282 h' hG' c).convex_measure_eq_lem_1910
  have r := (O.matrix_linear_le_lem_282 h hG (PolynomialRingsNs1156 η' l')).convex_measure_eq_lem_1910
  have r' := (O'.matrix_linear_le_lem_282 h' hG' (PolynomialRingsNs1156 η' l')).convex_measure_eq_lem_1910
  obtain ⟨q, hq, abelianHeightsDef_244⟩ := zmod_exists_of_measurable_lem_4 O h hG h' .univ (Set.subset_univ _) hx
  refine ⟨q, hq, core_arithmetic_prop_lem_304 hq'.convex_measure_eq_lem_1910 r' hq.convex_measure_eq_lem_1910.eqv r (matrix_linear_eq_zero_lem_1060
    (fun v => core_arithmetic_eq_lem_13364 hx'.convex_measure_eq_lem_1910.eqv y'.eqv v) (fun v => core_arithmetic_eq_lem_13364 hx.convex_measure_eq_lem_1910.eqv y.eqv v)
    (fun E E' hE => ?_) (fun E => core_arithmetic_eq_lem_1066 hq'.convex_measure_eq_lem_1910 r' _) (fun E => core_arithmetic_eq_lem_1066 hq.convex_measure_eq_lem_1910 r _)
    (fun E => ConvexMeasureNs1282.zmod_eq_of_measurable_lem_6 h' hG' hq' .univ (Set.subset_univ _) hx'
      (E₁ := fun ω => (E ω).1))
    (fun E => abelianHeightsDef_244 (fun ω => (E ω).1) (fun ω => (E ω).2)) fun v => core_arithmetic_prop_lem_2324 hx'.convex_measure_eq_lem_1910 y' hx.convex_measure_eq_lem_1910.eqv
      y.eqv ((convex_measure_eq_lem_7424 hG'.convex_measure_eq_lem_1910.eqv (hG'.abs_eq_lem_1510 h') hG.convex_measure_eq_lem_1910.eqv le).smul c)
      ((ConvexMeasureNs1282.core_arithmetic_le_lem_6642 j.le_succ le).smul c) v)⟩
  exact hx'.convex_measure_eq_of_zmod_lem_328 h' hG' (E₁ := fun ω => (E ω).1) hE.computable_eq_lem_10 _ hE.mvpoly_poly_val_le_lem _
    (fun v _ => (core_arithmetic_eq_lem_13364 hx.convex_measure_eq_lem_1910.eqv y.eqv v).polynomial_rings_exists_lem hE.snd) _

theorem convex_measure_prop_lem_1456 (sub : coreArithmeticDef_804 η' l' ⊆ coreArithmeticDef_804 η l) {G₁ val_fld_2232 q q' : ConvexMeasureNs1340 W (j + 1)}
    (hG₁ : CoreArithmeticNs3170 D η l (j + 1) G₁) (step : IsConvexMeasureExistsPred66 D η l G G₁ q) (abs_le_lem_2412 : IsConvexMeasureExistsPred66 D η' l' G' val_fld_2232 q') :
    Le val_fld_2232 G₁ := by
  obtain ⟨O, h_step_hyp_18684, -, -⟩ := step
  obtain ⟨O', -, hq', h_le_hyp_10960⟩ := abs_le_lem_2412
  set c := l'.toNNReal
  have hl : 0 < l' := by linarith [h'.sum_le_lem_8]
  obtain ⟨q₂, hq₂, le₂⟩ := convex_measure_prop_lem_20 h h' hG hG' le O hq'
  have top := h_step_hyp_18684.smul h hG (PolynomialRingsNs1156 η' l')
  have below : Le q' fun E => PolynomialRingsNs1156 η' l' • G₁ E := le₂.trans hq'.convex_measure_eq_lem_1910.eqv hq₂.convex_measure_eq_lem_1910 top.convex_measure_eq_lem_1910.eqv
    (hq₂.mono h hG top (mul_one _).ge fun μ hμ => convex_measure_le_lem_36 h' sub hμ.1)
  set ρ : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1) ^ 2
  have one_le : ∀ n, 1 ≤ ρ n := fun n => one_le_pow₀ le_add_self
  have artin_galois_eq_lem_548 : ∀ n, Le (exp_le_of_measurable_lem W c fun E => ρ n • q' E) fun E => c • G₁ E := fun n => by
    have hy := core_arithmetic_eq_lem_6528 hG₁.convex_measure_eq_lem_1910 (ρ n * PolynomialRingsNs1156 η' l')
    have hc : c ≤ ρ n * PolynomialRingsNs1156 η' l' := (convex_measure_exists_lem_422 h').trans (le_mul_of_one_le_left' (one_le n))
    have eq := fun E (hE : MatrixLinearNs1134 E) => hG₁.convex_measure_eq_of_zmod_lem_534 h hc hE
    refine core_arithmetic_eq_lem_2206 (core_arithmetic_prop_lem_446 (core_arithmetic_eq_lem_6528 hq'.convex_measure_eq_lem_1910 _) hy c
      (O'.convex_measure_eq_lem_3408 h' hG' hq' (one_le n)).convex_measure_eq_lem_1910
      ⟨convex_measure_eq_lem_2622 hy.eqv c, fun E hE => (eq E hE).symm ▸ (core_arithmetic_eq_lem_6528 hG₁.convex_measure_eq_lem_1910 c).coreArithmeticDef_824 E hE⟩ ?_) eq
    simpa only [smul_smul] using below.smul (ρ n)
  refine core_arithmetic_eq_lem_6978 (Real.toNNReal_pos.2 hl).ne' (core_arithmetic_prop_of_tendsto_lem artin_galois_eq_lem_548 fun L hL => ?_)
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (g := fun n : ℕ => l' * (1 / ((n : ℝ) + 1))) (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul l'))
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
    ((h_le_hyp_10960 _ (one_le n) L hL).trans_eq ?_)
  push_cast [ρ]
  field_simp

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74
