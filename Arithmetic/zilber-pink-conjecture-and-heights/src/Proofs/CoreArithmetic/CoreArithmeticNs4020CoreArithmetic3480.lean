import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs2458
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Γ : Type} [Fintype Γ]

theorem core_arithmetic_prop_lem_3480 {x y : (towerBound → Γ) → W.M.F} (h : ∀ E, MatrixLinearNs1134 E → x E = y E) (hy : ConvexMeasureStruct116 y) : ConvexMeasureStruct116 x where
  eqv g E hE := by rw [h E hE, h _ (hE.convex_measure_eq_lem_1760 g), hy.eqv g E hE]
  coreArithmeticDef_824 E hE := h E hE ▸ hy.coreArithmeticDef_824 E hE

theorem combinatorics_graph_eq_lem_6370 [AddCommGroup Γ] {x y z : (towerBound → Γ) → W.M.F} (h : ∀ E, MatrixLinearNs1134 E → x E = y E) (hy : Le y z) : Le x z :=
  fun E E' hE => by rw [h _ (show MatrixLinearNs1134 fun ω => E ω + E' ω from (hE.matrix_linear_eq_lem_2346 id).computable_eq_lem_10), h E hE.computable_eq_lem_10, hy E E' hE]

theorem core_arithmetic_eq_lem_6528 {x : (towerBound → Γ) → W.M.F} (hx : ConvexMeasureStruct116 x) (c : ℝ≥0) : ConvexMeasureStruct116 fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  coreArithmeticDef_824 E hE := (hx.coreArithmeticDef_824 E hE).smul c

theorem core_arithmetic_eq_lem_7870 {j : ℕ} (x : ConvexMeasureNs1340 W j) : pre 1 x = convexMeasureDef_394 x :=
  funext fun L => by simp only [pre, convexMeasureDef_394, one_smul]

theorem polynomial_rings_eq_lem_1162 {j : ℕ} (c : ℝ≥0) (x : ConvexMeasureNs1340 W j) : pre c (fun E => c • x E) = fun E => c • convexMeasureDef_394 x E :=
  funext fun L => by simp only [pre, convexMeasureDef_394, CoreArithmeticNs3666.convex_measure_eq_lem_5054]

theorem core_arithmetic_eq_lem_23488 {D : ConvexMeasureNs90 W} {η l : ℝ} (L : WittSubspaceNs138 D η l) (i j : ℕ) :
    IsAbsPropPred L (i + 1) (j + 1) = convexMeasureDef_394 (IsAbsPropPred L i j) := by
  simp only [IsAbsPropPred]

theorem abs_eq_lem_92 [NeZero p] [W.IsDense] (h_step_hyp_8612 : IsPrimeEqPred72) {D : ConvexMeasureNs90 W} {η l : ℝ} (coreArithmeticDef_1500 : MatrixLinearNs370.ConvexMeasureNs1122 p η l)
    (L : WittSubspaceNs138 D η l) : ∀ i j, ConvexMeasureStruct116 (IsAbsPropPred L i j) ∧ Le (IsAbsPropPred L i j) (IsMvpolyPolyIdealEqZeroPred12 W)
  | 0, j => ⟨(L.good j).convex_measure_eq_lem_1910, (L.good j).abs_eq_lem_1510 coreArithmeticDef_1500⟩
  | i + 1, 0 => ⟨(L.good 0).convex_measure_eq_lem_1910, (L.good 0).abs_eq_lem_1510 coreArithmeticDef_1500⟩
  | i + 1, j + 1 => by
    obtain ⟨hn, hle⟩ := abs_eq_lem_92 h_step_hyp_8612 coreArithmeticDef_1500 L i j
    have h := h_step_hyp_8612 (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [core_arithmetic_eq_lem_7870, one_smul] at h
    rw [core_arithmetic_eq_lem_23488]
    exact ⟨h.1, h.2.1⟩

end CoreArithmeticNs2458

open CoreArithmeticNs2458 in
theorem core_arithmetic_prop_lem_1810 (h_step_hyp_33826 : CoreArithmeticNs1088) (h_step_hyp_8612 : IsPrimeEqPred72)
    (h_step_hyp_33842 : IsPrimeLePred72) (h_step_hyp_17502 : IsPrimeLePred50) : CoreArithmeticNs2458 := by
  intro p _ _ W _ n i j l ρ t J η D L hN coreArithmeticDef_1500 hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, h_step_hyp_33826 L hN coreArithmeticDef_1500 hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (convexMeasureDef_912 η l) q, h_step_hyp_33842 hN.computable_eq_lem_80 hN.sum hq, ?_⟩
    have eq := h_step_hyp_17502 (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.convex_measure_eq_lem_1910.2.2
    have hu := abs_eq_lem_92 h_step_hyp_8612 coreArithmeticDef_1500 L i (j + 1)
    have h := h_step_hyp_8612 hm (core_arithmetic_eq_lem_1588 (hq.convex_measure_eq_lem_1910.2.2.eqv.smul ρ) l)
    refine ⟨core_arithmetic_prop_lem_3480 eq h.1, combinatorics_graph_eq_lem_6370 eq ?_⟩
    have := h.2.2 _ (core_arithmetic_eq_lem_6528 hu.1 l) hle
    rwa [polynomial_rings_eq_lem_1162] at this

end Arithmetic2.E.CoreArithmeticNs4020
