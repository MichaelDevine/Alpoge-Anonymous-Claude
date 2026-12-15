module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart31
public import Proofs.ConvexMeasure.MatrixLinearNs370SumEq2062Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210Part2
import Proofs.CombinatoricsGraph.MatrixLinearNs370SumMemZmodPart2
import Proofs.MatrixLinear.MatrixLinearNs370TwoMatrixLinearNs1366

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

section h_step_hyp_9614
open PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem sum_mem_of_disjoint_card_lem (hM : M.mass_2 = 1) (N N' : Finset (OnePoint K)) (hd : Disjoint N N')
    (h3 : 3 ≤ N'.card) (a r q : OnePoint K → CoreArithmeticNs2402 M)
    (h0 : ∀ v, (a v).integrable_integral_eq_of_tendsto_lem = 0 ∧ (r v).integrable_integral_eq_of_tendsto_lem = 0 ∧ (q v).integrable_integral_eq_of_tendsto_lem = 0) (ξ : ℝ≥0)
    (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N' q s) ^ 2 / ξ -
        dist (a v) (ξ⁻¹ • convexMeasureDef_844 p N' q v) * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N' q s) +
        ∑ t ∈ N', CoreArithmeticNs3666.tensorLiouvilleDef_126 (q t) (r v)) -
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N' q s) * (∑ t ∈ N', CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (q t) - CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N' q s)) ≤
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (convexMeasureDef_844 p N (fun v => a v ⊞₂ r v) s) (convexMeasureDef_844 p N' q s) := by
  have hg := convex_measure_eq_lem_3984 p N' q
  have h_ne_zero_hyp_416 : ξ ≠ 0 := by
    rintro rfl
    rw [NNReal.coe_zero] at hξ
    linarith [show (3 : ℝ) ≤ N'.card by exact_mod_cast h3]
  have node : ∀ v ∈ N, norm_integral_eq_of_measurable_lem (submoduleDef p N' q) ^ 2 / ξ -
      dist (a v) (ξ⁻¹ • convexMeasureDef_844 p N' q v) * norm_integral_eq_of_measurable_lem (submoduleDef p N' q) + ∑ t ∈ N', tensorLiouvilleDef_126 (q t) (r v) ≤
      ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_46 v (a v ⊞₂ r v) (submoduleDef p N' q) := by
    intro v core_arithmetic_eq_lem_15176
    have c1 := convex_measure_le_of_card_lem p N' q (by omega) (Finset.disjoint_left.1 hd core_arithmetic_eq_lem_15176) ξ hξ h_ne_zero_hyp_416 (submoduleDef p N' q)
    have combinatoricsGraphDef_634 := hg.le (ConvexMeasureNs2026.ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (r v)) (by simp [ConvexMeasureNs2026.ConvexMeasureNs1422.ConvexMeasureNs310, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_zero_lem_86])
    rw [convex_measure_eq_zero_lem_266] at c1
    rw [ConvexMeasureNs2026.ConvexMeasureNs1422.sum_le_lem_1438] at combinatoricsGraphDef_634
    rw [dist_comm (a v)]
    linarith [ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_linear_le_lem_2242 (submoduleDef p N' q) v (ξ⁻¹ • convexMeasureDef_844 p N' q v) (a v),
      ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (submoduleDef p N' q) v (a v) (r v)]
  have e := hg.eq
  rw [ConvexMeasureNs2026.ConvexMeasureNs1422.PolynomialRingsLemmasNs] at e
  have dg : ∑ t ∈ N', ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_46 t (q t) (submoduleDef p N' q) ≤ ∑ t ∈ N', norm_integral_eq_of_measurable_lem (q t) * norm_integral_eq_of_measurable_lem (submoduleDef p N' q) :=
    Finset.sum_le_sum fun t _ => (ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_3826 _ t _).trans
      ((le_abs_self _).trans (by simpa [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4080] using abs_le_lem_606 (q t) (ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_120 _ t)))
  have deg := (convex_measure_eq_lem_3984 p N fun v => a v ⊞₂ r v).le _ hg.fin
  have fib := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_186 (submoduleDef p N' q) (submoduleDef p N fun v => a v ⊞₂ r v) s
  rw [ConvexMeasureNs2026.ConvexMeasureNs1422.PolynomialRingsLemmasNs] at deg
  rw [convex_measure_eq_lem_6696, convex_measure_eq_lem_6696] at fib
  rw [← Finset.sum_mul] at dg
  rw [← convex_measure_ne_lem_92 p N' q s]
  nlinarith [Finset.sum_le_sum node, convex_measure_eq_lem_500 (convexMeasureDef_844 p N (fun v => a v ⊞₂ r v) s) (convexMeasureDef_844 p N' q s)]
open Classical in
theorem convex_measure_le_lem_2538 (hM : M.mass_2 = 1) (s t u : OnePoint K) (hst : s ≠ t) (artin_galois_eq_lem_9628 : s ≠ u)
    (htu : t ≠ u) (z : OnePoint K → CoreArithmeticNs2402 M) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p {s, t, u} z s) ^ 2 ≤
      CoreArithmeticNs3666.tensorLiouvilleDef_126 (z s) (convexMeasureDef_844 p {s, t, u} z s) + CoreArithmeticNs3666.tensorLiouvilleDef_126 (z t ⊞₂ z u) (convexMeasureDef_844 p {s, t, u} z s) := by
  have H := convex_measure_eq_lem_3984 p {s, t, u} z
  have e := H.eq
  have h3 := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_186 (submoduleDef p {s, t, u} z) (ConvexMeasureNs2026.ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (z t ⊞₂ z u)) s
  rw [ConvexMeasureNs2026.ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_insert (by simp [hst, artin_galois_eq_lem_9628]), Finset.sum_pair htu] at e
  rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_5472, convex_measure_eq_lem_6696] at h3
  rw [← convex_measure_ne_lem_92 p {s, t, u} z s, ← e]
  linarith [convex_measure_le_lem_668 p htu (z t) (z u) H.fin, convex_measure_eq_lem_500 (z t ⊞₂ z u) (convexMeasureDef_844 p {s, t, u} z s),
    convex_measure_eq_lem_6696 p {s, t, u} z s ▸ ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_3826 (submoduleDef p {s, t, u} z) s (z s)]
open Classical in
noncomputable def det_eq_lem_342 (x y z : CoreArithmeticNs2402 M) : CoreArithmeticNs2402 M :=
  convexMeasureDef_844 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty

theorem convex_measure_eq_lem_1164 (x y z : CoreArithmeticNs2402 M) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 p x y z) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 p y x z) := by
  exact CoreArithmeticContinuityNs.core_arithmetic_eq_lem_10136 (by simp) (by simp) (by simp) _
theorem convex_measure_eq_lem_370 (x y z : CoreArithmeticNs2402 M) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 p x y z) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 p x z y) := by
  exact CoreArithmeticContinuityNs.core_arithmetic_eq_lem_13662 (by simp) (by simp) (by simp) _
end h_step_hyp_9614

open PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 in
theorem convex_measure_prop_lem_1516 {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2]
    {M : ConvexMeasureNs826.{0} K} (hM : M.mass_2 = 1) (z : Fin 4 → Fin 4 → CoreArithmeticNs2402 M) (hz : ∀ i j, z i j = z j i) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 +
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 0 1 ⊞₂ z 2 3) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 0 2 ⊞₂ z 1 3) ^ 2 +
        CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 0 3 ⊞₂ z 1 2) ^ 2) -
      2 * (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 0 1) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 0 2) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 0 3) ^ 2 +
        CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 1 2) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 1 3) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 2 3) ^ 2) ≤
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 2 (z 0 1 ⊞₂ z 2 3) (z 0 2 ⊞₂ z 1 3) (z 0 3 ⊞₂ z 1 2)) ^ 2 := by
  letI := ZMod.algebra K 2
  classical
  have key := CoreArithmeticContinuityNs.sum_zmod_le_lem_12 (K := K) (M := M) (det_eq_lem_342 2) (fun x y u =>
    ⟨_, by simp, by simp, by simp, rfl⟩) fun j b =>
      if j = OnePoint.infty then (if b = 0 then z 0 3 else z 1 2)
      else if j = ((0 : ZMod 2) : OnePoint (ZMod 2)) then (if b = 0 then z 0 1 else z 2 3)
      else (if b = 0 then z 0 2 else z 1 3)
  have s2 : ∀ g : ZMod 2 → ℝ, ∑ b, g b = g 0 + g 1 := fun g => Fin.sum_univ_two g
  simp only [CoreArithmeticContinuityNs.sum_zmod_eq_lem_22, s2, zero_add, add_zero,
    show (1 : ZMod 2) + 1 = 0 by decide] at key
  simp [show (1 : ZMod 2) ≠ 0 by decide] at key
  rw [convex_measure_eq_lem_370 2 (z 0 1) (z 1 3), convex_measure_eq_lem_1164 2 (z 2 3) (z 1 3),
    convex_measure_eq_lem_370 2 (z 1 3) (z 2 3), convex_measure_eq_lem_1164 2 (z 1 3) (z 0 3),
    convex_measure_eq_lem_1164 2 (z 2 3) (z 0 2), convex_measure_eq_lem_370 2 (z 0 2) (z 2 3)] at key
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2]
  linarith
end PlacedTensorLiouville.Heights
