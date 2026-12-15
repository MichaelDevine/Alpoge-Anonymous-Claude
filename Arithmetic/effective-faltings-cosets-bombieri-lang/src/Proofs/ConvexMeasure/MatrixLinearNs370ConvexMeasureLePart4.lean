module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIndep
import Proofs.CoreArithmetic.CoreArithmeticConeNs2ConeTendstoEq538

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 CoreArithmeticConeNs2
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → CoreArithmeticNs2402 M) (s : OnePoint K)
theorem convex_measure_le_lem_4202 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (s') :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N (fun v => d.convexMeasureDef_370 (z v)) s') := by
  have smul : ∀ (c : ℝ≥0) x, d.convexMeasureDef_370 (c • x) = c • d.convexMeasureDef_370 x := FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ _ _
  have cont : Continuous d.convexMeasureDef_370 := (FilteredRingGrading.convex_measure_eq_lem_5148 _ (d.matrix_linear_eq_lem_8036 Unit) (d.convex_measure_eq_lem_4392 Unit)).continuous
  have lim := tendsto_eq_lem_78 p N (fun v _ => (cont.tendsto _).comp (tendsto_eq_lem_188 p (z v))) s'
  refine le_of_tendsto_of_tendsto' ((tendsto_eq_lem_438 p N z s).dist tendsto_const_nhds)
    (lim.dist tendsto_const_nhds) fun f => ?_
  obtain ⟨D, hD⟩ := tendsto_exists_lem_16 p N f z
  obtain ⟨D', hD'⟩ := core_arithmetic_exists_lem_1176 p N f (y := fun v => d.convexMeasureDef_370 (convexMeasureDef_462 p f (z v))) fun v _ =>
    ⟨_, smul _ _ ▸ core_arithmetic_prop_lem_1526 d (core_arithmetic_le_lem_2986 p f (z v))⟩
  have level := convex_measure_le_lem_3352 d D D' (hD'.g.trans hD.g.symm) (fun v => by rw [hD'.z, hD.z, smul]) _ _
    (convex_measure_ne_zero_lem_80 (matrix_linear_exists_of_poly_lem p f s)) (convex_measure_ne_zero_lem_80 (matrix_linear_exists_of_poly_lem p f s'))
  rw [hD.fib, hD'.fib, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884] at level
  exact le_of_mul_le_mul_left level (NNReal.coe_pos.2 (tendsto_prime_ne_zero_lem p f).bot_lt)
theorem convex_measure_prop_lem_498 {n n' : CoreArithmeticNs2402 M} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) :
    FilteredRingGrading.WittSubspacePointsNs4 n n' (convexMeasureDef_844 p N z s) :=
  have abs_le_lem_984 := hn.abs_subset_lem_22
  core_arithmetic_mem_of_card_lem p N (𝒟 := {S | FilteredRingGrading.ConvexMeasureShiftNs2 n n' S}) abs_le_lem_984.2.1 abs_le_lem_984.1 abs_le_lem_984.2.2.2.2 (convex_measure_prop_lem_228 n n' hn) hk s
private theorem sum_mem_lem_1306 {n n' : CoreArithmeticNs2402 M} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) (f : ℕ)
    (m : OnePoint K → ℕ) :
    convexMeasureDef_844 p N (fun v => convexMeasureDef_462 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • convexMeasureDef_462 p f n) s =
      convexMeasureDef_844 p N (fun v => convexMeasureDef_462 p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • convexMeasureDef_462 p f n := by
  obtain ⟨c, -, hc, polynomial_rings_prop_lem_2038⟩ := convex_measure_eq_lem_7418 hn (inv_ne_zero (tendsto_prime_ne_zero_lem p f)) 0 (p ^ f * f)
  rw [inv_inv, FilteredRingGrading.convex_measure_eq_lem_2798, ← convex_measure_le_lem_3772] at hc
  have abs_le_lem_984 := hn.abs_subset_lem_22
  have mult : ∀ t : ℝ≥0, (p : ℝ≥0) ^ (f + f) • (t / p ^ f) • convexMeasureDef_462 p f n = t • c.z := fun t => by
    rw [hc, smul_smul, smul_smul, pow_add, mul_assoc, mul_div_cancel₀ _ (tendsto_prime_ne_zero_lem p f), mul_comm]
  have int : ∀ v, ConvexMeasureNs836 ((p : ℝ≥0) ^ (f + f) • convexMeasureDef_462 p f (z v)) (p ^ f * (p ^ f * f)) := fun v => by
    simpa only [pow_add, mul_smul, Nat.cast_pow] using (core_arithmetic_le_lem_2986 p f (z v)).smul (p ^ f)
  obtain ⟨D, hD⟩ := core_arithmetic_exists_lem_1176 p N (f + f) (y := fun v => convexMeasureDef_462 p f (z v)) fun v _ => ⟨_, int v⟩
  obtain ⟨D', hD'⟩ := core_arithmetic_exists_lem_1176 p N (f + f)
    (y := fun v => convexMeasureDef_462 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • convexMeasureDef_462 p f n) fun v _ =>
      ⟨_, by rw [convex_measure_eq_lem_5054, mult]; exact (int v).box (c.int.smul _)⟩
  have IsConvexMeasureExistsPred58 : ∀ v, FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (D.z v) := fun v a => by
    rw [hD.z, FilteredRingGrading.convex_measure_eq_lem_7182 (tendsto_prime_ne_zero_lem p _)]
    exact polynomial_rings_prop_lem_2038 _ (core_arithmetic_mem_lem_1242 p (𝒟 := {S | FilteredRingGrading.ConvexMeasureShiftNs2 n n' S}) abs_le_lem_984.2.1 abs_le_lem_984.1 (hk _ (core_arithmetic_exists_of_card_lem_6 N v)) f _)
  have level := sum_eq_lem_310 c D D' (hD'.g.trans hD.g.symm) IsConvexMeasureExistsPred58 (fun v => m (coreArithmeticDef_22 N v))
    (fun v => by rw [hD'.z, hD.z, convex_measure_eq_lem_5054, mult]) _ (convex_measure_ne_zero_lem_80 (matrix_linear_exists_of_poly_lem p (f + f) s))
  rw [hD.fib, hD'.fib, sum_mem_lem_1292 N m, ← mult, ← convex_measure_eq_lem_5054, Nat.cast_sum, Finset.sum_div] at level
  exact tendsto_eq_lem_538 (tendsto_prime_ne_zero_lem p _) level
theorem sum_mem_lem_820 {n n' : CoreArithmeticNs2402 M} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) (a : OnePoint K → ℝ≥0) :
    convexMeasureDef_844 p N (fun v => z v ⊞₂ a v • n) s = convexMeasureDef_844 p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have left := tendsto_eq_lem_78 p N
    (fun v _ => tendsto_eq_lem_238 (tendsto_eq_lem_188 p (z v)) (tendsto_eq_lem_180 (tendsto_eq_of_prime_lem_4 p (a v)) (tendsto_eq_lem_188 p n))) s
  have right := tendsto_eq_lem_238 (tendsto_eq_lem_438 p N z s)
    (tendsto_eq_lem_180 (tendsto_finsetSum N fun v _ => tendsto_eq_of_prime_lem_4 p (a v)) (tendsto_eq_lem_188 p n))
  exact tendsto_nhds_unique left (right.congr fun f => (sum_mem_lem_1306 p N z s hn hk f _).symm)
theorem convex_measure_eq_lem_1072 {𝒰 𝒰' : Set (AbelianHeightsNs22 M)} (h : Indep 𝒰 𝒰') (hz : ∀ v ∈ N, ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 𝒰' Unit ((z' v).step a)) :
    convexMeasureDef_844 p N (fun v => z v ⊞₂ z' v) s = convexMeasureDef_844 p N z s ⊞₂ convexMeasureDef_844 p N z' s := by
  refine tendsto_nhds_unique
    (tendsto_eq_lem_78 p N (fun v _ => tendsto_eq_lem_238 (tendsto_eq_lem_188 p (z v)) (tendsto_eq_lem_188 p (z' v))) s)
    ((tendsto_eq_lem_238 (tendsto_eq_lem_438 p N z s) (tendsto_eq_lem_438 p N z' s)).congr fun f => ?_)
  obtain ⟨E, hE⟩ := tendsto_exists_lem_16 p N f z
  obtain ⟨E', h_exp_le_hyp_114⟩ := tendsto_exists_lem_16 p N f z'
  obtain ⟨E'', h_step_hyp_398⟩ := core_arithmetic_exists_lem_1176 p N f (y := fun v => convexMeasureDef_462 p f (z v) ⊞₂ convexMeasureDef_462 p f (z' v)) fun v _ =>
    ⟨_, by rw [convex_measure_eq_lem_5054]; exact (core_arithmetic_le_lem_2986 p f _).box (core_arithmetic_le_lem_2986 p f _)⟩
  have IsCombinatoricsGraphIffPred16 : ∀ {𝒱 : Set (AbelianHeightsNs22 M)} {y : CoreArithmeticNs2402 M}, (∀ a, CoreArithmeticNs170.ConvexMeasureNs104 𝒱 Unit (y.step a)) →
      ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 𝒱 Unit (((p : ℝ≥0) ^ f • convexMeasureDef_462 p f y).step a) := fun hy a => by
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 (tendsto_prime_ne_zero_lem p _)]
    exact core_arithmetic_mem_lem_1242 p (𝒟 := {A | CoreArithmeticNs170.ConvexMeasureNs104 _ Unit A}) (CoreArithmeticNs170.ConvexMeasureNs104.top _) (.bot _) hy f _
  have level := ConvexMeasureNs2026.add h E E' E'' (fun v => hE.z v ▸ IsCombinatoricsGraphIffPred16 (hz _ (core_arithmetic_exists_of_card_lem_6 N v)))
    (fun v => h_exp_le_hyp_114.z v ▸ IsCombinatoricsGraphIffPred16 (hz' _ (core_arithmetic_exists_of_card_lem_6 N v))) ⟨h_exp_le_hyp_114.g.trans hE.g.symm, h_step_hyp_398.g.trans hE.g.symm⟩
    (fun v => by rw [h_step_hyp_398.z, hE.z, h_exp_le_hyp_114.z, convex_measure_eq_lem_5054]) _ (convex_measure_ne_zero_lem_80 (matrix_linear_exists_of_poly_lem p f s))
  rw [hE.fib, h_exp_le_hyp_114.fib, h_step_hyp_398.fib, ← convex_measure_eq_lem_5054] at level
  exact (tendsto_eq_lem_538 (tendsto_prime_ne_zero_lem p _) level).symm
end PlacedTensorLiouville.MatrixLinearNs370
