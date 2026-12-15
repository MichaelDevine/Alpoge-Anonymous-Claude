module

public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart3
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart5
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart10
public import Proofs.ConvexMeasure.AnalyticZeroFreeAdd
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs440

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private theorem convex_measure_le_lem_3818 (β : ℝ) (r : ℕ) (l : Fin (convexMeasureDef_68 β r + 1)) : convexMeasureDef_380 β r l ≤ 1 := by
  unfold convexMeasureDef_380 convexMeasureDef_276
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr (by omega)

private def convexMeasureDef_788 {sc : CoreArithmeticNs3364} {Q : ℕ} [NeZero Q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc Q a) (c : ℝ≥0)
    (hc : c ≤ 1) : w.ConvexMeasureNs1206 sc Q (fun m μ => c * a m μ) where
  Y X := c • J.Y X
  eqv := (ConvexMeasureNs1988.smul c J.toArtinGaloisNs814.toConvexMeasureNs1988).eqv
  mean := (ConvexMeasureNs1988.smul c J.toArtinGaloisNs814.toConvexMeasureNs1988).mean
  fix := (ConvexMeasureNs1988.smul c J.toArtinGaloisNs814.toConvexMeasureNs1988).fix
  approx X hX := w.convex_measure_prop_lem_1710 (J.approx X hX) hc (by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844])
  names X hX := by
    have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, w.combinatorics_graph_eq_of_prime_zmod_lem_6 P J.convex_measure_eq_lem_2594 c hE.1, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact (mul_le_of_le_one_left dist_nonneg hc').trans (hP E hE)
  convex_measure_eq_lem_2594 := J.convex_measure_eq_lem_2594.smul c
  le_one m μ := (mul_le_of_le_one_left (by positivity) hc).trans (J.le_one m μ)
  supp m μ h := J.supp m μ fun h0 => h (by rw [h0, mul_zero])
  hat := J.hat
  log_le_fld_12 := J.log_le_fld_12

private theorem convex_measure_prop_lem_1758 {sc : CoreArithmeticNs3364} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q : ℕ}
    [NeZero Q] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc Q (st α))
    (X : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) (hX : MatrixLinearNs1134 X) :
    (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X =
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun x : ArtinGaloisNs1314 Φ β r =>
        (convexMeasureDef_788 (J x.1) (convexMeasureDef_380 β r x.2) (convex_measure_le_lem_3818 β r x.2)).toArtinGaloisNs814.toConvexMeasureNs1988).Y X := by
  classical
  have h_step_hyp_31624 : ∀ x : ArtinGaloisNs1314 Φ β r, MatrixLinearNs1134 fun o => X o x := fun x => convex_measure_prop_of_zmod_lem_206 (X := fun x o => X o x) hX x
  have hind : CombinatoricsGraphNs454 fun (x : ArtinGaloisNs1314 Φ β r) (o : towerBound) => X o x := (convex_measure_iff_lem_316.mp hX).2
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 hind
    (x := fun x : ArtinGaloisNs1314 Φ β r => convexMeasureDef_380 β r x.2 • (J x.1).Y fun o => X o x) fun x =>
      ⟨convex_measure_eq_lem_3976 ((convexMeasureDef_788 (J x.1) (convexMeasureDef_380 β r x.2) (convex_measure_le_lem_3818 β r x.2)).mean _ (h_step_hyp_31624 x)),
        (convexMeasureDef_788 (J x.1) (convexMeasureDef_380 β r x.2) (convex_measure_le_lem_3818 β r x.2)).fix _ (h_step_hyp_31624 x)⟩
  show core_arithmetic_prop_lem_1546 Finset.univ (fun l => convexMeasureDef_380 β r l • core_arithmetic_prop_lem_1546 Finset.univ fun α => (J α).Y fun o => X o (α, l)) =
    core_arithmetic_prop_lem_1546 Finset.univ fun x : ArtinGaloisNs1314 Φ β r => convexMeasureDef_380 β r x.2 • (J x.1).Y fun o => X o x
  rw [core_arithmetic_eq_lem_7622 hK _ hmem]
  simp only [combinatorics_graph_eq_lem_4698]

theorem convex_measure_prop_of_log_card_lem_4 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}
    {Q : ℕ} [NeZero Q] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc Q (st α))
    (hM : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {S : ℝ} (hS : Fintype.card (ArtinGaloisNs1314 Φ β r) * Real.log Q ≤ S) :
    TensorLiouvilleNs16 (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) S 8
      (ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) := by
  classical
  have hS' : ∑ _x : ArtinGaloisNs1314 Φ β r, Real.log ((fun _ : ArtinGaloisNs1314 Φ β r => Q) _x) ≤ S := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hS
  have absDef_164 := ConvexMeasureNs1482.card_eq_of_log_lem_6 hT hM (Q := fun _ : ArtinGaloisNs1314 Φ β r => Q) (fun _ => h_step_hyp_55370)
    (fun x : ArtinGaloisNs1314 Φ β r => convexMeasureDef_788 (J x.1) (convexMeasureDef_380 β r x.2) (convex_measure_le_lem_3818 β r x.2)) hS'
  intro X X' hX hX' τ h_le_hyp_8702 hτ1 hpr
  rw [convex_measure_prop_lem_1758 J X hX, convex_measure_prop_lem_1758 J X' hX']
  exact absDef_164 X X' hX hX' τ h_le_hyp_8702 hτ1 hpr

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs440
