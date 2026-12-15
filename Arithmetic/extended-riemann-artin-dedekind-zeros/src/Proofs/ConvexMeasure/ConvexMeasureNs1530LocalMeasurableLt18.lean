module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs1530ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1400MeasurableLt
import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNs2144
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.ConvexMeasure.ConvexMeasureNs344ConeConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1530
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

section Local

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

private theorem measurable_lt_lem_18 {f : ℝ → ℕ} (hfm : Measurable f) (matrix_eq_lem_224 : ∀ μ, f μ ≤ n) : AnalyticZeroFree.ConvexMeasureNs1910 n (IsSaturated.propIndicator f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSaturated.propIndicator
    exact Measurable.ite (measurableSet_lt measurable_const hfm) measurable_const measurable_const
  · unfold IsSaturated.propIndicator
    split_ifs <;> simp
  · unfold IsSaturated.propIndicator
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := matrix_eq_lem_224 μ
    simp only [IsSaturated.propIndicator, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem convex_measure_prop_of_measurable_lem_84 {f : ℝ → ℕ} (hfm : Measurable f) (matrix_eq_lem_224 : ∀ μ, f μ ≤ n) {q : ℕ} (c : Fin (q + 1) → ℕ)
    (t : ℝ≥0) : IsConvexMeasureEqPred56 n (t • IsSaturated.zmodDef_272 c f) := fun i => by
  have : (t • IsSaturated.zmodDef_272 c f) i = (t * (c i : ℝ≥0)) • IsSaturated.propIndicator f := by
    funext j μ
    simp [IsSaturated.zmodDef_272, nsmul_eq_mul, mul_assoc]
  rw [this]
  exact combinatorics_graph_eq_lem_3096 (measurable_lt_lem_18 hfm matrix_eq_lem_224) _

private theorem convex_measure_eq_of_zmod_lem_484 {q : ℕ} {a : AbsAbsStruct q} (ha : IsConvexMeasureEqPred56 n a) (g : convexMeasureDef_312) {E : towerBound → Fin (q + 1) → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 E) (u : Node2) : g • IsAbsZmodPropPred8 S n a E u = IsAbsZmodPropPred8 S n a (convex_measure_eq_lem_1760 g E) u := by
  cases u with
  | none => exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S (fun i => ha _)).eqv g E hE
  | some w => exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S ha).eqv g _ (MatrixLinearNs532.zmod_eq_lem_1144 hE _)

private theorem convex_measure_prop_of_measurable_lem_48 {ϖ : ℝ≥0} {f : ℝ → ℕ} (hfm : Measurable f) (matrix_eq_lem_224 : ∀ μ, f μ ≤ n) (m k : ℕ) :
    Eqv (IsSaturated.core_arithmetic_eq_lem_134 S n ϖ m k f) := by
  intro g E hE
  have hT₁ := convex_measure_prop_of_measurable_lem_84 hfm matrix_eq_lem_224 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) ϖ
  have hT₃ := convex_measure_prop_of_measurable_lem_84 hfm matrix_eq_lem_224 (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) ϖ
  unfold IsSaturated.core_arithmetic_eq_lem_134
  rw [smul_comm g ϖ⁻¹, abs_mem_of_zmod_lem_2]
  refine congrArg (fun z => ϖ⁻¹ • zmodDef_6 p (IsSaturated.primeDef_168 p) z (Node2.IsSubmoduleIffPred p (some 0))) (funext fun v => ?_)
  unfold IsSaturated.primeDef_210
  split_ifs
  · exact convex_measure_eq_of_zmod_lem_484 S hT₃ g hE _
  · exact convex_measure_eq_of_zmod_lem_484 S hT₁ g hE _
  · exact convex_measure_eq_of_zmod_lem_484 S hT₁ g hE _

end Local

theorem convex_measure_le_lem_912 (g : CoreArithmeticNs2422) {f : ℕ → ℕ} {n : ℕ} (matrix_eq_lem_224 : ∀ i, f i ≤ n) (μ : ℝ) : absSumZmodDef g f μ ≤ n := by
  have hdisj : ∀ i j : ℕ, ∀ μ, μ ∈ g.absDef_114 i → μ ∈ g.absDef_114 j → i = j := by
    intro i j μ hi hj
    by_contra coeff_ne_zero_of_val_lem
    rcases Nat.lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · have h1 : g.β * Real.exp ((i + 1 : ℕ) * g.η) ≤ g.β * Real.exp (j * g.η) := by
        gcongr
        · exact g.val_fld_5168.le
        · exact g.val_fld_6058.le
        · exact_mod_cast h
      have := hi.2
      have := hj.1
      push_cast at h1
      linarith
    · have h1 : g.β * Real.exp ((j + 1 : ℕ) * g.η) ≤ g.β * Real.exp (i * g.η) := by
        gcongr
        · exact g.val_fld_5168.le
        · exact g.val_fld_6058.le
        · exact_mod_cast h
      have := hj.2
      have := hi.1
      push_cast at h1
      linarith
  unfold absSumZmodDef
  by_cases hex : ∃ i ∈ Finset.range g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i, h_step_hyp_53404, hμ⟩ := hex
    rw [Finset.sum_eq_single_of_mem i h_step_hyp_53404 fun j _ hji => if_neg fun h_log_height_le_hyp_6 => hji (hdisj j i μ h_log_height_le_hyp_6 hμ)]
    rw [if_pos hμ]
    exact matrix_eq_lem_224 i
  · push_neg at hex
    rw [Finset.sum_eq_zero fun i hi => if_neg (hex i hi)]
    exact Nat.zero_le _

theorem measurable_prime_le_lem_4 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) : Measurable (absSumZmodDef g f) := by
  unfold absSumZmodDef
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite measurableSet_Ioc measurable_const measurable_const

theorem convex_measure_prop_of_prime_lem_22 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : CoreArithmeticNs2422) {f : ℕ → ℕ} (matrix_eq_lem_224 : ∀ i, f i ≤ n)
    (P : Nat.Primes) : Eqv (primeZmodDef_58 (w := w) n ϖ m k g f P) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [primeZmodDef_58, dif_pos h]
    exact convex_measure_prop_of_measurable_lem_48 (w.sys P h) (measurable_prime_le_lem_4 g f) (convex_measure_le_lem_912 g matrix_eq_lem_224) m k γ _ (convex_measure_eq_of_zmod_lem_340 hE)
  · simp only [primeZmodDef_58, dif_neg h]
    exact convex_measure_eq_zero_lem_972 γ

theorem zmod_le_of_prime_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} (n m : ℕ) (hmn : m ≤ n) (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 : ℕ) (P : Nat.Primes) :
    Eqv (fun E : towerBound → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) => if h : 7 ≤ (P : ℕ) then
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h) n (fun i => (5 * m : ℝ≥0) • MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), i))
        (fun o i => E o ((), i)) else (0 : (w.core P).W'.M.F)) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [dif_pos h]
    exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 (w.sys P h) fun i => combinatorics_graph_eq_lem_3096 (convex_measure_prop_lem_356 g hmn i₀ kl val_fld_1420 _) _).eqv γ _
      (convex_measure_eq_of_zmod_lem_340 hE)
  · simp only [dif_neg h]
    exact convex_measure_eq_zero_lem_972 γ

end ArtinDedekindLSeries.Full.ConvexMeasureNs1530
