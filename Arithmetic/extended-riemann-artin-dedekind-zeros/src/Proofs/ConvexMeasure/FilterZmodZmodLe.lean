module
public import Proofs.CoreArithmetic.FilterZmod308
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1488ConvexMeasureZmod
public import Proofs.ConvexMeasure.FilterConvexMeasure226
public import Proofs.ConvexMeasure.ConvexMeasureNs198ZmodEqMeasurable
public import Proofs.ConvexMeasure.ConvexMeasureNs198ConvexMeasureMeasurable
public import Proofs.ConvexMeasure.ConvexMeasureNs198ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}

def IsZmodZmodLePred4 {κ : ℕ} (core_arithmetic_eq_of_matrix_lem_476 : ℝ≥0) (𝒥 : Set ℝ) (Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)) : W.M.F :=
  zmodDef_6 p (zmodDef_308 p) (fun x => core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
    IsAbsZmodPropPred8 S n ((core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal) • convexMeasureDef_56 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
      (fun ω => Z ω k) (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x))) (Node2.IsSubmoduleIffPred p (some 0))

theorem convex_measure_prop_of_measurable_zmod_lem_6 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (h_step_hyp_47686 : 20 / ε < p) {core_arithmetic_eq_of_matrix_lem_476 : ℝ≥0} (h_step_hyp_24042 : 1 ≤ core_arithmetic_eq_of_matrix_lem_476)
    {𝒥 : Set ℝ} (h_measurable_hyp_16 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) (core_arithmetic_eq_of_matrix_lem_476 : ℝ) ⊆ 𝒥) (h_step_hyp_47430 : 𝒥 ⊆ matrix_linear_eq_lem_80 p)
    {sg : AbsAbsStruct r} (hsg : IsConvexMeasureEqPred56 n sg) (matrix_linear_le_lem_662 : ∀ i j μ, sg i j μ = 0 ∨ sg i j μ = 1)
    (hhi : ∀ (i : Fin (r + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) / 2) core_arithmetic_eq_of_matrix_lem_476 → (i : ℕ) + j < r →
      1 ≤ sg i j μ)
    (hlo : ∀ (i : Fin (r + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) / 2) → j < r →
      1 ≤ sg i j μ)
    {x' : W.M.F} (hfix : ConvexMeasureConeNs2 Z x')
    (hx' : ∀ t : AbsAbsStruct r, IsConvexMeasureEqPred56 n t → (∀ i j μ, t i j μ ≤ 1) → ∀ u : Node2,
      tensorLiouvilleDef_126 (IsZmodZmodLePred4 S core_arithmetic_eq_of_matrix_lem_476 𝒥 Z) (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => IsAbsZmodPropPred8 S n t (fun ω => Z ω k) u) -
               core_arithmetic_eq_of_matrix_lem_476 * r * κ * sumPrimeDef_8 p n t ≤
        tensorLiouvilleDef_126 x' (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => IsAbsZmodPropPred8 S n t (fun ω => Z ω k) u)) :
    κ * (ArtinGaloisNs2082 r : ℝ) * core_arithmetic_eq_of_matrix_lem_476 * (artinGaloisDef_1432 - ε) ≤
      tensorLiouvilleDef_126 x' (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => IsAbsZmodPropPred8 S n sg (fun ω => Z ω k) (some 0)) := by
  classical
  have h_step_hyp_59522 : (1 : ℝ) ≤ core_arithmetic_eq_of_matrix_lem_476 := by exact_mod_cast h_step_hyp_24042
  have h_step_hyp_61754 : (0 : ℝ) < core_arithmetic_eq_of_matrix_lem_476 := by linarith
  obtain ⟨E, hmeas, hsum⟩ := ConvexMeasureNs198.convex_measure_ne_zero_lem_190 hε h_step_hyp_61754
  let one : Fin 3 → ℤ := fun _ => 1
  let T : (Fin 3 → ℤ) → AbsAbsStruct r := fun e =>
    if e = one then ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e) else ConvexMeasureNs198.convexMeasureDef_524 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e)
  have hH : ∀ U : Set ℝ, MeasurableSet U → IsConvexMeasureEqPred56 n (ConvexMeasureNs198.convexMeasureDef_828 r U) := fun U hU i =>
    ConvexMeasureNs198.convex_measure_lt_of_measurable_lem (by omega) hU
  have hL : ∀ U : Set ℝ, MeasurableSet U → IsConvexMeasureEqPred56 n (ConvexMeasureNs198.convexMeasureDef_524 r U) := fun U hU _ =>
    ConvexMeasureNs198.convex_measure_lt_of_measurable_lem hrn hU
  have h_step_hyp_49092 : ∀ e, IsConvexMeasureEqPred56 n (T e) := by
    intro e
    by_cases he : e = one
    · have hT : T e = ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e) := if_pos he
      rw [hT]; exact hH _ (hmeas e)
    · have hT : T e = ConvexMeasureNs198.convexMeasureDef_524 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e) := if_neg he
      rw [hT]; exact hL _ (hmeas e)
  have h_step_hyp_50300 : ∀ e, (κ : ℝ) * (ArtinGaloisNs2082 r : ℝ) * core_arithmetic_eq_of_matrix_lem_476 * (∫ μ in ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e, PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) / μ) ≤
      tensorLiouvilleDef_126 x' (ConvexMeasureNs198.zmodDef_124 S n (T e) Z (some 0)) := by
    intro e
    have h_val_hyp_138 : ∀ i j μ, ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e) i j μ ≤ 1 := fun i j μ =>
      ConvexMeasureNs198.measurable_le_lem_40 _ _ j μ
    by_cases he : e = one
    · have hT : T e = ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e) := if_pos he
      rw [hT]
      have h_subset_hyp_82 : ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e ⊆ Set.Ioc ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) / 2) core_arithmetic_eq_of_matrix_lem_476 := by
        rw [he]; exact ConvexMeasureNs198.convex_measure_subset_lem_8 h_step_hyp_61754
      have h1 : (core_arithmetic_eq_of_matrix_lem_476 : ℝ) * r * κ * sumPrimeDef_8 p n (ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e)) +
          κ * (ArtinGaloisNs2082 r : ℝ) * core_arithmetic_eq_of_matrix_lem_476 * (∫ μ in ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e, PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) / μ) ≤
          tensorLiouvilleDef_126 (IsZmodZmodLePred4 S core_arithmetic_eq_of_matrix_lem_476 𝒥 Z) (ConvexMeasureNs198.zmodDef_124 S n (ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e)) Z (some 0)) :=
        ConvexMeasureNs198.convex_measure_prop_of_measurable_zmod_lem_12 S hW hp hrp hn hrn IsConvexMeasureExistsPred82 hε hε' h_step_hyp_47686 h_step_hyp_24042 h_measurable_hyp_16 hsub h_step_hyp_47430 (hmeas e) h_subset_hyp_82
          (fun μ hμ => hμ.2.2)
      have h2 : tensorLiouvilleDef_126 (IsZmodZmodLePred4 S core_arithmetic_eq_of_matrix_lem_476 𝒥 Z) (ConvexMeasureNs198.zmodDef_124 S n (ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e)) Z (some 0)) -
          (core_arithmetic_eq_of_matrix_lem_476 : ℝ) * r * κ * sumPrimeDef_8 p n (ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e)) ≤
          tensorLiouvilleDef_126 x' (ConvexMeasureNs198.zmodDef_124 S n (ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e)) Z (some 0)) :=
        hx' _ (hH _ (hmeas e)) h_val_hyp_138 (some 0)
      linarith
    · have hT : T e = ConvexMeasureNs198.convexMeasureDef_524 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e) := if_neg he
      rw [hT]
      have h_lt_hyp_214 : ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e ⊆ Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) (2 / 5 * core_arithmetic_eq_of_matrix_lem_476) := ConvexMeasureNs198.convex_measure_subset_lem_4 h_step_hyp_61754 he
      obtain ⟨t, ht⟩ := ConvexMeasureNs198.convex_measure_prop_of_measurable_zmod_lem S hW hp hrp hn hrn IsConvexMeasureExistsPred82 hε hε' h_step_hyp_47686 h_step_hyp_24042 h_measurable_hyp_16 hsub h_step_hyp_47430
        (hmeas e) h_lt_hyp_214 (fun μ hμ => hμ.2.1) (fun μ hμ => hμ.2.2)
      have h1 : (core_arithmetic_eq_of_matrix_lem_476 : ℝ) * r * κ * sumPrimeDef_8 p n (ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e)) +
          κ * (ArtinGaloisNs2082 r : ℝ) * core_arithmetic_eq_of_matrix_lem_476 * (∫ μ in ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e, PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) / μ) ≤
          tensorLiouvilleDef_126 (IsZmodZmodLePred4 S core_arithmetic_eq_of_matrix_lem_476 𝒥 Z) (ConvexMeasureNs198.zmodDef_124 S n (ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e)) Z t) := ht
      have h2 : tensorLiouvilleDef_126 (IsZmodZmodLePred4 S core_arithmetic_eq_of_matrix_lem_476 𝒥 Z) (ConvexMeasureNs198.zmodDef_124 S n (ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e)) Z t) -
          (core_arithmetic_eq_of_matrix_lem_476 : ℝ) * r * κ * sumPrimeDef_8 p n (ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e)) ≤
          tensorLiouvilleDef_126 x' (ConvexMeasureNs198.zmodDef_124 S n (ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e)) Z t) :=
        hx' _ (hH _ (hmeas e)) h_val_hyp_138 t
      have hle : ∀ i j μ, ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e) i j μ ≤ AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e) j μ := by
        intro i j μ
        by_cases h1 : j < r - (i : ℕ)
        · have h2 : j < r := lt_of_lt_of_le h1 (Nat.sub_le _ _)
          simp [ConvexMeasureNs198.convexMeasureDef_828, AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem, ite_apply, h1, h2]
        · simp [ConvexMeasureNs198.convexMeasureDef_828, AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem, ite_apply, h1]
      have h3 : tensorLiouvilleDef_126 x' (ConvexMeasureNs198.zmodDef_124 S n (ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e)) Z t) ≤
          tensorLiouvilleDef_126 x' (ConvexMeasureNs198.zmodDef_124 S n (ConvexMeasureNs198.convexMeasureDef_524 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e)) Z (some 0)) :=
        ConvexMeasureNs198.convex_measure_le_of_zmod_lem_4 S IsConvexMeasureExistsPred82 (hH _ (hmeas e)) (ConvexMeasureNs198.convex_measure_lt_of_measurable_lem hrn (hmeas e)) hle t IsConvexMeasureExistsPred82.1 hfix
      linarith
  have hab : ∀ i j, ∀ μ ∈ matrix_linear_eq_lem_80 p, (∑ e ∈ E, T e) i j μ ≤ sg i j μ := by
    intro i j μ _
    simp only [Finset.sum_apply]
    have witt_subspace_eq_zero_lem_174 : ∀ e, e ≠ ev (μ / core_arithmetic_eq_of_matrix_lem_476) → T e i j μ = 0 := by
      intro e he
      have hm : μ ∉ ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e := fun h => he h.2.1.symm
      dsimp only [T]
      split_ifs <;> simp [ConvexMeasureNs198.convexMeasureDef_828, ConvexMeasureNs198.convexMeasureDef_524, AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem, ite_apply, Pi.zero_apply, Set.indicator_of_notMem hm]
    have h_step_hyp_13806 : T (ev (μ / core_arithmetic_eq_of_matrix_lem_476)) i j μ ≤ sg i j μ := by
      by_cases hm : μ ∈ ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 (ev (μ / core_arithmetic_eq_of_matrix_lem_476))
      · by_cases he : ev (μ / core_arithmetic_eq_of_matrix_lem_476) = one
        · have hT : T (ev (μ / core_arithmetic_eq_of_matrix_lem_476)) = ConvexMeasureNs198.convexMeasureDef_828 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 (ev (μ / core_arithmetic_eq_of_matrix_lem_476))) := if_pos he
          rw [hT]
          have hs : ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 (ev (μ / core_arithmetic_eq_of_matrix_lem_476)) ⊆ Set.Ioc ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) / 2) core_arithmetic_eq_of_matrix_lem_476 := by
            rw [he]; exact ConvexMeasureNs198.convex_measure_subset_lem_8 h_step_hyp_61754
          have hμ := hs hm
          simp only [ConvexMeasureNs198.convexMeasureDef_828, AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem, ite_apply, Pi.zero_apply]
          split_ifs with hj
          · simp only [Set.indicator_of_mem hm, Pi.one_apply]
            exact hhi i j μ hμ (by omega)
          · exact zero_le
        · have hT : T (ev (μ / core_arithmetic_eq_of_matrix_lem_476)) = ConvexMeasureNs198.convexMeasureDef_524 r (ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 (ev (μ / core_arithmetic_eq_of_matrix_lem_476))) := if_neg he
          rw [hT]
          have hs := ConvexMeasureNs198.convex_measure_subset_lem_4 (ε := ε) h_step_hyp_61754 he hm
          have hμ : μ ∈ Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) / 2) := ⟨hs.1, by linarith [hs.2]⟩
          simp only [ConvexMeasureNs198.convexMeasureDef_524, AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem, ite_apply, Pi.zero_apply]
          split_ifs with hj
          · simp only [Set.indicator_of_mem hm, Pi.one_apply]
            exact hlo i j μ hμ hj
          · exact zero_le
      · dsimp only [T]
        split_ifs <;> simp [ConvexMeasureNs198.convexMeasureDef_828, ConvexMeasureNs198.convexMeasureDef_524, AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem, ite_apply, Pi.zero_apply, Set.indicator_of_notMem hm]
    calc ∑ e ∈ E, T e i j μ ≤ ∑ e ∈ insert (ev (μ / core_arithmetic_eq_of_matrix_lem_476)) E, T e i j μ :=
          Finset.sum_le_sum_of_subset (Finset.subset_insert _ _)
      _ = T (ev (μ / core_arithmetic_eq_of_matrix_lem_476)) i j μ :=
          Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _) (fun e _ he => witt_subspace_eq_zero_lem_174 e he)
      _ ≤ sg i j μ := h_step_hyp_13806
  have hsup := ConvexMeasureNs198.sum_le_of_zmod_lem_58 S IsConvexMeasureExistsPred82 E (t := T) (fun e _ => h_step_hyp_49092 e) (some 0) x'
  have hmono := ConvexMeasureNs198.convex_measure_le_of_zmod_lem_66 S IsConvexMeasureExistsPred82 (ConvexMeasureNs198.sum_mem_lem_1496 E (fun e _ => h_step_hyp_49092 e)) hsg hab IsConvexMeasureExistsPred82.1 hfix
  have hI := integral_le_lem_132 hε
  have hc : (0 : ℝ) ≤ κ * (ArtinGaloisNs2082 r : ℝ) * core_arithmetic_eq_of_matrix_lem_476 := by positivity
  have h_sum_hyp_50 : ∑ e ∈ E, (κ : ℝ) * (ArtinGaloisNs2082 r : ℝ) * core_arithmetic_eq_of_matrix_lem_476 * (∫ μ in ConvexMeasureNs198.zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e, PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) / μ) ≤
      ∑ e ∈ E, tensorLiouvilleDef_126 x' (ConvexMeasureNs198.zmodDef_124 S n (T e) Z (some 0)) := Finset.sum_le_sum fun e _ => h_step_hyp_50300 e
  rw [← Finset.mul_sum, hsum] at h_sum_hyp_50
  show _ ≤ tensorLiouvilleDef_126 x' (ConvexMeasureNs198.zmodDef_124 S n sg Z (some 0))
  calc (κ : ℝ) * (ArtinGaloisNs2082 r : ℝ) * core_arithmetic_eq_of_matrix_lem_476 * (artinGaloisDef_1432 - ε) ≤ κ * (ArtinGaloisNs2082 r : ℝ) * core_arithmetic_eq_of_matrix_lem_476 * ∫ x in Set.Ioc ε 1, PolynomialRingsNs64 x / x :=
        mul_le_mul_of_nonneg_left hI hc
    _ ≤ _ := h_sum_hyp_50
    _ ≤ _ := hsup
    _ ≤ _ := hmono

end ArtinDedekindLSeries.Filter
