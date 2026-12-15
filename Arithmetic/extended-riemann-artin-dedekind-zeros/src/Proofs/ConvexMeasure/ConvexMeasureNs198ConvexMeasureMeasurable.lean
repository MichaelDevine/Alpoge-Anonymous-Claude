module
public import Proofs.ConvexMeasure.ConvexMeasureNs198ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart2

public import Proofs.ConvexMeasure.ConvexMeasureNs316ZmodEqPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs2048ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs316IntegralEqPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs316ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs316IntegralLeMeasurable
public import Proofs.ConvexMeasure.FilterConvexMeasure226
public import Proofs.ConvexMeasure.ConvexMeasureNs198ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs198

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}

open Polynomial in
private theorem convex_measure_prop_of_measurable_zmod_lem_10 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    {ε : ℝ} (hε : 0 < ε) {core_arithmetic_eq_of_matrix_lem_476 : ℝ≥0} (h_step_hyp_24042 : 1 ≤ core_arithmetic_eq_of_matrix_lem_476)
    {𝒥 : Set ℝ} (h_measurable_hyp_16 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) (core_arithmetic_eq_of_matrix_lem_476 : ℝ) ⊆ 𝒥) (h_step_hyp_47430 : 𝒥 ⊆ matrix_linear_eq_lem_80 p)
    {U : Set ℝ} (hU : MeasurableSet U) (h_step_hyp_29072 : U ⊆ Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) (core_arithmetic_eq_of_matrix_lem_476 : ℝ))
    {e : Fin 3 → ℤ} (he : ∀ μ ∈ U, ev (μ / core_arithmetic_eq_of_matrix_lem_476) = e ∧ 0 < PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476))
    {f g : (ZMod p)[X]} {e' : Fin 3 → ℕ} {t : Node2} (h_step_hyp_7972 : ConvexMeasureNs316.IsArtinGaloisPropPred116 p f g e' t)
    (matrix_linear_eq_zero_lem_1192 : ∀ v, (e' v : ℤ) ≤ e v) (hsum : ∑ v, e v + 2 * ((natDegDef_16 f g : ℕ) : ℤ) + 1 ≤ 2 * ∑ v, (e' v : ℤ)) :
    core_arithmetic_eq_of_matrix_lem_476 * r * κ * sumPrimeDef_8 p n (convexMeasureDef_828 r U) + κ * (ArtinGaloisNs2082 r : ℝ) * core_arithmetic_eq_of_matrix_lem_476 * ∫ μ in U, PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) / μ ≤
      tensorLiouvilleDef_126 (zmodDef_6 p (zmodDef_308 p) (fun x => core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
               IsAbsZmodPropPred8 S n ((core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal) • convexMeasureDef_56 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x))) (Node2.IsSubmoduleIffPred p (some 0)))
        (zmodDef_124 S n (convexMeasureDef_828 r U) Z t) := by
  have h_step_hyp_61754 : (0 : ℝ) < core_arithmetic_eq_of_matrix_lem_476 := by
    have : (1 : ℝ) ≤ core_arithmetic_eq_of_matrix_lem_476 := by exact_mod_cast h_step_hyp_24042
    linarith
  have h_subset_hyp_90 : U ⊆ matrix_linear_eq_lem_80 p := fun μ hμ => h_step_hyp_47430 (hsub (h_step_hyp_29072 hμ))
  have hT := fun v : Fin 3 => ConvexMeasureNs316.convex_measure_eq_zero_of_measurable_prime_lem (p := p) hrn h_measurable_hyp_16 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v)
  have h_mem_hyp_2010 : (fun x => core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
      IsAbsZmodPropPred8 S n ((core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal) • convexMeasureDef_56 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
        (fun ω => Z ω k) (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x))) =
      fun x => zmodDef_124 S n (convexMeasureDef_56 r r (ConvexMeasureNs316.convexMeasureDef_360 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal) (e' (zmodDef_330 p x)) 𝒥) +
        convexMeasureDef_56 r r (ConvexMeasureNs316.convexMeasureDef_730 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal) (e' (zmodDef_330 p x)) 𝒥)) Z (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x)) := by
    funext x
    rw [zmodDef_124, (hT (zmodDef_330 p x)).2.2.2.2.2.2.1]
  rw [h_mem_hyp_2010]
  obtain ⟨-, -, matrix_linear_eq_lem_5466, h_sum_hyp_258, hσ, h_step_hyp_6148⟩ := ConvexMeasureNs316.integral_eq_of_measurable_prime_lem_2 (n := n) hW hrn hU h_subset_hyp_90 (hT 0).2.2.2.2.2.2.2.1
  have hB := ConvexMeasureNs316.convex_measure_prop_of_zmod_lem_304 S hW hp hn IsConvexMeasureExistsPred82 h_step_hyp_7972 hσ h_step_hyp_6148
    (fun v => convexMeasureDef_56 r r (ConvexMeasureNs316.convexMeasureDef_360 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥))
    (fun v => convexMeasureDef_56 r r (ConvexMeasureNs316.convexMeasureDef_730 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥))
    (fun v => (hT v).1) (fun v => (hT v).2.1) (fun v => (hT v).2.2.1) (fun v => (hT v).2.2.2.1)
    (fun v => (hT v).2.2.2.2.1) (fun v h => (hT v).2.2.2.2.2.1 h)
  refine le_trans ?_ hB
  have hg : ∀ v, primeSumPrimeDef p n (convexMeasureDef_56 r r (ConvexMeasureNs316.convexMeasureDef_360 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥)) (convexMeasureDef_828 r U) =
      ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) + ArtinGaloisNs2082 r) / 2 *
        ∫ μ in U, (ConvexMeasureNs316.convexMeasureDef_360 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ :=
    fun v => (ConvexMeasureNs316.integral_eq_of_measurable_prime_lem_2 (n := n) hW hrn hU h_subset_hyp_90 (hT v).2.2.2.2.2.2.2.1).1
  have hG : ∀ v, primePrimeDef_12 p n (convexMeasureDef_56 r r (ConvexMeasureNs316.convexMeasureDef_730 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥)) (convexMeasureDef_828 r U) =
      ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) - ArtinGaloisNs2082 r) / 2 *
        ∫ μ in U, (ConvexMeasureNs316.convexMeasureDef_730 (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ :=
    fun v => (ConvexMeasureNs316.integral_eq_of_measurable_prime_lem_2 (n := n) hW hrn hU h_subset_hyp_90 (hT v).2.2.2.2.2.2.2.2).2.1
  have h_le_hyp_930 := ConvexMeasureNs316.integral_le_of_measurable_sum_lem (core_arithmetic_eq_of_matrix_lem_476 := core_arithmetic_eq_of_matrix_lem_476) (by exact_mod_cast h_step_hyp_61754) (b := ε * core_arithmetic_eq_of_matrix_lem_476) (mul_pos hε h_step_hyp_61754) hU h_step_hyp_29072
    (fun μ hμ => hsub (h_step_hyp_29072 hμ)) he matrix_linear_eq_zero_lem_1192 hsum ((r : ℝ) * ((r : ℝ) * (r + 1) / 2)) (ArtinGaloisNs2082 r) (Nat.cast_nonneg _)
  have hk := mul_le_mul_of_nonneg_left h_le_hyp_930 (Nat.cast_nonneg (α := ℝ) κ)
  simp only [hg, hG, matrix_linear_eq_lem_5466, h_sum_hyp_258]
  convert hk using 1 <;> ring

theorem convex_measure_prop_of_measurable_zmod_lem_12 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (h_step_hyp_47686 : 20 / ε < p) {core_arithmetic_eq_of_matrix_lem_476 : ℝ≥0} (h_step_hyp_24042 : 1 ≤ core_arithmetic_eq_of_matrix_lem_476)
    {𝒥 : Set ℝ} (h_measurable_hyp_16 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) (core_arithmetic_eq_of_matrix_lem_476 : ℝ) ⊆ 𝒥) (h_step_hyp_47430 : 𝒥 ⊆ matrix_linear_eq_lem_80 p)
    {U : Set ℝ} (hU : MeasurableSet U)
    (h_step_hyp_29072 : U ⊆ Set.Ioc ((core_arithmetic_eq_of_matrix_lem_476 : ℝ) / 2) core_arithmetic_eq_of_matrix_lem_476) (hD : ∀ μ ∈ U, 0 < PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476)) :
    core_arithmetic_eq_of_matrix_lem_476 * r * κ * sumPrimeDef_8 p n (convexMeasureDef_828 r U) + κ * (ArtinGaloisNs2082 r : ℝ) * core_arithmetic_eq_of_matrix_lem_476 * ∫ μ in U, PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) / μ ≤
      tensorLiouvilleDef_126 (zmodDef_6 p (zmodDef_308 p) (fun x => core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
               IsAbsZmodPropPred8 S n ((core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal) • convexMeasureDef_56 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x))) (Node2.IsSubmoduleIffPred p (some 0)))
        (zmodDef_124 S n (convexMeasureDef_828 r U) Z (some 0)) := by
  have h_step_hyp_61754 : (0 : ℝ) < core_arithmetic_eq_of_matrix_lem_476 := by
    have : (1 : ℝ) ≤ core_arithmetic_eq_of_matrix_lem_476 := by exact_mod_cast h_step_hyp_24042
    linarith
  obtain ⟨h_step_hyp_7972, IsPolyCoeffNatDegLePred6⟩ := ConvexMeasureNs316.zmod_eq_of_prime_lem_24 hp
  have h_subset_hyp_162 : U ⊆ Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) (core_arithmetic_eq_of_matrix_lem_476 : ℝ) := fun μ hμ =>
    ⟨lt_of_le_of_lt (by nlinarith) (h_step_hyp_29072 hμ).1, (h_step_hyp_29072 hμ).2⟩
  refine convex_measure_prop_of_measurable_zmod_lem_10 S hW hp hn hrn IsConvexMeasureExistsPred82 hε h_step_hyp_24042 h_measurable_hyp_16 hsub h_step_hyp_47430 hU h_subset_hyp_162 (e := fun _ => 1) (fun μ hμ => ⟨?_, hD μ hμ⟩)
    h_step_hyp_7972 (fun _ => le_rfl) ?_
  · funext v
    apply abs_lt_lem_534
    have h1 := (h_step_hyp_29072 hμ).1
    rw [lt_div_iff₀ h_step_hyp_61754]
    linarith
  · rw [IsPolyCoeffNatDegLePred6]
    simp

theorem convex_measure_prop_of_measurable_zmod_lem (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (h_step_hyp_47686 : 20 / ε < p) {core_arithmetic_eq_of_matrix_lem_476 : ℝ≥0} (h_step_hyp_24042 : 1 ≤ core_arithmetic_eq_of_matrix_lem_476)
    {𝒥 : Set ℝ} (h_measurable_hyp_16 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) (core_arithmetic_eq_of_matrix_lem_476 : ℝ) ⊆ 𝒥) (h_step_hyp_47430 : 𝒥 ⊆ matrix_linear_eq_lem_80 p)
    {U : Set ℝ} (hU : MeasurableSet U)
    (h_step_hyp_29072 : U ⊆ Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) (2 / 5 * core_arithmetic_eq_of_matrix_lem_476)) {e : Fin 3 → ℤ} (he : ∀ μ ∈ U, ev (μ / core_arithmetic_eq_of_matrix_lem_476) = e)
    (hD : ∀ μ ∈ U, 0 < PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476)) :
    ∃ t : Node2, core_arithmetic_eq_of_matrix_lem_476 * r * κ * sumPrimeDef_8 p n (convexMeasureDef_828 r U) + κ * (ArtinGaloisNs2082 r : ℝ) * core_arithmetic_eq_of_matrix_lem_476 * ∫ μ in U, PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) / μ ≤
      tensorLiouvilleDef_126 (zmodDef_6 p (zmodDef_308 p) (fun x => core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
               IsAbsZmodPropPred8 S n ((core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal) • convexMeasureDef_56 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x))) (Node2.IsSubmoduleIffPred p (some 0)))
        (zmodDef_124 S n (convexMeasureDef_828 r U) Z t) := by
  have h_step_hyp_61754 : (0 : ℝ) < core_arithmetic_eq_of_matrix_lem_476 := by
    have : (1 : ℝ) ≤ core_arithmetic_eq_of_matrix_lem_476 := by exact_mod_cast h_step_hyp_24042
    linarith
  have h_subset_hyp_162 : U ⊆ Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) (core_arithmetic_eq_of_matrix_lem_476 : ℝ) := fun μ hμ =>
    ⟨(h_step_hyp_29072 hμ).1, le_trans (h_step_hyp_29072 hμ).2 (by nlinarith)⟩
  rcases Set.eq_empty_or_nonempty U with h_le_hyp_6554 | ⟨μ₀, hμ₀⟩
  · obtain ⟨h_step_hyp_7972, IsPolyCoeffNatDegLePred6⟩ := ConvexMeasureNs316.zmod_eq_of_prime_lem_24 hp
    refine ⟨some 0, convex_measure_prop_of_measurable_zmod_lem_10 S hW hp hn hrn IsConvexMeasureExistsPred82 hε h_step_hyp_24042 h_measurable_hyp_16 hsub h_step_hyp_47430 hU h_subset_hyp_162 (e := fun _ => 1)
      (fun μ hμ => by rw [h_le_hyp_6554] at hμ; exact absurd hμ (Set.notMem_empty μ)) h_step_hyp_7972 (fun _ => le_rfl) ?_⟩
    rw [IsPolyCoeffNatDegLePred6]
    simp
  have hx : 0 < μ₀ / core_arithmetic_eq_of_matrix_lem_476 := div_pos (lt_trans (mul_pos hε h_step_hyp_61754) (h_step_hyp_29072 hμ₀).1) h_step_hyp_61754
  have hex : ev (μ₀ / core_arithmetic_eq_of_matrix_lem_476) = e := he μ₀ hμ₀
  have hA : ∀ v, 0 ≤ A v := fun v => by fin_cases v <;> norm_num [A]
  have hfl : ∀ v, 0 ≤ ⌊A v / (μ₀ / core_arithmetic_eq_of_matrix_lem_476)⌋ := fun v => Int.floor_nonneg.2 (div_nonneg (hA v) hx.le)
  have he1 : ∀ v, 1 ≤ e v := by
    intro v
    rw [← hex]
    unfold ev
    have := Finset.sum_nonneg (s := Finset.univ.erase v) (fun v' _ => hfl v')
    linarith
  have heN : ∀ v, (((e v).toNat : ℕ) : ℤ) = e v := fun v => Int.toNat_of_nonneg (by linarith [he1 v])
  have hF0 : 0 ≤ ∑ v, ⌊A v / (μ₀ / core_arithmetic_eq_of_matrix_lem_476)⌋ := Finset.sum_nonneg fun v _ => hfl v
  have hd : (((∑ v, ⌊A v / (μ₀ / core_arithmetic_eq_of_matrix_lem_476)⌋ + 1).toNat : ℕ) : ℤ) = ∑ v, ⌊A v / (μ₀ / core_arithmetic_eq_of_matrix_lem_476)⌋ + 1 :=
    Int.toNat_of_nonneg (by linarith)
  have h_sum_mem_hyp_140 : ∑ v, e v = 2 * ∑ v, ⌊A v / (μ₀ / core_arithmetic_eq_of_matrix_lem_476)⌋ + 3 := by rw [← hex]; exact sum_eq_lem_2438 _
  have h_step_hyp_25618 : ∑ v, (e v).toNat = 2 * (∑ v, ⌊A v / (μ₀ / core_arithmetic_eq_of_matrix_lem_476)⌋ + 1).toNat + 1 := by
    have : ((∑ v, (e v).toNat : ℕ) : ℤ) = ((2 * (∑ v, ⌊A v / (μ₀ / core_arithmetic_eq_of_matrix_lem_476)⌋ + 1).toNat + 1 : ℕ) : ℤ) := by
      push_cast
      rw [Finset.sum_congr rfl (fun v _ => heN v), h_sum_mem_hyp_140, hd]
      ring
    exact_mod_cast this
  have h_step_hyp_18170 : ∀ v v', v ≠ v' → (∑ v, ⌊A v / (μ₀ / core_arithmetic_eq_of_matrix_lem_476)⌋ + 1).toNat < (e v).toNat + (e v').toNat := by
    intro v v' h
    have h1 := sum_lt_lem_22 hx h
    rw [hex] at h1
    have : (((∑ v, ⌊A v / (μ₀ / core_arithmetic_eq_of_matrix_lem_476)⌋ + 1).toNat : ℕ) : ℤ) < (((e v).toNat + (e v').toNat : ℕ) : ℤ) := by
      push_cast
      rw [heN, heN, hd]
      exact h1
    exact_mod_cast this
  obtain ⟨f, g, e', t, h_step_hyp_7972, hle, hsum'⟩ := ConvexMeasureNs316.sum_zmod_exists_of_prime_lem hp (fun v => (e v).toNat) _ h_step_hyp_25618 h_step_hyp_18170
  refine ⟨t, convex_measure_prop_of_measurable_zmod_lem_10 S hW hp hn hrn IsConvexMeasureExistsPred82 hε h_step_hyp_24042 h_measurable_hyp_16 hsub h_step_hyp_47430 hU h_subset_hyp_162 (e := e)
    (fun μ hμ => ⟨he μ hμ, hD μ hμ⟩) h_step_hyp_7972 (fun v => ?_) ?_⟩
  · rw [← heN v]
    exact_mod_cast hle v
  · have h2 : ((∑ v, (e v).toNat + 2 * natDegDef_16 f g + 1 : ℕ) : ℤ) ≤ ((2 * ∑ v, e' v : ℕ) : ℤ) := by
      exact_mod_cast hsum'
    push_cast at h2
    rw [Finset.sum_congr rfl (fun v _ => heN v)] at h2
    exact h2

end ArtinDedekindLSeries.Filter.ConvexMeasureNs198
