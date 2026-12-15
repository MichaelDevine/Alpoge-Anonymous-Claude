module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
import Proofs.ConvexMeasure.ConvexMeasureNs1530ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1530LocalMeasurableLt18
import Proofs.ConvexMeasure.FullCombinatoricsGraphLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1530
open ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

def IsLogExistsPred4 : Prop := ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g →
    ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∃ (Q q₁ : ℕ) (_ : NeZero Q) (_ : NeZero q₁) (ξ : ConvexMeasureNs1988 w (∀ _ : Unit × Fin (m + 1), ZMod Q))
      (y : ConvexMeasureNs1988 w (∀ _ : Unit × Fin (m + 1), ZMod q₁)) (τ' δ ε o Z : ℝ),
      100 ≤ Z ∧ Z ^ 1000000 ≤ sc.T ∧ sc.n * Real.log sc.Y ≤ Z ∧ sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ ∧
      0 < τ' ∧ τ' ≤ sc.τ ∧ 10 * sc.Y ^ sc.n ≤ τ' * q₁ ∧ Real.log q₁ ≤ Z ∧
      (q₁ : ℝ) ≤ τ' * Q ∧ Real.log Q ≤ Z ∧
      ((((5 * r - k : ℕ) : ℝ≥0)) : ℝ) ≤ Z ∧ (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ Z ∧
      Le IsZmodZmodEqPred20 ξ (ConvexMeasureNs1988.convexMeasureDef_800 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Unit × Fin (m + 1) => ConvexMeasureNs1988.coreArithmeticDef_2316 ((5 * r - k : ℕ) : ℝ≥0)) y) δ ∧
      o ≤ sc.T ^ (-(1 / 400 : ℝ)) ∧ PolynomialRingsNs52.WittSubspaceNs42 ξ (sc.G ^ 5) (sc.G ^ 31) o ∧ PolynomialRingsNs52.WittSubspaceNs42 y (sc.G ^ 5) (sc.G ^ 31) o ∧
      IsLinearRecurrenceExistsPred2 sc τ' ξ (primeZmodDef_58 sc.n ϖ m k g f) ε ∧
      IsLinearRecurrenceExistsPred2 sc τ' y (fun P E => if h : 7 ≤ (P : ℕ) then AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), i))
        (fun o i => E o ((), i)) else 0) ε ∧
      2 * ε + ConvexMeasureNs1482.tendstoDef sc 6 ≤ Θ ^ (-(A : ℝ)) ∧ δ + 4 * ε + 4 * o + ConvexMeasureNs1482.tendstoDef sc 6 ≤ Θ ^ (-(A : ℝ))

theorem log_le_lem_1392 (h_norm_lt_hyp_26 : IsLogExistsPred4) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g →
    ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.ConvexMeasureNs2124 (Θ ^ (-(A : ℝ))) fun P =>
        IsConvexMeasureLePred118 (Θ ^ (-(A : ℝ))) (primeZmodDef_58 sc.n ϖ m k g f P) (primeZmodDef_16 (w := w) r m k sc.n g i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ P) := by
  obtain ⟨c₀, h_norm_lt_hyp_26⟩ := h_norm_lt_hyp_26
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C, c, hc⟩ := h_norm_lt_hyp_26 ce hce A
  refine ⟨C, c, ?_⟩
  intro w sc g hR h_nat_deg_eq_hyp hG h_step_hyp_56632 h_le_hyp_8320 he Θ r m k hm artin_galois_eq_lem_782 hrn h_le_hyp_2382 hΘ prop_fld_1586 h_le_hyp_15186 hβ hη ϖ i₀ hi₀ h_le_hyp_5310 hϖ f hf hft
  obtain ⟨Q, q₁, _, _, ξ, y, τ', δ, ε, o, Z, IsConvexMeasureExistsPred82, hZT, h_log_le_hyp_738, hΛ, hτ, h_mem_hyp_4058, polynomial_rings_eq_lem_774, h_eq_hyp_3938, hQ, h_le_hyp_7830, hθ, h_cont_hyp_160, hle, ho,
    h_step_hyp_28618, hyR, hξ, hy, prop_fld_734, hε2⟩ := hc w sc g hR h_nat_deg_eq_hyp hG h_step_hyp_56632 h_le_hyp_8320 he Θ r m k hm artin_galois_eq_lem_782 hrn h_le_hyp_2382 hΘ prop_fld_1586 h_le_hyp_15186 hβ hη ϖ i₀
      hi₀ h_le_hyp_5310 hϖ f hf hft
  have hmn' : m ≤ sc.n := by omega
  have h_mem_hyp_3544 := fun P => convex_measure_prop_of_prime_lem_22 (w := w) sc.n ϖ m k g hf P
  have h_submodule_mem_hyp_62 := fun P => zmod_le_of_prime_lem (w := w) sc.n m hmn' g i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ P
  have hD := ContainsSpecialLinear.convex_measure_prop_of_log_card_lem_66 (σ := Unit × Fin (m + 1)) (Q := fun _ => Q) (q := fun _ => q₁) h_step_hyp_56632 he hΛ IsConvexMeasureExistsPred82 hZT
    h_log_le_hyp_738 hτ h_mem_hyp_4058 h_cont_hyp_160 (fun _ => polynomial_rings_eq_lem_774) (fun _ => h_eq_hyp_3938) (fun _ => hQ) (fun _ => h_le_hyp_7830) _ hθ hle ho h_step_hyp_28618 hyR h_mem_hyp_3544 h_submodule_mem_hyp_62 hξ hy
  have h_ne_zero_hyp_1938 : 0 < Θ ^ (-(A : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hmn : m ≤ sc.n := by omega
  unfold ConvexMeasureNs10.ConvexMeasureNs2124 at hD ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) (hD.trans prop_fld_734)
  intro P
  simp only [Finset.mem_filter]
  refine fun ⟨h_step_hyp_36616, h_mem_hyp_3346⟩ => ⟨h_step_hyp_36616, fun hP => h_mem_hyp_3346 ?_⟩
  by_cases h7 : 7 ≤ (P : ℕ)
  · refine convex_measure_prop_of_prime_zmod_lem_8 r m k sc.n g i₀ _ _ P h7 hmn ?_
    intro E E' hE
    have := hP E E' hE
    simp only [dif_pos h7] at this
    exact this.trans hε2
  · intro E E' hE
    simp only [primeZmodDef_58, primeZmodDef_16, dif_neg h7, dist_self]
    exact h_ne_zero_hyp_1938.le

end ArtinDedekindLSeries.Full.ConvexMeasureNs1530
