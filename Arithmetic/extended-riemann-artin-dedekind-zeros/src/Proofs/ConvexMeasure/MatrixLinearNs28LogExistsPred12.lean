module
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred18
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.MatrixLinearNs28AbsLe2362

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

def IsLogExistsPred12 : Prop :=
  ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C₀ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g →
    ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ), kl ≤ i₀ → i₀ + val_fld_1420 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → val_fld_1420 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∃ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (convexMeasureDef_790 𝓔 N) ∧
      (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        PolynomialRingsNs52.MatrixLinearExpansionNs (MatrixLinearNs2814 (w := w) 𝓔 N ϖ R) (PolynomialRingsNs52.convex_measure_prop_lem_130 (5 * m : ℝ≥0) id (matrix_linear_le_lem_562 𝓔 N ϖ R)) (ConvexMeasureNs1482.tendstoDef sc 6) ∧
        PolynomialRingsNs52.TensorLiouvilleNs16 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ConvexMeasureNs1482.tendstoDef sc 7) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc N₁ (IsSumLePred86 g i₀ kl val_fld_1420 α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
            Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R)
              (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988))
              (C * m ^ 3 * √(ε * κ) + ConvexMeasureNs1482.tendstoDef sc 7)) ∧
        ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : ZmodStruct6 G κ m → ℕ) [∀ α, NeZero (q α)]
          (x : Node2 → ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (ρ : Node2 → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
          S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
          (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
          (∀ v, PolynomialRingsNs52.TensorLiouvilleNs16 (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (x v)) (Rx / ϖ) o) →
          (∀ v, Le (IsZmodZmodPropPred30 𝓔 N) (x v)
            (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => PolynomialRingsNs52.convex_measure_prop_lem_130 (ρ v : ℝ≥0) id (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))) (δ' * √(Fintype.card (ZmodStruct6 G κ m)))) →
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
            ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : ZmodStruct6 G κ m, ZmodLogZmodStruct w sc N₁ (IsSumLePred86 g i₀ kl val_fld_1420 (α.1.2, α.2)), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
            Le (IsZmodZmodEqPred20 (q := fun _ => N₁)) (convexMeasureDef_876 ϖ Rx x)
              (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 (5 * m + matrixLinearDef_392 fun v => (ρ v : ℝ≥0))) (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)))
              (C₀ * (C * m ^ 3 * √ε + δ' + e + o + ConvexMeasureNs1482.tendstoDef sc 7) * √(Fintype.card (ZmodStruct6 G κ m)))

private theorem log_le_lem_714 {n : ℕ} {Y Θ : ℝ} (hn : 1 ≤ n) (hΘ : 100 ≤ Θ) (h : n * Real.log Y ≤ Θ) :
    Real.log Y ≤ Θ := by
  rcases le_or_gt (Real.log Y) 0 with h0 | h0
  · linarith
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

theorem convex_measure_eq_lem_6680 (hF : IsLogExistsPred34) (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : IsLogExistsPred12 := by
  obtain ⟨c₀, h_norm_lt_hyp_26⟩ := convex_measure_eq_lem_1814 hF hH
  refine ⟨c₀, fun ce hce => ?_⟩
  obtain ⟨C, c, val_fld_5610, hc1, hc⟩ := h_norm_lt_hyp_26 ce hce
  obtain ⟨C₀, hu⟩ := log_le_lem_284 c₀ ce
  refine ⟨C₀, C, c, ?_⟩
  intro w sc g hR h_nat_deg_eq_hyp hG h_le_hyp_8320 he hT ε Θ m κ hε prop_fld_734 hη hκ hm hmn h_le_hyp_6188 h_le_hyp_4042 h_le_hyp_13772 hY hΘ h_step_hyp_40896 prop_fld_1586 ϖ i₀ kl val_fld_1420 artin_galois_exists_lem_838 h_ne_hyp_194 hϖ h_step_hyp_35196
    h_le_hyp_2592 N _ hN h_log_le_hyp_632
  obtain ⟨𝓔, h_step_hyp_38796, hinj, log_height_finrank_log_le_lem_8, core_arithmetic_eq_lem_7230⟩ := hc w sc g hR h_nat_deg_eq_hyp hG h_le_hyp_8320 he hT ε Θ m κ hε prop_fld_734 hη hκ hm hmn h_le_hyp_6188 h_le_hyp_4042 h_le_hyp_13772 hY hΘ
    h_step_hyp_40896 prop_fld_1586 ϖ i₀ kl val_fld_1420 artin_galois_exists_lem_838 h_ne_hyp_194 hϖ h_step_hyp_35196 h_le_hyp_2592 N hN h_log_le_hyp_632
  refine ⟨𝓔, h_step_hyp_38796, hinj, log_height_finrank_log_le_lem_8, fun R hR1 h_le_hyp_668 => ?_⟩
  obtain ⟨hs, absDef_164, h_exists_hyp_210⟩ := core_arithmetic_eq_lem_7230 R hR1 h_le_hyp_668
  exact ⟨hs, absDef_164, h_exists_hyp_210, hu C c val_fld_5610 hc1 w sc g hR h_nat_deg_eq_hyp hG h_le_hyp_8320 he hT ε Θ m κ hε prop_fld_734 hη hκ hm hmn h_le_hyp_6188 h_le_hyp_4042 h_le_hyp_13772 (log_le_lem_714 (hm.trans hmn) hΘ hY) hΘ h_step_hyp_40896
    prop_fld_1586 ϖ i₀ kl val_fld_1420 artin_galois_exists_lem_838 h_ne_hyp_194 hϖ h_step_hyp_35196 h_le_hyp_2592 N hN h_log_le_hyp_632 𝓔 h_step_hyp_38796 hinj log_height_finrank_log_le_lem_8 R hR1 h_le_hyp_668 hs absDef_164 h_exists_hyp_210⟩

end ArtinDedekindLSeries.MatrixLinearNs28
