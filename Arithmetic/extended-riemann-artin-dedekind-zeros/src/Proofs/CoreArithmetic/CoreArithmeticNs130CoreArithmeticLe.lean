module

public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.FilterLogExistsPred34
public import Proofs.CoreArithmetic.CoreArithmeticNs130LogLe418
public import Proofs.CoreArithmetic.CoreArithmeticNs800CoreArithmetic1774
public import Proofs.CoreArithmetic.CoreArithmeticNs800CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs800CoreArithmetic3282

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem core_arithmetic_le_lem_514 (hH : IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) (hF : ArtinDedekindLSeries.Filter.IsLogExistsPred34) :
    ∃ (h_step_hyp_17068 : ℕ) (C₁ : ℝ), ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∀ β cp : ℝ, 0 < β → β ≤ 1 / 500 → 0 < cp →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ϑ A₁ : ℝ, 0 < ϑ → 20 ≤ A₁ → ∃ A' h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ,
    ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m : ℕ, cp * n ≤ m → m ≤ n →
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side : ℕ),
      (Fintype.card Λ : ℝ) ≤ x ^ a → ConvexMeasureNs1968 η f → IsExpNeZeroPred6 cp m η f → (∀ ℓ k, f ℓ k ≤ m) →
      (n : ℝ) * Real.log x ^ 3 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 → e₀ ≤ side →
    ∃ N₁ eq eq₁ : ℕ, 1 ≤ N₁ ∧ (N₁ : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧ eq ≤ side ∧
      (side : ℝ) - eq ≤ C * n ∧ (eq : ℝ) - eq₁ ≤ C * n ∧
    ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h E ρ o ε U δ : ℝ), ConvexMeasureNs1532.LogStruct46 ce c B x sc h → sc.n = n →
      0 ≤ E → E ≤ (n : ℝ) ^ 3 → ρ ≤ x ^ a →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
      0 ≤ o → o ≤ sc.T ^ (-(7 / 10 : ℝ)) → 0 ≤ ε → ε ≤ (n : ℝ) ^ (-C₁) → 0 ≤ δ → δ ≤ x ^ (-A') →
      IsConvexMeasurePropPred38 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ S : CoreArithmeticNs3078 w sc h η β ⌊cp * m / 2⌋₊ (ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₁) (2 ^ eq) (2 ^ eq₁)
        (coreArithmeticDef_340 f) ⌊Real.log (x ^ (-A₁)) / η⌋
        (h * logSumDef_2 η m ⌊cp * m / 2⌋₊ N₁ f * (eq * Real.log 2) +
          C * h * Fintype.card (CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ N₁) * (E + n ^ 2))
        (x * Real.sqrt (Fintype.card (CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ N₁)))
        (sc.T ^ (-(13 / 20 : ℝ)))
        (Real.sqrt (C * ⌊cp * m / 2⌋₊ * Fintype.card (CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ N₁)))
        (3 * sc.n * Real.log sc.Y) (U / 2) (C * δ + x ^ (-(A₁ / 3))) (x ^ (-(A₁ / 3)))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
      ∃ ζ : ∀ α : CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ N₁, ZmodLogZmodStruct w sc (2 ^ eq) ((coreArithmeticDef_340 f α).convex_measure_eq_lem_2594 h η),
        (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) ∧
        MatrixLinearExpansionNs S.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
          ((C * ε + x ^ (-(A₁ / 3))) * Real.sqrt (Fintype.card (CoreArithmeticStruct28 m ⌊cp * m / 2⌋₊ Λ N₁))) := by
  obtain ⟨h_step_hyp_38348, hW⟩ := CoreArithmeticNs800.core_arithmetic_le_lem_3218 hH hT
  refine ⟨h_step_hyp_38348, 2, fun ce hce β cp hβ h_le_hyp_2972 hcp => ?_⟩
  obtain ⟨coreArithmeticDef_1114, h_log_le_hyp_870, hW⟩ := hW ce hce cp hcp
  obtain ⟨MatrixLinearNs730, hCf, hN⟩ := CoreArithmeticNs800.log_exists_lem_24 coreArithmeticDef_1114 h_log_le_hyp_870 cp hcp
  refine ⟨MatrixLinearNs730, hCf, fun ϑ A₁ val_fld_2606 hA₁ => ?_⟩
  obtain ⟨coreArithmeticDef_1054, hW⟩ := hW (A₁ + 4) (by linarith)
  refine ⟨0, 4, by norm_num, fun a => ?_⟩
  obtain ⟨a', c, hcc, hN⟩ := hN ϑ A₁ val_fld_2606 hA₁ coreArithmeticDef_1054 a
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨x₀, hx₀, hN⟩ := hN B
  refine ⟨x₀, fun x hx η h_le_hyp_6070 h_step_hyp_33804 n hn1 hn2 m hm1 matrix_linear_eq_zero_lem_508 Λ _ _ _ f e₀ side hΛ h_step_hyp_43736 h_step_hyp_1012 hfm hs1 det_eq_lem_132 he₀ => ?_⟩
  obtain ⟨N₀, κ, N', N'', eq', e₁, e₁', eq₂, e₃, h_step_hyp_44734, h_step_hyp_59700, h_step_hyp_10988, h_step_hyp_47818, hN1, h_abs_le_hyp_118, h_step_hyp_6074, h_le_hyp_8856, h_step_hyp_23918, h_step_hyp_38512, hN⟩ :=
    hN x hx η h_le_hyp_6070 h_step_hyp_33804 n hn1 hn2 m hm1 matrix_linear_eq_zero_lem_508 (Fintype.card Λ) Fintype.card_pos hΛ side hs1 det_eq_lem_132
  refine ⟨N₀ * κ * N' * N'', eq₂, e₃, hN1, h_abs_le_hyp_118, h_step_hyp_6074, h_le_hyp_8856, h_step_hyp_23918, h_step_hyp_38512, ?_⟩
  intro w sc h E ρ o ε U δ hS hn h_step_hyp_4904 hE hρ val_fld_4958 polynomial_rings_le_lem_644 h_le_hyp_1724 ho hε0 hε prop_fld_1244 _ h_step_hyp_41950
  have hx1 : (1 : ℝ) ≤ x := hx₀.trans hx
  have hnum := hN sc.T h sc.Y E ρ o ε U δ hS.artin_galois_le_lem_1846 hS.prop_fld_1688 (log_le_lem_418 hS (by linarith)) hS.log_le_fld_68 (CoreArithmeticNs800.artin_galois_le_lem_3090 hS) h_step_hyp_4904 hE hρ
    h_le_hyp_1724 ho hε0 hε prop_fld_1244 val_fld_4958 polynomial_rings_le_lem_644
  exact hW c MatrixLinearNs730 A₁ β B x η n m Λ f e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 w sc h E ρ o ε U δ hcc hS
    hn hβ h_le_hyp_2972 h_step_hyp_43736 h_step_hyp_1012 hfm he₀ h_step_hyp_4904 hε0 prop_fld_1244 h_le_hyp_1724 hnum h_step_hyp_41950

end ArtinDedekindLSeries.CoreArithmeticNs130
