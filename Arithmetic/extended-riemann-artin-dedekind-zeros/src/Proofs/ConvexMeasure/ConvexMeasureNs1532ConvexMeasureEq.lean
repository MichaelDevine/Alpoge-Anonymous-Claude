module
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogLe
public import Proofs.ConvexMeasure.ConvexMeasureNs2028ExpAbsExists
public import Proofs.ConvexMeasure.ConvexMeasureNs2028LogExistsPred16
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogExpIff

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1532
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

theorem convex_measure_eq_lem_2192 {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (J : w.ConvexMeasureNs1206 sc q a) : (e ▸ J).Y = J.Y := by
  subst e
  rfl

theorem exp_eq_lem_12 (f : ℤ → ℕ) (k' : ℕ) {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (k₀ : ℤ) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f (k + k₀) - k') h η =
      AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f k - k') (h * Real.exp (-(k₀ * η))) η := by
  have e1 : (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f (k + k₀) - k') = AbelianHeightsNs136.shift (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f k - k') (-k₀) := by
    funext j k
    simp [AbelianHeightsNs136.shift, AbelianHeightsNs136.IsCoreArithmeticLtPred22, sub_neg_eq_add]
  have e2 : h * Real.exp (-(k₀ * η)) = h * Real.exp (((-k₀ : ℤ) : ℝ) * η) := by
    push_cast; ring_nf
  rw [e1, e2, AbelianHeightsNs136.exp_eq_lem_48 _ hh hη]

theorem exp_abs_le_lem_4 : ∃ c₄ : ℕ, ∀ (A a₄ : ℝ) (ce cS IsZmodLePred10 : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ IsZmodLePred10 → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : CombinatoricsGraphNs232) (sc sc' : CoreArithmeticNs3364) (h : ℝ) (k₀ : ℤ), ConvexMeasureNs30 IsZmodLePred10 B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → ConvexMeasureNs1482.IsTendstoEqPred20 sc' →
      LogStruct46 ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → IsLogLePred54 w sc' (h * Real.exp (-(k₀ * η))) η cS →
      (∀ (q : ℕ) [NeZero q] (p : ℕ → ℝ → ℝ≥0), ConvexMeasureNs1910 n p → ∀ J : w.ConvexMeasureNs1206 sc q p,
        ∃ J' : w.ConvexMeasureNs1206 sc' q p, J'.Y = J.Y) →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ artinGaloisDef_162 cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → ConvexMeasureNs1968 η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ artinGaloisDef_162 → (2 : ℝ) ^ artinGaloisDef_162 ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      logCardSumDef_2 (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (convexMeasureDef_286 e₀ artinGaloisDef_162) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      ConvexMeasureStruct144 w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (convexMeasureDef_286 e₀ artinGaloisDef_162) E ρ o ε →
      ∀ J : ∀ α : Fin N × Fin n × Fin M',
          w.ConvexMeasureNs1206 sc q (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g α.1 (k + k₀) - α.2.1) h η),
        w.CoreArithmeticNs3442 J R D (x ^ (-A)) := by
  obtain ⟨c₀, hS⟩ := ConvexMeasureNs2028.convex_measure_eq_lem_3502
  refine ⟨c₀, fun A a₄ ce cS IsZmodLePred10 hce h_eq_hyp_6320 B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hS c₀ le_rfl A a₄ ce cS IsZmodLePred10 hce h_eq_hyp_6320 B
  refine ⟨x₀, fun x hx η hη val_fld_128 n hn hnx w sc sc' h k₀ h_step_hyp_62178 hk₀ h_step_hyp_20524 hn' hT' hY' matrix_linear_eq_zero_lem_1192 h_step_hyp_56632 hSE hSup matrix_eq_zero_lem_168 q _ polynomial_rings_eq_lem_774 norm_le_lem_540
    r N M' g e₀ artinGaloisDef_162 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_step_hyp_43736 hg diff_on_diff_exists_lem_8 h_step_hyp_13998 h_step_hyp_38894 h_step_hyp_4904 val_fld_2826 h_lt_hyp_894 h_le_hyp_10326 h_le_hyp_1724 h_le_hyp_1830 hε0 prop_fld_734 hD hR st J
    X hX => ?_⟩
  obtain ⟨hlq, h_sum_hyp_174, hsup, D₁, R₁, o₁, ε₁, h_le_hyp_11480, hR₁, h_sum_hyp_8, ⟨s⟩⟩ :=
    hx₀ x hx η hη val_fld_128 n hn hnx w sc sc' h k₀ h_step_hyp_62178 hk₀ h_step_hyp_20524 hn' hT' hY' matrix_linear_eq_zero_lem_1192 h_step_hyp_56632 hSE hSup q polynomial_rings_eq_lem_774 norm_le_lem_540
      r N M' g e₀ artinGaloisDef_162 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_step_hyp_43736 hg diff_on_diff_exists_lem_8 h_step_hyp_13998 h_step_hyp_38894 h_step_hyp_4904 val_fld_2826 h_lt_hyp_894 h_le_hyp_10326 h_le_hyp_1724 h_le_hyp_1830 hε0 prop_fld_734 hD hR st
  have hh : 0 < h := lt_of_lt_of_le (pow_pos (by linarith [sc.artin_galois_le_lem_1846]) _) h_step_hyp_62178.prop_fld_1688
  have hT := fun α : Fin N × Fin n × Fin M' => matrix_eq_zero_lem_168 q _ (h_sum_hyp_174 α) (J α)
  choose J' hJ' using hT
  let val_fld_1388 : ∀ α : Fin N × Fin n × Fin M',
      w.ConvexMeasureNs1206 sc' q ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g α.1 k - α.2.1).convex_measure_eq_lem_2594 (h * Real.exp (-(k₀ * η))) η) :=
    fun α => exp_eq_lem_12 (g α.1) α.2.1 hh hη k₀ ▸ J' α
  have h_step_hyp_26328 : ∀ α, (val_fld_1388 α).Y = (J α).Y := fun α => (convex_measure_eq_lem_2192 _ _).trans (hJ' α)
  have key := ConvexMeasureNs2028.convex_measure_le_lem_2164 s h_step_hyp_56632 hlq hsup h_le_hyp_11480 hR₁ val_fld_1388 X hX
  have h_eq_hyp_3608 : w.IsZmodEqPred2 J X = w.IsZmodEqPred2 val_fld_1388 X := by
    unfold CombinatoricsGraphNs232.IsZmodEqPred2
    congr 1
    funext α
    rw [h_step_hyp_26328 α]
  rw [h_eq_hyp_3608]
  exact CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ key le_rfl le_rfl h_sum_hyp_8

end ArtinDedekindLSeries.ConvexMeasureNs1532
