module
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogLe
public import Proofs.ConvexMeasure.ConvexMeasureNs2028ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2028ExpAbsExistsPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs2028LogExistsPred22

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1532.ConvexMeasureNs2028
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.ConvexMeasureNs1532

def IsExpAbsExistsPred2 : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS IsZmodLePred10 : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ IsZmodLePred10 → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : CombinatoricsGraphNs232) (sc sc' : CoreArithmeticNs3364) (h : ℝ) (k₀ : ℤ), ConvexMeasureNs30 IsZmodLePred10 B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → ConvexMeasureNs1482.IsTendstoEqPred20 sc' →
      LogStruct46 ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → IsLogLePred54 w sc' (h * Real.exp (-(k₀ * η))) η cS →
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
        (Real.log q ≤ sc'.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α : Fin N × Fin n × Fin M', ConvexMeasureNs1910 n ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g α.1 (k + k₀) - α.2.1).convex_measure_eq_lem_2594 h η)) ∧
      (∀ α : Fin N × Fin n × Fin M', ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc'.T ^ 10 ≤ Q ∧
        Real.log Q ≤ sc'.T ^ (1 / 1000 : ℝ) ∧
        Nonempty (w.ConvexMeasureNs1206 sc' Q ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g α.1 k - α.2.1).convex_measure_eq_lem_2594 (h * Real.exp (-(k₀ * η))) η))) ∧
      ∃ D₁ R₁ o₁ ε₁ : ℝ, D₁ ≤ D ∧ R₁ ≤ R ∧
        o₁ + ε₁ * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) + 2 * (Fintype.card (Fin N × Fin n × Fin M') : ℝ) / sc'.T ≤ x ^ (-A) * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ∧
        Nonempty (AbelianHeightsNs16 w sc' (h * Real.exp (-(k₀ * η))) η
          (fun α : Fin N × Fin n × Fin M' => AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g α.1 k - α.2.1) (fun _ => q) D₁ R₁ o₁ ε₁)

def convexMeasureDef_198 (N r n M' : ℕ) (hr : r ≤ n) :
    (Fin N × Fin r × Fin M') ⊕ (Fin N × Fin (n - r) × Fin M') ≃ Fin N × Fin n × Fin M' where
  toFun := Sum.elim (fun a => (a.1, ⟨a.2.1, by have := a.2.1.2; omega⟩, a.2.2))
    (fun b => (b.1, ⟨r + b.2.1, by have := b.2.1.2; omega⟩, b.2.2))
  invFun := fun c => if hc : (c.2.1 : ℕ) < r then Sum.inl (c.1, ⟨c.2.1, hc⟩, c.2.2)
    else Sum.inr (c.1, ⟨c.2.1 - r, by have := c.2.1.2; omega⟩, c.2.2)
  left_inv := by
    rintro (⟨t, k, u⟩ | ⟨t, j, u⟩)
    · simp [k.2]
    · have hj : ¬ (r + (j : ℕ) < r) := by omega
      simp [hj]
  right_inv := by
    rintro ⟨t, k, u⟩
    by_cases hc : (k : ℕ) < r
    · simp [hc]
    · simp only [hc, dite_false, Sum.elim_inr]
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
      simp only
      omega

theorem convex_measure_eq_lem_3502 : IsExpAbsExistsPred2 := by
  obtain ⟨c₁, hF⟩ := convex_measure_eq_lem_840
  obtain ⟨c₂, hM⟩ := convex_measure_eq_lem_3962
  refine ⟨max c₁ c₂, fun c₄ hc₄ A a₄ ce cS IsZmodLePred10 hce h_eq_hyp_6320 B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hF c₄ (le_of_max_le_left hc₄) A a₄ ce cS IsZmodLePred10 hce h_eq_hyp_6320 B
  obtain ⟨x₂, hx₂⟩ := hM c₄ (le_of_max_le_right hc₄) A a₄ ce cS IsZmodLePred10 hce h_eq_hyp_6320 B
  refine ⟨max x₁ x₂, fun x hx η hη val_fld_128 n hn hnx w sc sc' h k₀ h_step_hyp_62178 hk₀ h_step_hyp_20524 hn' hT' hY' matrix_linear_eq_zero_lem_1192 h_step_hyp_56632 hSE hSup q _ polynomial_rings_eq_lem_774
    norm_le_lem_540 r N M' g e₀ artinGaloisDef_162 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_step_hyp_43736 hg diff_on_diff_exists_lem_8 h_step_hyp_13998 h_step_hyp_38894 h_step_hyp_4904 val_fld_2826 h_lt_hyp_894 h_le_hyp_10326 h_le_hyp_1724 h_le_hyp_1830 hε0 prop_fld_734 hD
    hR st => ?_⟩
  obtain ⟨hlq, h_sum_hyp_174, h_step_hyp_23306, hcell⟩ := hx₁ x (le_of_max_le_left hx) η hη val_fld_128 n hn hnx w sc sc' h k₀ h_step_hyp_62178 hk₀ h_step_hyp_20524
    hn' hT' hY' matrix_linear_eq_zero_lem_1192 h_step_hyp_56632 hSE hSup q polynomial_rings_eq_lem_774 norm_le_lem_540 r N M' g e₀ artinGaloisDef_162 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_step_hyp_43736 hg diff_on_diff_exists_lem_8 h_step_hyp_13998
    h_step_hyp_38894 h_step_hyp_4904 val_fld_2826 h_lt_hyp_894 h_le_hyp_10326 h_le_hyp_1724 h_le_hyp_1830 hε0 prop_fld_734 hD hR st
  obtain ⟨D₁, R₁, o₁, ε₁, h_le_hyp_11480, hR₁, hε₁, h_sum_hyp_8, ⟨s⟩⟩ := hx₂ x (le_of_max_le_right hx) η hη val_fld_128 n hn hnx w sc sc' h k₀
    h_step_hyp_62178 hk₀ h_step_hyp_20524 hn' hT' hY' matrix_linear_eq_zero_lem_1192 h_step_hyp_56632 hSE hSup q polynomial_rings_eq_lem_774 norm_le_lem_540 r N M' g e₀ artinGaloisDef_162 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_step_hyp_43736 hg
    diff_on_diff_exists_lem_8 h_step_hyp_13998 h_step_hyp_38894 h_step_hyp_4904 val_fld_2826 h_lt_hyp_894 h_le_hyp_10326 h_le_hyp_1724 h_le_hyp_1830 hε0 prop_fld_734 hD hR st
  have witt_subspace_eq_zero_lem_174 : ∀ (b : Fin N × Fin (n - r) × Fin M') (j : ℕ) (k : ℤ),
      (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g (convexMeasureDef_198 N r n M' hr (Sum.inr b)).1 k -
        ((convexMeasureDef_198 N r n M' hr (Sum.inr b)).2.1 : ℕ)) j k = 0 := by
    intro b j k
    have := hg b.1 k
    show (if j < g b.1 k - (r + (b.2.1 : ℕ)) then (1 : ℝ≥0) else 0) = 0
    rw [if_neg (by omega)]
  refine ⟨hlq, h_sum_hyp_174, h_step_hyp_23306, D₁, R₁, o₁,
    ε₁ + (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) / Real.sqrt sc'.T, h_le_hyp_11480, hR₁, h_sum_hyp_8, ?_⟩
  exact convex_measure_eq_lem_306 (convexMeasureDef_198 N r n M' hr)
    (P := fun α : Fin N × Fin n × Fin M' => AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g α.1 k - α.2.1) h_step_hyp_56632 hlq hε₁ witt_subspace_eq_zero_lem_174
    (fun b => hcell _ (Nat.le_add_right r _)) s

end ArtinDedekindLSeries.ConvexMeasureNs1532.ConvexMeasureNs2028
