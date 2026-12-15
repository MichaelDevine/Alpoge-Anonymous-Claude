module
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.ConvexMeasure.ConvexMeasureNs1482LogExists26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs1262

open ArtinDedekindLSeries.Base AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28

theorem zmod_eq_of_bij_lem_2 {σ : Type} {N N₁ : ℕ} (d : σ → ZMod N₁) :
    Function.Bijective fun a : σ → ZMod N => IsZmodZmodEqPred20 (Q := fun _ => N) (q := fun _ => N₁) a d := by
  refine ⟨fun a b hab => ?_, fun b => ⟨fun α => b α - ((d α).val : ZMod N), ?_⟩⟩
  · funext α
    have := congrFun hab α
    simpa [IsZmodZmodEqPred20] using this
  · funext α
    simp [IsZmodZmodEqPred20]

theorem convex_measure_eq_of_bij_zmod_lem {κ m : ℕ} {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {N N₁ : ℕ} (d : MatrixLinearNs1586 κ m → ZMod N₁) :
    Function.Bijective fun x : MatrixLinearNs2330 𝓔 N => zmodDef_64 x d := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · simp only [zmodDef_64, Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 ((zmod_eq_of_bij_lem_2 (N := N) d).1 hxy.2)
  · obtain ⟨b, hb⟩ := (zmod_eq_of_bij_lem_2 (N := N) d).2 y.2
    exact ⟨(y.1, b), Prod.ext rfl hb⟩

theorem core_arithmetic_prop_of_bij_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
    {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ)
    (hφ : ∀ a d, φ (act a d) = φ a) : Le act (convex_measure_prop_lem_130 ρ φ ξ) y δ := by
  have h1 := core_arithmetic_le_lem_86 h (convex_measure_prop_of_inj_bij_lem (w := w) hact ρ φ (fun _ : Δ => ()) (fun _ t => t) (fun _ _ _ h => h) hφ)
  have hn : MatrixLinearExpansionNs (add ξ (convex_measure_prop_lem_130 ρ φ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ))) (convex_measure_prop_lem_130 ρ φ ξ) 0 := by
    intro X _
    simp [add, convex_measure_prop_lem_130, mvpoly_poly_eq_lem_20, ConvexMeasureNs1988.convexMeasureDef_800, convex_measure_eq_lem_2438]
  have hn' : MatrixLinearExpansionNs (add y (convex_measure_prop_lem_130 ρ (fun _ : Δ => ()) (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ))) y 0 := by
    intro X _
    simp [add, convex_measure_prop_lem_130, mvpoly_poly_eq_lem_20, ConvexMeasureNs1988.convexMeasureDef_800, convex_measure_eq_zero_lem_312]
  simpa using convex_measure_prop_lem_1752 (convex_measure_prop_lem_472 h1 hn) hn'

theorem log_exp_le_lem_64 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∀ LinearRecurrenceNs138 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364)
    (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ) [NeZero N], ∀ hS : CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R,
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), IsInjAbsZmodLePred LinearRecurrenceNs138 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (MatrixLinearNs1586 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc Q ((coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η),
          Le (zmodZmodDef_238 𝓔 N Q) (ConvexMeasureNs1988.smul (m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R)
            (δ * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * sc.T ^ cs ≤ N →
          ((LinearRecurrenceNs138 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc N₁ (IsSumLePred86 hS.measurableDef_6 kl kl val_fld_1420 α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
          Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) e₁) →
      TensorLiouvilleNs16 (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) S Λ e → WittSubspaceNs42 (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) R' D o →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * sc.T ^ cs ≤ N →
          ((LinearRecurrenceNs138 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc N₁ (IsSumLePred86 hS.measurableDef_6 kl kl val_fld_1420 α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
            Le IsZmodZmodEqPred20 (zmodDef_112 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (e₁ + ConvexMeasureNs1482.tendstoDef sc 9)) := by
  refine ⟨0, fun ce _ LinearRecurrenceNs138 cs => ⟨0, 0, ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hS 𝓔 h_step_hyp_20076 U δ e₁ S Λ e R' D o
    _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ mvpoly_poly_ideal_exists_lem_42 _ _ N₁ _ hN hN₁ ζ hζ
  have hm : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hS.m_pos
  have hc1 : (1 : ℝ≥0) ≤ (5 * m : ℝ≥0) := le_trans hm (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hc0 : (5 * m : ℝ≥0) ≠ 0 := (lt_of_lt_of_le one_pos hc1).ne'
  haveI : Nonempty ↥𝓔 := ⟨⟨_, h_step_hyp_20076.1.choose_spec⟩⟩
  have hU := mvpoly_poly_ideal_exists_lem_42 N₁ hN hN₁ ζ hζ
  have h2 := core_arithmetic_prop_of_bij_lem hU (fun d => convex_measure_eq_of_bij_zmod_lem (N := N) d) (5 * m : ℝ≥0) Prod.fst
    (fun _ _ => rfl)
  have h3 := convex_measure_eq_lem_4032 h2 (Equiv.prodComm (MatrixLinearNs1586 κ m → ZMod N) ↥𝓔)
  have h4 := convex_measure_prop_of_bij_lem_10 (Φ := ↥𝓔) (h_step_hyp_41042 := IsZmodZmodEqPred20 (Q := fun _ => N) (q := fun _ => N₁))
    (fun d => zmod_eq_of_bij_lem_2 d) (fun _ _ => rfl) h3
  have h5 := convex_measure_eq_lem_1682 h4 (5 * m : ℝ≥0)⁻¹
  have hn : MatrixLinearExpansionNs (ConvexMeasureNs1988.smul (5 * m : ℝ≥0)⁻¹ (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) 0 := by
    intro X _
    show dist ((5 * m : ℝ≥0)⁻¹ • (5 * m : ℝ≥0) • (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X)
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X) ≤ 0
    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, dist_self]
  have core_arithmetic_eq_lem_23628 := convex_measure_prop_lem_1752 h5 hn
  refine polynomial_rings_prop_lem_1776 core_arithmetic_eq_lem_23628 ?_
  have hT : 0 ≤ sc.T := le_trans (by positivity) hS.polynomial_rings_exists_lem_300.1
  have h_sum_hyp_8 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := Real.rpow_nonneg hT _
  have hinv : (((5 * m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast inv_le_one_of_one_le₀ hc1
  linarith [mul_le_mul_of_nonneg_right hinv he₁]

end ArtinDedekindLSeries.Base.CoreArithmeticNs1262
