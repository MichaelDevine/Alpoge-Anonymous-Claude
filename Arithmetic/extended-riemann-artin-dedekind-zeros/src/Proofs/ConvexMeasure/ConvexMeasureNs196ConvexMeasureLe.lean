module

public import Proofs.ConvexMeasure.ConvexMeasureNs196ConvexMeasure592

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs196

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_le_lem_4230 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, c₁ + 200 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        dist ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂
            IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
          ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤
            (sc.T ^ (c₁ + 3))⁻¹ ∧
        norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) ≤ sc.T ∧
        norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) ≤ 2 * (√(Fintype.card σ : ℝ) * Θ) ∧
        dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (σ' • (ConvexMeasureNs440.zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y (mvpoly_poly_eq_lem_28 B' Z)))
          (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z ⊞₂ σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤
            1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      √(Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 ∧
      √(Fintype.card σ : ℝ) * Θ ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 ∧
      0 ≤ (Fintype.card σ : ℝ) * Θ ^ 2 ∧ 0 ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 ∧
      norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ sc.T ∧
      (∀ {Γ : Type} (f : Box N → Γ), norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => f (Z o)) ≤ sc.T) ∧
      (∀ {Γ : Type} (f : Box Q → Γ), norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => f (B' o)) ≤ sc.T) ∧
      3 * sc.T ^ 2 * (sc.T ^ (c₁ + 3))⁻¹ ≤ (sc.T ^ c₁)⁻¹ ∧
      2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹))) ≤ sc.G ∧
      (200 : ℝ) ≤ c ∧ (100 : ℝ) ≤ sc.T ∧ 0 < (sc.T ^ (c₁ + 3))⁻¹ ∧ (sc.T ^ (c₁ + 3))⁻¹ ≤ 1 := by
  obtain ⟨matrix_deriv_coeff_eq_lem, hca⟩ := convex_measure_le_lem_2718 hS (c₁ + 3)
  obtain ⟨IsCoreArithmeticLtPred24, hcb⟩ := ConvexMeasureNs300.convex_measure_le_lem_2916 hS (c₁ + 3)
  refine ⟨matrix_deriv_coeff_eq_lem + IsCoreArithmeticLtPred24 + c₁ + 200, by omega, ?_⟩
  intro c hc w sc g h_le_hyp_14146 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi Θ h_le_hyp_6188 h_step_hyp_55406 J σ' hσ1 h_le_hyp_11510
    R hR B' Z h_step_hyp_11636
  have h_step_hyp_29766 : matrix_deriv_coeff_eq_lem ≤ c := by omega
  have h_le_hyp_12374 : IsCoreArithmeticLtPred24 ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_16530 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_le_hyp_3136 : (1 : ℝ) ≤ lo := h_step_hyp_16530.trans h_le_hyp_11510
  set ε : ℝ := (sc.T ^ (c₁ + 3))⁻¹ with h_step_hyp_16728
  have hε0 : 0 < ε := by positivity
  have prop_fld_734 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hB : MatrixLinearNs1134 B' := MatrixLinearNs1134.comp h_step_hyp_11636 (PolynomialRingsNs52.matrix_linear_eq_lem_9628 (Γ := Box Q) (Φ := Box N))
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := MatrixLinearNs1134.comp h_step_hyp_11636 (PolynomialRingsNs52.matrix_linear_eq_lem_9380 (Φ := Box Q) (Γ := Box N))
  obtain ⟨hsq, -, -, h_log_hyp_64⟩ := ConvexMeasureNs1856.card_le_lem_382 hc1 hC hst h_le_hyp_3136 hhi
  have h_step_hyp_29554 : (Fintype.card σ : ℝ) ≤ sc.T := by
    have h1 := hC.card_le
    have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h2
    linarith
  have h_log_le_hyp_632 : ∀ α, Real.log (N α) ≤ sc.T / 100 := fun α => by
    have val_fld_4070 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h_step_hyp_45072 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have h1 := hC.prop_fld_278 α
    exact (Real.log_le_log val_fld_4070 ((le_mul_of_one_le_right val_fld_4070.le h_step_hyp_45072).trans h1)).trans (hC.log_fld_2 α)
  have h_eq_hyp_7876 : ∀ {Γ : Type} (f : Box N → Γ), norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => f (Z o)) ≤ sc.T := fun f =>
    ConvexMeasureNs1120.convex_measure_le_of_log_card_lem_6 w IsConvexMeasureExistsPred82 f val_fld_2864.le (log_card_le_lem_104 val_fld_2864.le h_step_hyp_29554 h_log_le_hyp_632)
  have h_eq_hyp_1298 : ∀ {Γ : Type} (f : Box Q → Γ), norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => f (B' o)) ≤ sc.T := fun f =>
    ConvexMeasureNs1120.convex_measure_le_of_log_card_lem_6 w hB f val_fld_2864.le (log_card_le_lem_104 val_fld_2864.le h_step_hyp_29554 hC.log_fld_2)
  have hF : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ sc.T := h_eq_hyp_1298 (fun x => x)
  have prop_fld_1538 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_sqrt_card_eq_hyp_2 : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have h_step_hyp_56404 : √(Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt prop_fld_1538
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_le_hyp_6660 : 0 ≤ Θ := hm0.trans h_le_hyp_6188
  have h_mem_hyp_3830 : Fintype.card σ = 0 ∨ (1 ≤ Θ ∧ (m : ℝ) ≤ sc.T / 2 ∧ (1 : ℝ) ≤ Fintype.card σ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
    · exact Or.inl h0
    · right
      obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hpos
      have h1 := h_log_hyp_64 α
      have h2 := h_step_hyp_55406 α
      have h3 := hC.log_fld_2 α
      have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
      have h4 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 (Real.log_nonneg one_le_two)
      have h5 : (m : ℝ) * 0.6931471803 ≤ m * Real.log 2 := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170.le hm0
      refine ⟨by linarith, by linarith, by exact_mod_cast hpos⟩
  have hA : √(Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 ∧
      √(Fintype.card σ : ℝ) * Θ ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 := by
    rcases h_mem_hyp_3830 with h0 | ⟨h_le_hyp_10286, -, hM1⟩
    · simp [h0]
    · have h_ne_zero_hyp_1010 : 1 ≤ √(Fintype.card σ : ℝ) := Real.one_le_sqrt.2 hM1
      have hs1 : √(Fintype.card σ : ℝ) ≤ Fintype.card σ :=
        (le_mul_of_one_le_right h_sqrt_card_eq_hyp_2 h_ne_zero_hyp_1010).trans (Real.mul_self_sqrt prop_fld_1538).le
      have h_le_hyp_2356 : Θ ≤ Θ ^ 2 := (le_mul_of_one_le_right h_le_hyp_6660 h_le_hyp_10286).trans (pow_two Θ).symm.le
      exact ⟨mul_le_mul hs1 h_le_hyp_2356 h_le_hyp_6660 prop_fld_1538, mul_le_mul_of_nonneg_left h_le_hyp_2356 h_sqrt_card_eq_hyp_2⟩
  have hcell : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) ≤ sc.T ∧
      norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) ≤ 2 * (√(Fintype.card σ : ℝ) * Θ) := by
    intro u hu
    rcases h_mem_hyp_3830 with h0 | ⟨h_le_hyp_10286, h_le_hyp_7224, hM1⟩
    · haveI : IsEmpty σ := Fintype.card_eq_zero_iff.1 h0
      rw [ConvexMeasureNs1120.convex_measure_eq_zero_of_zmod_lem_36 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u Z]
      simp [norm_integral_eq_of_measurable_lem, h0]
      linarith
    · have h2 := (hca c h_step_hyp_29766 w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC J u hu).2.1 Z IsConvexMeasureExistsPred82
      have h3 := (abs_le.mp h2).2
      have h_step_hyp_27176 : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left h_le_hyp_6188 prop_fld_1538
      have hn2 : norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) ^ 2 ≤
          (Fintype.card σ : ℝ) * m + 1 := by linarith
      refine ⟨(pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) val_fld_2864.le two_ne_zero).1 ?_,
        (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).1 ?_⟩
      · have h_card_le_hyp_54 : (Fintype.card σ : ℝ) * m ≤ sc.T * (sc.T / 2) := mul_le_mul h_step_hyp_29554 h_le_hyp_7224 hm0 val_fld_2864.le
        have hTs : 100 * sc.T ≤ sc.T ^ 2 := (mul_le_mul_of_nonneg_right hT val_fld_2864.le).trans (pow_two sc.T).symm.le
        linarith
      · have e1 : (2 * (√(Fintype.card σ : ℝ) * Θ)) ^ 2 = 4 * ((Fintype.card σ : ℝ) * Θ ^ 2) := by
          rw [mul_pow, mul_pow, h_step_hyp_56404]; ring
        rw [e1]
        have h_le_hyp_2356 : Θ ≤ Θ ^ 2 := (le_mul_of_one_le_right h_le_hyp_6660 h_le_hyp_10286).trans (pow_two Θ).symm.le
        have e2 : (Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 := mul_le_mul_of_nonneg_left h_le_hyp_2356 prop_fld_1538
        have matrix_linear_eq_lem_9940 : (1 : ℝ) ≤ Fintype.card σ * Θ ^ 2 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ h_le_hyp_10286)
        linarith
  have h_step_hyp_10716 : 3 * sc.T ^ 2 * ε ≤ (sc.T ^ c₁)⁻¹ := by
    have h_mem_hyp_1064 : 0 < sc.T ^ c₁ := by positivity
    calc 3 * sc.T ^ 2 * ε = (3 / sc.T) * (sc.T ^ c₁)⁻¹ := by
          rw [h_step_hyp_16728]; field_simp; ring
      _ ≤ 1 * (sc.T ^ c₁)⁻¹ := by
          gcongr
          rw [div_le_one val_fld_2864]; linarith
      _ = (sc.T ^ c₁)⁻¹ := one_mul _
  have h_le_hyp_6354 : 2 * (20 * sc.T * (1 + Real.log (sc.T / ε))) ≤ sc.G := by
    have e1 : sc.T / ε = sc.T ^ (c₁ + 4) := by rw [h_step_hyp_16728, div_inv_eq_mul]; ring
    have e2 : Real.log (sc.T / ε) ≤ (c₁ + 4) * sc.T := by
      rw [e1, Real.log_pow]
      push_cast
      have := Real.log_le_sub_one_of_pos val_fld_2864
      have h0 : (0 : ℝ) ≤ c₁ + 4 := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) h0
    have matrix_linear_eq_lem_9940 : ((c₁ : ℝ) + 5) ≤ sc.T ^ (c₁ + 5) := by
      have h1 : ((c₁ + 5 : ℕ) : ℝ) < 2 ^ (c₁ + 5) := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ (c₁ + 5) ≤ sc.T ^ (c₁ + 5) := pow_le_pow_left₀ (by norm_num) (by linarith) _
      push_cast at h1
      linarith
    have matrix_linear_eq_lem_662 : sc.T ^ (c₁ + 9) = sc.T ^ 2 * sc.T ^ 2 * sc.T ^ (c₁ + 5) := by ring
    have matrix_linear_eq_lem_8308 : sc.T ^ (c₁ + 9) ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have hβ : sc.T ^ c ≤ g.β := h_le_hyp_14146.2.2.2.1
    have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans hβ
    have core_arithmetic_eq_lem_18972 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ val_fld_2864.le (le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972) _
    have hTs : 100 * sc.T ≤ sc.T ^ 2 := (mul_le_mul_of_nonneg_right hT val_fld_2864.le).trans (pow_two sc.T).symm.le
    have h_eq_hyp_5498 : (40 : ℝ) ≤ sc.T ^ 2 := by linarith
    have val_fld_6406 : 0 ≤ sc.T ^ 2 := by positivity
    have h_eq_hyp_5750 : 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 ≤ sc.T ^ (c₁ + 9) := by
      have h1 : 40 * ((c₁ : ℝ) + 5) ≤ sc.T ^ 2 * sc.T ^ (c₁ + 5) := mul_le_mul h_eq_hyp_5498 matrix_linear_eq_lem_9940 (by positivity) val_fld_6406
      rw [matrix_linear_eq_lem_662]
      calc 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 ≤ sc.T ^ 2 * sc.T ^ (c₁ + 5) * sc.T ^ 2 :=
            mul_le_mul_of_nonneg_right h1 val_fld_6406
        _ = sc.T ^ 2 * sc.T ^ 2 * sc.T ^ (c₁ + 5) := by ring
    have witt_subspace_eq_lem_2668 : 40 * sc.T * (1 + Real.log (sc.T / ε)) ≤ 40 * sc.T * (1 + (c₁ + 4) * sc.T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := by linarith
    have core_arithmetic_eq_lem_2660 : 40 * sc.T * (1 + (c₁ + 4) * sc.T) ≤ 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 := by linarith
    linarith
  refine ⟨fun u hu => ?_, hA.1, hA.2, mul_nonneg prop_fld_1538 (sq_nonneg Θ), mul_nonneg h_sqrt_card_eq_hyp_2 (sq_nonneg Θ), hF, h_eq_hyp_7876, h_eq_hyp_1298,
    h_step_hyp_10716, h_le_hyp_6354, by exact_mod_cast (show 200 ≤ c by omega), hT, hε0, prop_fld_734⟩
  have hd := (hca c h_step_hyp_29766 w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC J u hu).1 B' Z h_step_hyp_11636
  refine ⟨hd, (hcell u hu).1, (hcell u hu).2, ?_⟩
  have h_le_hyp_11494 : (0 : ℝ) < σ' := by linarith
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / σ' := by
    rw [le_div_iff₀ h_le_hyp_11494]; linarith
  have hIn := hcb c h_le_hyp_12374 w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC J u hu _ hρ
  have h1 := convex_measure_le_lem_3930 _ hσ1 hIn (mvpoly_poly_eq_lem_28 B' Z) h_step_hyp_11636
  have h2 : dist (σ' • (ConvexMeasureNs440.zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y (mvpoly_poly_eq_lem_28 B' Z))
      (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z ⊞₂ σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ σ' * ε := by
    rw [ConvexMeasureNs1612.convex_measure_eq_of_zmod_lem_156, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left hd σ'.2
  rw [dist_comm] at h1
  linarith [dist_triangle (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (σ' • (ConvexMeasureNs440.zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y (mvpoly_poly_eq_lem_28 B' Z)))
    (σ' • (ConvexMeasureNs440.zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y (mvpoly_poly_eq_lem_28 B' Z))
    (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z ⊞₂ σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')]

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs196
