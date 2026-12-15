module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6
public import Proofs.ConvexMeasure.ConvexMeasureNs1160Abs242
public import Proofs.ConvexMeasure.ConvexMeasureNs1160ConvexMeasure552
public import Proofs.ConvexMeasure.ConvexMeasureNs1160CardEqZero
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

namespace ConvexMeasureNs1160

theorem abs_le_lem_2362 (v : Node2) : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := by
  rcases v with _ | _ <;> norm_num [mvpolyPolyDef_574]

theorem convex_measure_le_lem_2292 {T τ S Λ : ℝ} (hT : 100 ≤ T) (h_le_hyp_8702 : 0 ≤ τ) (hτ : τ ≤ 2 / T)
    (hS : S ≤ T ^ (1 / 1000 : ℝ)) (hΛ : Λ ≤ T ^ (1 / 100 : ℝ)) :
    4 * max Λ 0 * artinGaloisDef_72 τ S ≤ 8 * T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have val_fld_2864 : 0 ≤ T := by linarith
  have h_lt_hyp_1728 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have hsq : √T * √T = T := Real.mul_self_sqrt val_fld_2864
  have det_eq_lem_132 : 2 ≤ √T := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_lt_hyp_1232 : 0 < √T := by linarith
  have h_step_hyp_50432 : 2 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg val_fld_2864, ← Real.sqrt_eq_rpow, div_le_iff₀ h_lt_hyp_1728]
    calc (2 : ℝ) ≤ √T := det_eq_lem_132
      _ = (√T)⁻¹ * T := by rw [eq_comm, inv_mul_eq_iff_eq_mul₀ h_lt_hyp_1232.ne', hsq]
  have h_cont_hyp_180 : τ ≤ T ^ (-(1 / 2 : ℝ)) := hτ.trans h_step_hyp_50432
  have hA : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-(1 / 2 : ℝ))) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_hyp_8702 h_cont_hyp_180 (by norm_num)
      _ = T ^ (-(3 / 8 : ℝ)) := by rw [← Real.rpow_mul val_fld_2864]; norm_num
  have hB : τ * S ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ * S ≤ τ * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hS h_le_hyp_8702
      _ ≤ T ^ (-(1 / 2 : ℝ)) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right h_cont_hyp_180 (Real.rpow_nonneg val_fld_2864 _)
      _ = T ^ (-(1 / 2 : ℝ) + 1 / 1000) := (Real.rpow_add h_lt_hyp_1728 _ _).symm
      _ ≤ T ^ (-(3 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have deriv_coeff_nat_deg_le_lem_6 : (T ^ (-(3 / 16 : ℝ))) ^ 2 = T ^ (-(3 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864]; norm_num
  have hk : artinGaloisDef_72 τ S ≤ 2 * T ^ (-(3 / 16 : ℝ)) := by
    unfold artinGaloisDef_72
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((2 * T ^ (-(3 / 16 : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, deriv_coeff_nat_deg_le_lem_6]; linarith)
      _ = 2 * T ^ (-(3 / 16 : ℝ)) := Real.sqrt_sq (by positivity [Real.rpow_nonneg val_fld_2864 (-(3 / 16 : ℝ))])
  have h_eq_hyp_8132 : max Λ 0 ≤ T ^ (1 / 100 : ℝ) := max_le hΛ (Real.rpow_nonneg val_fld_2864 _)
  have core_arithmetic_exists_lem_758 : 0 ≤ artinGaloisDef_72 τ S := Real.sqrt_nonneg _
  calc 4 * max Λ 0 * artinGaloisDef_72 τ S ≤ 4 * T ^ (1 / 100 : ℝ) * (2 * T ^ (-(3 / 16 : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h_eq_hyp_8132 (by norm_num)) hk core_arithmetic_exists_lem_758
          (mul_nonneg (by norm_num) (Real.rpow_nonneg val_fld_2864 _))
    _ = 8 * T ^ ((1 / 100 : ℝ) + -(3 / 16 : ℝ)) := by rw [Real.rpow_add h_lt_hyp_1728]; ring
    _ ≤ 8 * T ^ (-((1 / 3 : ℝ) ^ 7)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)) (by norm_num)

theorem convex_measure_le_of_exp_lem_24 (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) {ϖ : ℝ} (i₀ : ℕ)
    (hϖ : ϖ = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (h_mem_hyp_2884 : g.β⁻¹ ≤ sc.τ) :
    0 < ϖ ∧ 2 / ϖ ≤ ConvexMeasureNs1482.tendstoDef sc 7 := by
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 ≤ sc.T := by linarith
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have hβ := g.val_fld_5168
  have hex : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
  have h_irred_hyp : 2 / 5 * g.β ≤ ϖ := by rw [hϖ]; nlinarith
  have h_lt_hyp_78 : 0 < ϖ := lt_of_lt_of_le (by positivity) h_irred_hyp
  refine ⟨h_lt_hyp_78, ?_⟩
  have h1 : 2 / ϖ ≤ 5 * g.β⁻¹ := by
    calc 2 / ϖ ≤ 2 / (2 / 5 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h_irred_hyp
      _ = 5 * g.β⁻¹ := by field_simp
  have he := sc.tot_deg_le_lem_36
  have h_lt_hyp_36 := sc.polynomial_rings_lt_lem_40
  have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right he val_fld_2864
  have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
  have h4 : 5 * (1 / sc.T / sc.T) ^ 4 ≤ (sc.T ^ 7)⁻¹ := by
    have h7 : 0 < sc.T ^ 7 := pow_pos h_lt_hyp_1728 7
    rw [show (1 / sc.T / sc.T) ^ 4 = 1 / (sc.T * sc.T ^ 7) by field_simp]
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) h7]
    nlinarith
  have h5 : (sc.T ^ 7)⁻¹ ≤ ConvexMeasureNs1482.tendstoDef sc 7 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [show (sc.T ^ 7)⁻¹ = sc.T ^ (-(7 : ℝ)) by
      rw [Real.rpow_neg val_fld_2864, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have core_arithmetic_eq_lem_23628 := sc.prop_fld_2020
  linarith

end ConvexMeasureNs1160

open ConvexMeasureNs1160 in
theorem log_le_lem_284 : ∀ c₀ ce : ℕ, ∃ C₀ : ℕ, ∀ (C c : ℕ), 8 ≤ C → 2 ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g →
    ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ), kl ≤ i₀ → i₀ + val_fld_1420 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → val_fld_1420 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), 𝓔.Nonempty → Function.Injective (convexMeasureDef_790 𝓔 N) →
      (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      PolynomialRingsNs52.MatrixLinearExpansionNs (MatrixLinearNs2814 (w := w) 𝓔 N ϖ R) (PolynomialRingsNs52.convex_measure_prop_lem_130 (5 * m : ℝ≥0) id (matrix_linear_le_lem_562 𝓔 N ϖ R)) (ConvexMeasureNs1482.tendstoDef sc 6) →
      PolynomialRingsNs52.TensorLiouvilleNs16 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ConvexMeasureNs1482.tendstoDef sc 7) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc N₁ (IsSumLePred86 g i₀ kl val_fld_1420 α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
            Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R)
              (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988))
              (C * m ^ 3 * √(ε * κ) + ConvexMeasureNs1482.tendstoDef sc 7)) →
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
    (C₀ * (C * m ^ 3 * √ε + δ' + e + o + ConvexMeasureNs1482.tendstoDef sc 7) * √(Fintype.card (ZmodStruct6 G κ m))) := by
  intro c₀ ce
  obtain ⟨C₁, hC₁⟩ := combinatorics_graph_le_lem_2276 c₀ ce
  refine ⟨2 * C₁ + 100, ?_⟩
  intro C c hC hc w sc g h_step_hyp_6722 h_eq_hyp_6304 h_mem_hyp_2032 h_le_hyp_8320 he h_step_hyp_56632 ε Θ m κ hε prop_fld_734 hη hκ hm hmn h_le_hyp_6188 h_le_hyp_4042 h_le_hyp_13772 h_step_hyp_39054 hΘ h_step_hyp_40896 prop_fld_1586
    ϖ i₀ kl val_fld_1420 artin_galois_exists_lem_838 h_ne_hyp_194 hϖ h_step_hyp_35232 h_step_hyp_174 N _ h_not_hyp_78 h_step_hyp_6686 𝓔 h_step_hyp_38796 hinj supp_coeff_le_of_mvpoly_poly_lem_80 R hR1 h_le_hyp_668 h_step_hyp_47996 absDef_164 h_exists_hyp_210 G _ _ _ q _ x ρ δ' S Λ e
    hG hS hΛ hρ hq h_step_hyp_12572 Rx o h_step_hyp_2664 hx N₁ _ hN₁ hN₁' ζ hζ
  classical
  have h1 := hC₁ C c hC (by omega) w sc g h_step_hyp_6722 h_eq_hyp_6304 he.ge h_mem_hyp_2032 h_le_hyp_8320 h_step_hyp_56632 ε Θ m κ hε prop_fld_734 hη hκ hm hmn h_le_hyp_6188 h_le_hyp_4042
    h_le_hyp_13772 h_step_hyp_39054 hΘ h_step_hyp_40896 prop_fld_1586 ϖ i₀ kl val_fld_1420 artin_galois_exists_lem_838 h_ne_hyp_194 hϖ h_step_hyp_35232 h_step_hyp_174 N h_not_hyp_78 h_step_hyp_6686 𝓔 h_step_hyp_38796 hinj supp_coeff_le_of_mvpoly_poly_lem_80 R hR1 h_le_hyp_668 h_step_hyp_47996 absDef_164 G q x ρ
    δ' S Λ e hG hS hΛ hρ hq h_step_hyp_12572 Rx o h_step_hyp_2664 hx
  have h2 := convex_measure_prop_of_zmod_lem_24 (w := w) (N₁ := N₁) 𝓔 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) (fun α => (ζ α).toConvexMeasureNs1988) (5 * m : ℝ≥0)
    ((5 * m : ℝ≥0) + matrixLinearDef_392 fun v => (ρ v : ℝ≥0)) (C * m ^ 3 * √(ε * κ) + ConvexMeasureNs1482.tendstoDef sc 7)
    (fun g' => h_exists_hyp_210 N₁ hN₁ hN₁' (fun β => ζ ((g', β.1), β.2)) (fun β => hζ _))
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 ≤ sc.T := by linarith
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have h_le_hyp_2576 : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_hyp_2326 : (1 : ℝ) ≤ κ := by exact_mod_cast h_le_hyp_2576
  have val_fld_2938 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h_step_hyp_49394 : (Fintype.card (ZmodStruct6 G κ m) : ℝ) = Fintype.card G * κ * (m + 1) := by
    simp only [ZmodStruct6, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = √(Fintype.card (ZmodStruct6 G κ m) : ℝ) := ⟨_, rfl⟩
  rw [← hP] at h1 ⊢
  have h_le_hyp_4530 : (1 : ℝ) ≤ m + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have h_card_le_hyp_188 : (1 : ℝ) ≤ κ * (m + 1) := one_le_mul_of_one_le_of_one_le h_le_hyp_2326 h_le_hyp_4530
  have hM1 : (1 : ℝ) ≤ Fintype.card (ZmodStruct6 G κ m) := by
    rw [h_step_hyp_49394]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le val_fld_2938 h_le_hyp_2326) h_le_hyp_4530
  have hP1 : 1 ≤ P := by
    rw [hP, show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hM1
  have hP0 : 0 ≤ P := by linarith
  have val_fld_2436 : √(Fintype.card G : ℝ) ≤ P := by
    rw [hP]; apply Real.sqrt_le_sqrt; rw [h_step_hyp_49394, mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) h_card_le_hyp_188
  have h_eq_hyp_8044 : √(Fintype.card G : ℝ) * √(ε * κ) ≤ √ε * P := by
    rw [hP, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul hε.le]
    apply Real.sqrt_le_sqrt
    rw [h_step_hyp_49394]
    have h0 : 0 ≤ ε * (Fintype.card G * κ) := by positivity
    calc (Fintype.card G : ℝ) * (ε * κ) = ε * (Fintype.card G * κ) * 1 := by ring
      _ ≤ ε * (Fintype.card G * κ) * (m + 1) := mul_le_mul_of_nonneg_left h_le_hyp_4530 h0
      _ = ε * (Fintype.card G * κ * (m + 1)) := by ring
  have h_ne_zero_hyp_1368 : 0 ≤ (C : ℝ) * m ^ 3 := by positivity
  have hB1 : √(Fintype.card G : ℝ) * ((C : ℝ) * m ^ 3 * √(ε * κ)) ≤ (C : ℝ) * m ^ 3 * √ε * P := by
    calc √(Fintype.card G : ℝ) * ((C : ℝ) * m ^ 3 * √(ε * κ))
        = (C : ℝ) * m ^ 3 * (√(Fintype.card G : ℝ) * √(ε * κ)) := by ring
      _ ≤ (C : ℝ) * m ^ 3 * (√ε * P) := mul_le_mul_of_nonneg_left h_eq_hyp_8044 h_ne_zero_hyp_1368
      _ = (C : ℝ) * m ^ 3 * √ε * P := by ring
  have : Nonempty ↥𝓔 := h_step_hyp_38796.to_subtype
  obtain ⟨CoreArithmeticNs3744, -, -, val_fld_2826, -⟩ := PlacedTensorLiouville.MatrixLinearNs370.disjoint_exists_lem_62 (∀ α, ZMod (q α)) ∅
  obtain ⟨E2, -, -, val_fld_1674, -⟩ := PlacedTensorLiouville.MatrixLinearNs370.disjoint_exists_lem_62 ((∀ α, ZMod (q α)) × (G → MatrixLinearNs2330 𝓔 N)) ∅
  have h_ne_zero_hyp_1874 : artinGaloisDef_72 0 S = 0 := by
    simp [artinGaloisDef_72, Real.zero_rpow (show (3 : ℝ) / 4 ≠ 0 by norm_num)]
  have he0 : 0 ≤ e := by
    have := h_step_hyp_12572 none CoreArithmeticNs3744 CoreArithmeticNs3744 val_fld_2826 val_fld_2826 0 le_rfl zero_le_one
      (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun o h => h rfl).le
    rw [h_ne_zero_hyp_1874, dist_self, mul_zero, add_zero] at this
    exact this
  have h_le_hyp_1724 : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := h_step_hyp_2664 none CoreArithmeticNs3744 val_fld_2826
    exact dist_nonneg.trans hu
  have prop_fld_1244 : 0 ≤ δ' := by
    have := (hx none).2 (fun o => (E2 o).1) (fun o => (E2 o).2) val_fld_1674
    have h0 : 0 ≤ δ' * P := by rw [hP]; exact dist_nonneg.trans this
    by_contra hneg
    exact absurd h0 (not_le.mpr (mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (lt_of_lt_of_le one_pos hP1)))
  have h_le_hyp_9136 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 7 := Real.rpow_nonneg val_fld_2864 _
  obtain ⟨h_lt_hyp_78, val_fld_3474⟩ := convex_measure_le_of_exp_lem_24 sc g i₀ hϖ h_step_hyp_6722.1.2
  have h_lt_hyp_284 : 0 < ϖ := by exact_mod_cast h_lt_hyp_78
  have matrix_linear_exists_lem_288 : PolynomialRingsNs52.IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hz : ∀ i : Fin 3, PolynomialRingsNs52.TensorLiouvilleNs16 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (x (injAbsDef_2 i))) S (4 * max Λ 0) (4 * e) := by
    intro i
    refine PolynomialRingsNs52.convex_measure_prop_lem_278 (PolynomialRingsNs52.convex_measure_prop_lem_350 _ (h_step_hyp_12572 _)) ?_ ?_
    · have h4 := abs_le_lem_2362 (injAbsDef_2 i)
      have hc0 : (0 : ℝ) ≤ (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) := NNReal.coe_nonneg _
      calc ((mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ≥0) : ℝ) * Λ ≤ (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * max Λ 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hc0
        _ ≤ 4 * max Λ 0 := mul_le_mul_of_nonneg_right h4 (le_max_right _ _)
    · exact mul_le_mul_of_nonneg_right (abs_le_lem_2362 _) he0
  have h_mem_hyp_2010 := PolynomialRingsNs52.convex_measure_prop_of_inj_lem_20 inj_eq_lem_582 matrix_linear_exists_lem_288 (by norm_num) h_lt_hyp_284 Rx
    (z := fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (x (injAbsDef_2 i))) hz
  have hM := PolynomialRingsNs52.convex_measure_prop_lem_350 3 h_mem_hyp_2010
  have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨h_step_hyp_53256, h_step_hyp_22412⟩ : ∃ h_step_hyp_53256 : ℝ, h_step_hyp_53256 = ((Fintype.card (ZmodStruct6 G κ m) * N₁ : ℕ) : ℝ) / N := ⟨_, rfl⟩
  have h_le_hyp_3510 : 0 ≤ h_step_hyp_53256 := by rw [h_step_hyp_22412]; positivity
  have h_card_le_hyp_34 : ((Fintype.card (ZmodStruct6 G κ m) * N₁ : ℕ) : ℝ) ≤ h_step_hyp_53256 * N := by rw [h_step_hyp_22412]; exact (div_mul_cancel₀ _ val_fld_4070.ne').ge
  have h_le_hyp_8504 : h_step_hyp_53256 ≤ 2 / sc.T := by
    rw [h_step_hyp_22412, div_le_div_iff₀ val_fld_4070 h_lt_hyp_1728]
    push_cast
    rw [h_step_hyp_49394]
    have a1 : (κ : ℝ) * m ≤ ((κ : ℝ) * m) ^ C := le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_le_hyp_2326 hm1) (by omega)
    have a2 : (1 : ℝ) ≤ (C : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast (show 1 ≤ C by omega))
    have a3 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 hc
    have polynomial_rings_le_lem_1128 : (N₁ : ℝ) * (κ * m) * sc.T ^ 2 ≤ N₁ * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
      calc (N₁ : ℝ) * (κ * m) * sc.T ^ 2 = N₁ * 1 * (κ * m) * sc.T ^ 2 := by ring
        _ ≤ N₁ * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by gcongr
    have polynomial_rings_le_lem_1056 : (m : ℝ) + 1 ≤ 2 * m := by linarith
    calc (Fintype.card G : ℝ) * κ * (m + 1) * N₁ * sc.T ≤ sc.T * κ * (2 * m) * N₁ * sc.T := by gcongr
      _ = 2 * ((N₁ : ℝ) * (κ * m) * sc.T ^ 2) := by ring
      _ ≤ 2 * N := by linarith
  have h_le_hyp_13208 : h_step_hyp_53256 ≤ 1 := h_le_hyp_8504.trans (by rw [div_le_one h_lt_hyp_1728]; linarith)
  have h_eq_hyp_636 := card_zmod_ne_lem_2 (N := N) (N₁ := N₁) 𝓔 q h_card_le_hyp_34
  have hact : ∀ d : ZmodStruct6 G κ m → ZMod N₁,
      Function.Bijective fun a : (∀ α, ZMod (q α)) => IsZmodZmodEqPred20 (q := fun _ => N₁) a d := by
    intro d
    have : (fun a : (∀ α, ZMod (q α)) => IsZmodZmodEqPred20 (q := fun _ => N₁) a d) =
        fun a => a + fun α => (((d α).val : ℕ) : ZMod (q α)) := by
      funext a α; rfl
    rw [this]; exact (Equiv.addRight _).bijective
  have h3 := PolynomialRingsNs52.convex_measure_prop_of_bij_card_lem_2 (h_step_hyp_41292 := IsZmodZmodEqPred20 (q := fun _ => N₁)) h1 h2 hact h_le_hyp_3510 h_le_hyp_13208
    (by convert h_eq_hyp_636 using 4) hM
  have val_fld_2448 : 4 * max Λ 0 * artinGaloisDef_72 h_step_hyp_53256 S ≤ 8 * ConvexMeasureNs1482.tendstoDef sc 7 := convex_measure_le_lem_2292 hT h_le_hyp_3510 h_le_hyp_8504 hS hΛ
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h3 ?_
  have core_arithmetic_exists_lem_758 : 0 ≤ artinGaloisDef_72 h_step_hyp_53256 S := Real.sqrt_nonneg _
  have f2 : √(Fintype.card G : ℝ) * ConvexMeasureNs1482.tendstoDef sc 7 ≤ ConvexMeasureNs1482.tendstoDef sc 7 * P :=
    (mul_le_mul_of_nonneg_right val_fld_2436 h_le_hyp_9136).trans_eq (mul_comm _ _)
  have linear_recurrence_eq_lem_228 : e ≤ e * P := le_mul_of_one_le_right he0 hP1
  have linear_recurrence_eq_lem_836 : ConvexMeasureNs1482.tendstoDef sc 7 ≤ ConvexMeasureNs1482.tendstoDef sc 7 * P := le_mul_of_one_le_right h_le_hyp_9136 hP1
  have h_norm_lt_hyp_12 : 0 ≤ √ε := Real.sqrt_nonneg _
  have g1 : 0 ≤ (C₁ : ℝ) * ((C : ℝ) * m ^ 3 * √ε) * P := by positivity
  have g2 : 0 ≤ (C₁ : ℝ) * e * P := by positivity
  have coreArithmeticDef_2204 : 0 ≤ δ' * P := mul_nonneg prop_fld_1244 hP0
  have artin_galois_eq_lem_10278 : 0 ≤ o * P := mul_nonneg h_le_hyp_1724 hP0
  have artin_galois_eq_lem_1364 : 0 ≤ (C : ℝ) * m ^ 3 * √ε * P := by positivity
  have artin_galois_eq_lem_4184 : 0 ≤ e * P := mul_nonneg he0 hP0
  have matrix_linear_eq_lem_266 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 7 * P := mul_nonneg h_le_hyp_9136 hP0
  push_cast
  linarith only [hB1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, val_fld_3474, val_fld_2448, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266]

end ArtinDedekindLSeries.MatrixLinearNs28
