module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1078CombinatoricsGraphEq
public import Proofs.MatrixLinear.MatrixLinearNs680SumLe238
public import Proofs.CoreArithmetic.CoreArithmeticNs3496CoreArithmeticLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs3184ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3314PolynomialRingsFinrank
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem log_card_le_lem_26 (hH : IsExpGaloisExistsPred) : ∃ (h_step_hyp_17068 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (CoreArithmeticNs286 : ℕ) (D R o ε U δ : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → IsExpNeZeroPred η m g → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ CoreArithmeticNs286 →
    (CoreArithmeticNs286 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : CoreArithmeticStruct474 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      WittSubspaceNs42 (coreArithmeticDef_2248 r S.st.y q' (Real.toNNReal (2 / 5 * h)) CoreArithmeticNs286) (CoreArithmeticNs286 / (2 / 5 * h) + 2)
              ((10 * r : ℝ)⁻¹ * (10 * (r + 1).choose 2 * D + C * (2 / 5 * h) * r ^ 3 * (coreArithmeticDef_414 S.st.y + 1) ^ 2) +
                sc.T ^ c)
              (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
        WittSubspaceNs982 (coreArithmeticDef_2248 r S.st.y q' (Real.toNNReal (2 / 5 * h)) CoreArithmeticNs286) (CoreArithmeticNs286 / (2 / 5 * h) + 2) (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
        coreArithmeticDef_414 (coreArithmeticDef_2248 r S.st.y q' (Real.toNNReal (2 / 5 * h)) CoreArithmeticNs286) ≤ C * Real.sqrt r * (coreArithmeticDef_414 S.st.y + 1) ∧
        TensorLiouvilleNs16 (coreArithmeticDef_2248 r S.st.y q' (Real.toNNReal (2 / 5 * h)) CoreArithmeticNs286) (sc.T ^ (1 / 1000 : ℝ)) 100 (C / sc.T) := by
  obtain ⟨C₀, hC₀, h_mem_hyp_2336⟩ := MatrixLinearNs680.matrix_linear_le_lem_2078
  refine ⟨0, 1000 * C₀, by linarith, fun ce _ => ⟨10000 * (⌈1000 * C₀⌉₊ + 1), ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ CoreArithmeticNs286 D R o ε U δ h_step_hyp_62178 h_step_hyp_55878 hr1 hrm hmn h_step_hyp_33998 hq hlq h_le_hyp_8984 h_le_hyp_6664
    hD0 hD1 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 h_le_hyp_1830 hδ hU S
  have h_step_hyp_41162 : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast Fintype.card_pos
  have hrM : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; nlinarith
  have h_step_hyp_43328 : sc.T ^ 10 ≤ (q : ℝ) := by
    refine le_trans ?_ hq
    have h1 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
    have h2 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc sc.T ^ 10 = 1 * 1 * 1 * sc.T ^ 10 := by ring
      _ ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by gcongr
  have val_fld_5668 : 1 ≤ Real.log q := by
    have val_fld_5822 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith [sc.artin_galois_le_lem_1846]) (by norm_num)
    have hq3 : Real.exp 1 ≤ (q : ℝ) := by linarith [Real.exp_one_lt_d9, sc.artin_galois_le_lem_1846]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) hq3
  have h_lt_hyp_468 : 0 ≤ coreArithmeticDef_414 S.st.y := by
    unfold coreArithmeticDef_414; split_ifs
    exacts [dist_nonneg, le_rfl]
  have h_le_hyp_8874 := CoreArithmeticNs3496.core_arithmetic_le_lem_4434 (by linarith) h_le_hyp_1724 S.st.rat
  have hch : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
    have h1 : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) :=
      Nat.choose_le_pow_div 2 (r + 1)
    have h2 : ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_self (by positivity) (by norm_num [Nat.factorial])
    push_cast at h1 h2
    linarith
  have N := CoreArithmeticNs3314.polynomial_rings_prop_of_finrank_lem C₀ sc.T h Θ sc.ω.Λ r (Fintype.card (σ₀ × Fin (r + 1))) (Real.log q) R D o CoreArithmeticNs286
    (coreArithmeticDef_414 S.st.y) (((r + 1).choose 2 : ℕ) : ℝ) hC₀ sc.artin_galois_le_lem_1846 h_step_hyp_55878.ge h_step_hyp_55878.pow_le h_step_hyp_62178.prop_fld_1688 h_step_hyp_62178.prop_fld_1558 h_step_hyp_55878.hT
    (by exact_mod_cast hr1) hrM h_step_hyp_55878.names val_fld_5668 hlq h_le_hyp_8984 h_le_hyp_6664 hD0 hD1 hR1 h_le_hyp_1724 h_le_hyp_1830 h_lt_hyp_468 h_le_hyp_8874 (by positivity) hch
  dsimp only at N
  obtain ⟨⟨infPlaceFinPlaceDiscrDef, h_le_hyp_1344, h_le_hyp_1528, hTS, h_eq_hyp_7790, hδ1, hδ2, hwit⟩, ⟨h_step_hyp_28538, h_mem_hyp_2902⟩, ⟨h_exp_hyp_100, hσ1, h_step_hyp_59844, h_mem_hyp_1098, heR, h_le_hyp_5946⟩,
      ⟨h_step_hyp_49914, h_step_hyp_16610, h_le_hyp_10610, h_eq_hyp_3258, hc1, norm_le_lem_26, hc3⟩, ⟨hs1, det_eq_lem_132, h_le_hyp_13608⟩, ⟨hfR, h_nat_deg_hyp_6, hfo⟩, ⟨matrix_eq_lem_224, h_le_hyp_5492, h_mem_hyp_494, h_step_hyp_3144⟩⟩ := N
  have h_card_lt_hyp : ConvexMeasureStruct30 ((h * sc.T) ^ 3) sc.T sc.T⁻¹ := ⟨h_le_hyp_1344, h_le_hyp_1528, hTS, h_eq_hyp_7790, hδ1, hδ2, ⟨sc.ω, hwit⟩⟩
  have hrows := CombinatoricsGraphNs1078.log_prop_lem_28 h_card_lt_hyp hr1 (y := S.st.y) (by linarith) hD0 h_le_hyp_1724 h_step_hyp_28538 h_mem_hyp_2902 S.st.rat
  set ϖ : ℝ≥0 := Real.toNNReal (2 / 5 * h) with h_step_hyp_1674
  have hϖ : (ϖ : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by linarith)
  have h_lt_hyp_1960 : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤
      (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact h_mem_hyp_1098
  have h_step_hyp_1538 : ∀ v : Option ℤ, WittSubspaceNs42 (ArtinDedekindLSeries.CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (coreArithmeticDef_846 r S.st.y))
      (((r : ℝ) + 1) ^ 2 * (R + sc.T⁻¹) + 20 * ((r : ℝ) + 1) *
          (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) *
          (1 + Real.log ((Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) / sc.T⁻¹)) + r + 2)
      ((((r + 1).choose 2 : ℕ) : ℝ) * D + ((r : ℝ) + 1) ^ 2 * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3) +
        ((r : ℝ) + 2) * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3))
      (((r : ℝ) + 1) ^ 2 * (o + sc.T⁻¹) + (2 * (r : ℝ) + r + 3) * sc.T⁻¹) := by
    intro v
    have := ArtinDedekindLSeries.CoreArithmeticNs32.log_card_le_lem_26 (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') h_card_lt_hyp v 0 (by rw [NNReal.coe_zero, add_zero]; exact h_exp_hyp_100) hσ1 h_step_hyp_59844 h_lt_hyp_1960
      (by rw [NNReal.coe_zero, add_zero]; exact heR) h_le_hyp_5946 hrows
    simpa only [NNReal.coe_zero, add_zero] using this
  have hsum : ∀ E : ℝ, ∑ i, ((ArtinDedekindLSeries.Filter.mvpolyPolyDef_574 (ArtinDedekindLSeries.Filter.injAbsDef_2 i) : ℝ≥0) : ℝ) * E = 10 * E := by
    intro E
    simp [Fin.sum_univ_three, ArtinDedekindLSeries.Filter.injAbsDef_2, ArtinDedekindLSeries.Filter.mvpolyPolyDef_574] <;> ring
  obtain ⟨h_step_hyp_3842, h_step_hyp_27134⟩ := h_mem_hyp_2336 w h_card_lt_hyp ϖ (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hϖ]; exact h_step_hyp_49914) CoreArithmeticNs286
    (fun v => ArtinDedekindLSeries.CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (coreArithmeticDef_846 r S.st.y))
    (fun _ => (((r + 1).choose 2 : ℕ) : ℝ) * D + ((r : ℝ) + 1) ^ 2 * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3) +
        ((r : ℝ) + 2) * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3))
    (ν := Real.sqrt ((r : ℝ) ^ 3) * coreArithmeticDef_414 S.st.y) h_step_hyp_16610 h_le_hyp_10610 (by positivity) (fun _ => h_eq_hyp_3258)
    (fun i => h_step_hyp_1538 _)
    (fun i => (ArtinDedekindLSeries.CoreArithmeticNs32.convex_measure_le_of_zmod_lem_44 (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') _ _ _).trans (CombinatoricsGraphNs1078.sqrt_le_lem_30 r _))
    (by rw [hϖ]; exact hc1) (by rw [hϖ]; exact norm_le_lem_26) (by rw [hsum, hϖ]; exact hc3)
  rw [hsum, hϖ] at h_step_hyp_3842
  have hcs : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (10 * (r : ℝ))⁻¹ := by push_cast; ring
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := convex_measure_prop_of_zmod_lem_308 h_card_lt_hyp (10 * r : ℝ≥0)⁻¹ (by rw [hcs]; exact hs1) det_eq_lem_132 h_le_hyp_13608 h_step_hyp_3842
  rw [hcs] at polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hfin := witt_subspace_prop_lem_1006 polynomial_rings_eq_of_mvpoly_poly_lem_560 hfR h_nat_deg_hyp_6 hfo
  refine ⟨hfin, fun X hX => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, hd⟩ := hfin X hX
    exact ⟨u, hu.range, hd⟩
  · show coreArithmeticDef_414 (ConvexMeasureNs1988.smul (10 * r : ℝ≥0)⁻¹ (ArtinDedekindLSeries.Filter.convexMeasureDef_876 ϖ CoreArithmeticNs286 _)) ≤ _
    rw [CoreArithmeticNs3184.convex_measure_eq_lem_2230, hcs]
    refine le_trans ?_ matrix_eq_lem_224
    gcongr
  · have hS' : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact h_le_hyp_5492
    have hw : ∀ i : Fin 3, TensorLiouvilleNs16 (ConvexMeasureNs1988.smul (ArtinDedekindLSeries.Filter.mvpolyPolyDef_574 (ArtinDedekindLSeries.Filter.injAbsDef_2 i))
        (ArtinDedekindLSeries.CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => q') (ArtinDedekindLSeries.Filter.injAbsDef_2 i) 0 (coreArithmeticDef_846 r S.st.y)))
        (sc.T ^ (1 / 1000 : ℝ)) (8 * r) 0 := by
      intro i
      refine convex_measure_prop_lem_278 (convex_measure_prop_lem_350 _ (ArtinDedekindLSeries.CoreArithmeticNs32.convex_measure_prop_of_log_prod_lem_4 (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') (ArtinDedekindLSeries.Filter.injAbsDef_2 i) 0 _ hS')) ?_ (by simp)
      have h_step_hyp_22396 : ((ArtinDedekindLSeries.Filter.mvpolyPolyDef_574 (ArtinDedekindLSeries.Filter.injAbsDef_2 i) : ℝ≥0) : ℝ) ≤ 4 := by
        fin_cases i <;> simp [ArtinDedekindLSeries.Filter.injAbsDef_2, ArtinDedekindLSeries.Filter.mvpolyPolyDef_574] <;> norm_num
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have h_dvd_hyp_98 := mul_le_mul_of_nonneg_right h_step_hyp_22396 (by positivity : (0 : ℝ) ≤ 2 * r)
      rw [NNReal.coe_zero, add_zero]
      linarith
    have matrix_linear_exists_lem_288 : IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
    have h_ne_zero_hyp_1776 : 0 < ϖ := by rw [← NNReal.coe_pos, hϖ]; linarith
    have hm := convex_measure_prop_lem_350 (10 * r : ℝ≥0)⁻¹
      (convex_measure_prop_lem_350 3 (convex_measure_prop_of_inj_lem_20 ArtinDedekindLSeries.Filter.inj_eq_lem_582 matrix_linear_exists_lem_288 (by norm_num) h_ne_zero_hyp_1776 CoreArithmeticNs286 hw))
    refine convex_measure_prop_lem_278 hm ?_ ?_
    · rw [hcs]; push_cast; linarith [h_mem_hyp_494]
    · rw [hcs, hϖ]; push_cast; linarith [h_step_hyp_3144]

end ArtinDedekindLSeries.CoreArithmeticNs130
