module

public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmetic1774
public import Proofs.ConvexMeasure.ConvexMeasureNs950ConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs872LogLe214
public import Proofs.CoreArithmetic.CoreArithmeticNs3612CoreArithmetic2964
public import Proofs.CoreArithmetic.CoreArithmeticNs1014CoreArithmeticEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1014CombinatoricsGraphEq
public import Proofs.CoreArithmetic.CutOutInWeightAbsSum
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem log_card_le_lem_10 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {θ : ℝ≥0} {K P : σ → AbelianHeightsNs136} {m e ex e₃ : ℕ} {D R o ε Λ e₀ U δ δ₁ : ℝ} (N : ℕ),
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (2 * Fintype.card σ) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n → (e : ℝ) * Real.log 2 ≤ h_step_hyp_47426 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → 0 ≤ ε → ε ≤ 1 / 2 →
    (∀ α, (K α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) → (∀ α, (P α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) →
    0 ≤ Λ → Λ ≤ Θ → 0 ≤ e₀ → e₀ ≤ sc.T ^ (-(1 / 2 : ℝ)) → ex ≤ e →
    3 * sc.n * Real.log sc.Y ≤ ex * Real.log 2 → Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ConvexMeasureStruct16 w sc h η σ θ K P e ex e₃ D R o ε (sc.T ^ (1 / 1000 : ℝ)) Λ e₀ (3 * sc.n * Real.log sc.Y) U δ δ₁ →
    ∃ v : ConvexMeasureNs1988 w (Box fun _ : σ × Fin N => 2 ^ ex),
      WittSubspaceNs42 v (Θ ^ 13 * Real.sqrt N)
        (N * (D - h * (∑ α, AbelianHeightsNs136.wt (convexMeasureDef_368 θ K α) η m 0 (TensorLiouvilleNs168.logDef_38 η)) * e * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
        (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
      TensorLiouvilleNs16 v (sc.T ^ (1 / 1000 : ℝ)) (Θ ^ 11 * N) (2 * N * e₀) ∧
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η fun p : σ × Fin N => P p.1) v (3 * sc.n * Real.log sc.Y) U δ ∧
      ∀ ζ : ∀ p : σ × Fin N, ZmodLogZmodStruct w sc (2 ^ e₃) (convexMeasureDef_770 h η (fun p : σ × Fin N => P p.1) p),
        (∀ p, ConvexMeasureNs1482.AbsZmodStruct2 (ζ p)) →
        Le IsZmodZmodEqPred20 v (ConvexMeasureNs1988.coreArithmeticDef_34 fun p => (ζ p).toConvexMeasureNs1988) (δ₁ * Real.sqrt (Fintype.card (σ × Fin N))) := by
  obtain ⟨cr, hdr⟩ := log_le_lem_1382 hH
  obtain ⟨h_step_hyp_28548, h_step_hyp_43472, hmid⟩ := log_le_lem_214 cr
  obtain ⟨h_step_hyp_19470, hfr⟩ := convex_measure_prop_of_log_card_lem_80 cr
  obtain ⟨h_step_hyp_46326, h_step_hyp_40832, h_eq_hyp_6070⟩ := log_le_lem_594 hH cr
  obtain ⟨h_step_hyp_35916, h_step_hyp_41074, hcop⟩ := CombinatoricsGraphNs54.log_card_le_lem_128 hH
  obtain ⟨h_step_hyp_27076, h_step_hyp_49930, C, val_fld_5610, hnum⟩ := CoreArithmeticNs1014.log_card_le_lem_164 cr
  obtain ⟨h_step_hyp_40480, h_step_hyp_50504, hsup⟩ := log_le_lem_1588 hH
  obtain ⟨h_step_hyp_58848, hfac⟩ := core_arithmetic_le_lem_4942 0
  refine ⟨max (max (max h_step_hyp_28548 h_step_hyp_19470) (max h_step_hyp_46326 h_step_hyp_35916)) (max (max h_step_hyp_27076 h_step_hyp_40480) h_step_hyp_58848),
    max (max (max h_step_hyp_43472 cr) (max h_step_hyp_40832 h_step_hyp_41074)) (max h_step_hyp_49930 h_step_hyp_50504), C, val_fld_5610, ?_⟩
  intro ce hce
  simp only [max_le_iff] at hce
  obtain ⟨⟨⟨h_le_hyp_148, h_le_hyp_7268⟩, h_le_hyp_8636, h_step_hyp_60202⟩, ⟨h_step_hyp_3490, h_step_hyp_25856⟩, h_step_hyp_2956⟩ := hce
  obtain ⟨matrixDef_390, hM⟩ := hmid ce h_le_hyp_148
  obtain ⟨cF, hF⟩ := hfr ce h_le_hyp_7268
  obtain ⟨artinGaloisDef_92, hB⟩ := h_eq_hyp_6070 ce h_le_hyp_8636
  obtain ⟨mvpoly_poly_coeff_le_lem_92, h_mvpoly_poly_ne_zero_hyp_6⟩ := hcop ce h_step_hyp_60202
  obtain ⟨cN, hN⟩ := hnum ce h_step_hyp_3490
  obtain ⟨cS, hS⟩ := hsup ce h_step_hyp_25856
  obtain ⟨convexMeasureDef_830, h_supp_finite_hyp_2⟩ := hfac ce h_step_hyp_2956
  refine ⟨max (max (max matrixDef_390 cF) (max artinGaloisDef_92 mvpoly_poly_coeff_le_lem_92)) (max (max cN cS) convexMeasureDef_830), ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η σ _ _ _ θ K P m e ex e₃ D R o ε Λ e₀ U δ δ₁ N hx hst val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_14068 h_step_hyp_12692 hD0 h_le_hyp_6236
    h_le_hyp_1724 h_le_hyp_14604 hm he prop_fld_1244 hδ1 h_le_hyp_2888 h_step_hyp_23894 hε0 prop_fld_734 hK hP h_le_hyp_6862 h_step_hyp_10550 h_le_hyp_13278 h_le_hyp_6262 hex hlo hN1 hN2 matrix_linear_le_lem_1054
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans hst.prime_val_lt_lem_2.prop_fld_1688
  have hh : 0 < h := by linarith
  have hη : 0 < η := hst.val_fld_6058
  have val_fld_128 : η ≤ 1 / 50 := hst.step.convex_measure_le_lem_2342.trans (by norm_num)
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hst.step.ge
  have hcard : Fintype.card (σ ⊕ σ) ≤ 2 * Fintype.card σ := by rw [Fintype.card_sum]; omega
  have sM := hst.mono (c' := matrixDef_390) (C₀' := h_step_hyp_43472) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have sF := hst.mono (c' := cF) (C₀' := cr) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have artin_galois_le_lem_508 := hst.mono (c' := artinGaloisDef_92) (C₀' := h_step_hyp_40832) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have IsCoreArithmeticEqPred2394 := hst.mono (c' := mvpoly_poly_coeff_le_lem_92) (C₀' := h_step_hyp_41074) hx (by simp [le_max_iff]) (by simp [le_max_iff]) hcard
  have convexMeasureDef_132 := hst.mono (c' := cN) (C₀' := h_step_hyp_49930) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have coreArithmeticDef_2286 := hst.mono (c' := cS) (C₀' := h_step_hyp_50504) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have h_step_hyp_38604 := hst.mono (c' := convexMeasureDef_830) (C₀' := 0) hx (by simp [le_max_iff]) (Nat.zero_le _) le_rfl
  obtain ⟨-, -, -, -, -, -, h_card_lt_hyp, -⟩ := h_supp_finite_hyp_2 hx h_step_hyp_38604
  set IsPolynomialRingsExistsPred124 : σ ⊕ σ → AbelianHeightsNs136 := Sum.elim P (convexMeasureDef_368 θ K) with h_step_hyp_22716
  have h_le_hyp_12414 : ∀ α, (IsPolynomialRingsExistsPred124 α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η) := by
    rintro (i | i)
    · exact hP i
    · exact core_arithmetic_prop_lem_2094 θ hK i
  set W : σ → ℝ := fun i => AbelianHeightsNs136.wt (convexMeasureDef_368 θ K i) η m 0 (TensorLiouvilleNs168.logDef_38 η) with h_step_hyp_22118
  have hW : ∀ i, 0 ≤ W i ∧ W i ≤ sc.n := by
    intro i
    obtain ⟨h0, h1⟩ := convex_measure_le_lem_2490 (P := convexMeasureDef_368 θ K i) (m := m) hη (hst.step.convex_measure_le_lem_2342.trans (by norm_num))
      (core_arithmetic_prop_lem_2094 θ hK i).2.1
    exact ⟨h0, h1.trans (by exact_mod_cast hm)⟩
  obtain ⟨h_step_hyp_58990, h_step_hyp_47758, h_step_hyp_25342, h_step_hyp_52160, h_step_hyp_61452, h_step_hyp_62384, h_step_hyp_17782, h_step_hyp_2480, h_step_hyp_34182, h_step_hyp_40894, h_step_hyp_4376, h_step_hyp_42122, h_step_hyp_41272, h_step_hyp_44578, h_step_hyp_44074, h_step_hyp_23844, h_step_hyp_15714, h_step_hyp_50788,
    h_step_hyp_42922, h_step_hyp_22644, h_step_hyp_7468⟩ := hN (W := W) hx convexMeasureDef_132 hD0 h_le_hyp_6236 h_le_hyp_1724 h_le_hyp_14604 hε0 prop_fld_734 h_le_hyp_6862 h_step_hyp_10550 hex hlo he hN1 hN2 hW
  obtain ⟨s, h_step_hyp_53600, h_step_hyp_54034, mvpoly_poly_ideal_exists_lem_42⟩ := CoreArithmeticNs1014.log_le_lem_518 matrix_linear_le_lem_1054 N
  have h_le_hyp_1522 : h_step_hyp_47426 ≤ Θ := hst.prop_fld_430
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_le_hyp_996 : (ex : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    have : (ex : ℝ) ≤ e := by exact_mod_cast hex
    exact mul_le_mul_of_nonneg_right this polynomial_rings_mem_of_mvpoly_poly_lem_170.le
  have h_log_eq_hyp_6 : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    intro k; push_cast; exact Real.log_pow 2 k
  have h_log_hyp_70 : ∀ α, Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rintro (i | i)
    · simp only [Sum.elim_inl]; rw [h_log_eq_hyp_6]; linarith
    · simp only [Sum.elim_inr]; rw [h_log_eq_hyp_6]
  have h_eq_hyp_1908 : Θ ^ 2 ≤ (N : ℝ) := (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)).trans hN1
  obtain ⟨log_height_finrank_le_lem_62, h_step_hyp_47996, h_step_hyp_41986⟩ := h_mvpoly_poly_ne_zero_hyp_6 N hx IsCoreArithmeticEqPred2394 hm h_le_hyp_12414 (fun α => (h_log_hyp_70 α).trans (he.trans h_le_hyp_1522)) h_step_hyp_14068 h_step_hyp_12692 hD0
    h_le_hyp_6236 h_le_hyp_1724 h_le_hyp_14604 hε0 (by linarith) h_eq_hyp_1908 hN2 s
  obtain ⟨hsupp, -⟩ := hS (U := sc.T / 4) hx coreArithmeticDef_2286 hm le_rfl
  have h_step_hyp_23306 : ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α)
      ((IsPolynomialRingsExistsPred124 α).convex_measure_eq_lem_2594 h η)) := by
    intro α
    refine (hsupp (IsPolynomialRingsExistsPred124 α) (h_le_hyp_12414 α)).1 _ ?_ ?_
    · rcases α with i | i
      · simp only [Sum.elim_inl]; rw [h_log_eq_hyp_6]; exact hlo
      · simp only [Sum.elim_inr]; rw [h_log_eq_hyp_6]; linarith
    · linarith [h_log_hyp_70 α]
  let J : ∀ α, w.ConvexMeasureNs1206 sc (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α) (convexMeasureDef_770 h η IsPolynomialRingsExistsPred124 α) :=
    fun α => (h_step_hyp_23306 α).some
  have hcell : ∀ i : σ, ∃ ζ : ZmodLogZmodStruct w sc (2 ^ (5 * sc.n)) ((convexMeasureDef_368 θ K i).convex_measure_eq_lem_2594 h η), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro i
    refine (hsupp _ (core_arithmetic_prop_lem_2094 θ hK i)).2 _ ?_ ?_
    · rw [h_log_eq_hyp_6]; push_cast; exact le_rfl
    · rw [h_log_eq_hyp_6]; push_cast; exact h_step_hyp_47758
  set G := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (TensorLiouvilleNs168.logDef_38 η) with hG
  have hβ : G.β = h := by simp [hG, ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred]
  have h_step_hyp_10188 := hM (M := 2 * Fintype.card σ) (z := e * Real.log 2) hh hη val_fld_128 hx sM h_step_hyp_25342 he h_step_hyp_52160
  have hE : ∀ α, 3 * sc.n * Real.log sc.Y ≤ ((Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ∧
      ((Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    rintro (i | i)
    · exact ⟨hlo, h_log_le_hyp_996⟩
    · exact ⟨hlo.trans h_log_le_hyp_996, le_rfl⟩
  have h_card_le_hyp_268 : (Fintype.card (σ ⊕ σ) : ℝ) ≤ Θ := (Nat.cast_le.mpr hcard).trans hst.step.names
  obtain ⟨Ω, h_step_hyp_39358⟩ := hF (σ := σ ⊕ σ) (P := IsPolynomialRingsExistsPred124) (N := N) (e := Sum.elim (fun _ : σ => ex) (fun _ : σ => e))
    (z := e * Real.log 2) hh hη val_fld_128 hx sF hm h_le_hyp_12414 h_card_le_hyp_268 hE h_step_hyp_61452 h_step_hyp_62384
  have h_ne_zero_hyp_1862 : (fun α : σ ⊕ σ => 2 ^ (Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α)) =
      Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) := by
    funext α; rcases α with i | i <;> rfl
  rw [h_ne_zero_hyp_1862] at h_step_hyp_39358
  obtain ⟨hB1, val_fld_2436, val_fld_5392⟩ := hB (w := w) (σ := σ ⊕ σ) (P := IsPolynomialRingsExistsPred124) (e := Sum.elim (fun _ : σ => ex) (fun _ : σ => e))
    (z := e * Real.log 2) hx artin_galois_le_lem_508 hm h_le_hyp_12414 he hE
  have hI : IsArtinGaloisEqPred1330 w.A := fun ℓ _ _ hx hx' => convex_measure_eq_lem_1334 w.exact ℓ hx hx'
  have hsum : ∑ i : σ, ArtinDedekindLSeries.sumIntegralDef_12 sc.n (convexMeasureDef_770 h η IsPolynomialRingsExistsPred124 (Sum.inr i)) *
        (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
          Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) =
      ∑ i, h * W i * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
        (2 * cr + 1) * Real.log (h * sc.T)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ArtinDedekindLSeries.sumIntegralDef_12 sc.n (convexMeasureDef_770 h η IsPolynomialRingsExistsPred124 (Sum.inr i)) = h * W i := convex_measure_eq_lem_1684 hh hη hm (core_arithmetic_prop_lem_2094 θ hK i)
    rw [h1, hβ]
    simp only [Sum.elim_inr]
    rw [h_log_eq_hyp_6 e]
  obtain ⟨CoreArithmeticNs3504, _, y', -, -, h_step_hyp_37330, h_step_hyp_48954, h_step_hyp_3296, h_le_hyp_3490⟩ := hdr w hI sc G Θ (e * Real.log 2) h_step_hyp_10188 σ σ N
    (convexMeasureDef_770 h η IsPolynomialRingsExistsPred124) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) Ω h_step_hyp_39358 J
    (fun α => 2 ^ (Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α + 2 * sc.n))
    (by intro α; rw [hβ]; rcases α with i | i
        · exact hB1 (Sum.inl i)
        · exact hB1 (Sum.inr i))
    (by intro α; rcases α with i | i
        · exact val_fld_2436 (Sum.inl i)
        · exact val_fld_2436 (Sum.inr i))
    (by intro α Q _ h1 h2; rcases α with i | i
        · exact val_fld_5392 (Sum.inl i) Q h1 h2
        · exact val_fld_5392 (Sum.inr i) Q h1 h2)
    (fun _ : σ => 2 ^ (5 * sc.n)) (fun _ => h_step_hyp_17782) (fun _ => by rw [hβ]; exact h_step_hyp_2480)
    (fun i => (hcell i).choose) (fun i X hX => (hcell i).choose_spec.finrank_abs_zmod_eq_lem X hX)
    (CombinatoricsGraphNs54.IsZmodPropPred8 N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) (ε + η)
    (fun X hX => ⟨log_height_finrank_le_lem_62 X hX, h_step_hyp_47996 J X hX⟩) h_step_hyp_34182 h_step_hyp_40894 (by positivity) (by rw [hβ]; exact h_step_hyp_4376)
    (by positivity) h_step_hyp_42122 (by positivity) h_step_hyp_41272 (h * sc.T ^ 2) sc.T sc.T⁻¹ h_card_lt_hyp h_step_hyp_44074 (by rw [hβ]; exact h_step_hyp_44578)
    (by
      show N * D + h - N * ∑ i : σ, ArtinDedekindLSeries.sumIntegralDef_12 sc.n (convexMeasureDef_770 h η IsPolynomialRingsExistsPred124 (Sum.inr i)) *
          (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
            Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) +
          ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * G.β *
            (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) ≤ h * sc.T ^ 2 / 10 ^ 9
      rw [hsum, hβ]
      exact h_step_hyp_23844)
  refine ⟨y', ?_, ?_, ?_, ?_⟩
  · refine witt_subspace_prop_lem_1006 h_step_hyp_37330 h_step_hyp_42922 ?_ h_step_hyp_7468
    show N * D + h - N * ∑ i : σ, ArtinDedekindLSeries.sumIntegralDef_12 sc.n (convexMeasureDef_770 h η IsPolynomialRingsExistsPred124 (Sum.inr i)) *
        (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
          Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * G.β *
          (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) +
        sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ _
    rw [hsum, hβ]
    exact h_step_hyp_22644
  · have h1 := h_step_hyp_48954 _ _ _ (h_step_hyp_41986 _ _ _ h_step_hyp_53600) h_step_hyp_15714
    refine convex_measure_prop_lem_278 h1 h_step_hyp_50788 ?_
    have : (0 : ℝ) ≤ N * e₀ := by positivity
    linarith
  · intro Q _ hQ h_log_le_hyp_894 h_step_hyp_23598
    have h1 := h_step_hyp_3296 _ _ (h_step_hyp_54034 Q hQ h_log_le_hyp_894 h_step_hyp_23598)
    rw [Fintype.card_prod, Fintype.card_fin]
    exact h1
  · intro ζ hζ
    have h1 := h_le_hyp_3490 _ (fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)) _ (mvpoly_poly_ideal_exists_lem_42 ζ hζ)
    rw [Fintype.card_prod, Fintype.card_fin]
    have hact : (IsZmodZmodEqPred20 (Q := fun _ : σ × Fin N => 2 ^ ex) (q := fun _ : σ × Fin N => 2 ^ e₃)) =
        IsCoreArithmeticIffPred66 (fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)) := by
      funext X d k
      simp [IsCoreArithmeticIffPred66, IsZmodZmodEqPred20]
    rw [hact]
    exact h1

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872
