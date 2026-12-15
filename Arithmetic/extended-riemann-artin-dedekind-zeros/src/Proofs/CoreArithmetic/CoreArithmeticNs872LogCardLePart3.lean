module

public import Proofs.ConvexMeasure.CoreArithmeticNs872LogLe214
public import Proofs.CombinatoricsGraph.CoreArithmeticNs872CombinatoricsGraphEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBoxCompactAbsLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3612CoreArithmetic2964
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs54ZmodPred16
public import Proofs.CoreArithmetic.CoreArithmeticNs1842ZmodEq606
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1842CombinatoricsGraphLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem log_card_le_lem_296 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → AbelianHeightsNs136} {m e : ℕ} {f : σ → ℕ} {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (Fintype.card σ) →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n →
    (e : ℝ) * Real.log 2 ≤ h_step_hyp_47426 → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 → 0 ≤ ε → ε ≤ 1 / 2 →
    (∀ α, (P α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) → (∀ α, 5 * sc.n ≤ f α) → (∀ α, f α + 2 * sc.n ≤ e) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    AbelianHeightsNs16 w sc h η P (fun _ : σ => 2 ^ e) D R o ε →
    Nonempty (AbelianHeightsNs16 w sc h η (fun p : σ × Fin N => P p.1) (fun p : σ × Fin N => 2 ^ f p.1)
      (N * (D - h * (∑ α, AbelianHeightsNs136.wt (P α) η m 0 (TensorLiouvilleNs168.logDef_38 η) * ((e : ℝ) - f α)) * Real.log 2) +
        C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
      (Θ ^ 13 * Real.sqrt N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε + 2 * η)) := by
  obtain ⟨cr, core_arithmetic_eq_lem_22782⟩ := log_le_lem_834 hH
  obtain ⟨h_step_hyp_28548, h_step_hyp_43472, hmid⟩ := log_le_lem_214 cr
  obtain ⟨h_step_hyp_19470, hfr⟩ := convex_measure_prop_of_log_card_lem_80 cr
  obtain ⟨h_step_hyp_46326, h_step_hyp_40832, h_eq_hyp_6070⟩ := log_le_lem_594 hH cr
  obtain ⟨h_step_hyp_35916, h_step_hyp_41074, hcop⟩ := CombinatoricsGraphNs54.log_card_le_lem_128 hH
  obtain ⟨h_step_hyp_27076, h_step_hyp_49930, C, val_fld_5610, hnum⟩ := CoreArithmeticNs1842.log_card_le_lem_42 cr
  obtain ⟨h_step_hyp_40480, h_step_hyp_50504, hsup⟩ := log_le_lem_1588 hH
  refine ⟨max (max (max h_step_hyp_28548 h_step_hyp_19470) (max h_step_hyp_46326 h_step_hyp_35916)) (max h_step_hyp_27076 h_step_hyp_40480),
    max (max (max h_step_hyp_43472 cr) (max h_step_hyp_40832 h_step_hyp_41074)) (max h_step_hyp_49930 h_step_hyp_50504), C, val_fld_5610, ?_⟩
  intro ce hce
  simp only [max_le_iff] at hce
  obtain ⟨⟨⟨h_le_hyp_148, h_le_hyp_7268⟩, h_le_hyp_8636, h_step_hyp_60202⟩, h_step_hyp_3490, h_step_hyp_25856⟩ := hce
  obtain ⟨matrixDef_390, hM⟩ := hmid ce h_le_hyp_148
  obtain ⟨cF, hF⟩ := hfr ce h_le_hyp_7268
  obtain ⟨artinGaloisDef_92, hB⟩ := h_eq_hyp_6070 ce h_le_hyp_8636
  obtain ⟨mvpoly_poly_coeff_le_lem_92, h_mvpoly_poly_ne_zero_hyp_6⟩ := hcop ce h_step_hyp_60202
  obtain ⟨cN, hN⟩ := hnum ce h_step_hyp_3490
  obtain ⟨cS, hS⟩ := hsup ce h_step_hyp_25856
  refine ⟨max (max (max matrixDef_390 cF) (max artinGaloisDef_92 mvpoly_poly_coeff_le_lem_92)) (max cN cS), ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η σ _ _ _ P m e f D R o ε N hx hst h_step_hyp_14068 h_step_hyp_12692 hD0 h_le_hyp_6236 h_le_hyp_1724 h_le_hyp_14604 hm he hlo hε0 prop_fld_734 hP
    h_step_hyp_5260 hf2 hN1 hN2 s
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans hst.prime_val_lt_lem_2.prop_fld_1688
  have hh : 0 < h := by linarith
  have hη : 0 < η := hst.val_fld_6058
  have val_fld_128 : η ≤ 1 / 50 := hst.step.convex_measure_le_lem_2342.trans (by norm_num)
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hst.step.ge
  have h_le_hyp_1522 : h_step_hyp_47426 ≤ Θ := hst.prop_fld_430
  have sM := hst.mono (c' := matrixDef_390) (C₀' := h_step_hyp_43472) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have sF := hst.mono (c' := cF) (C₀' := cr) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have artin_galois_le_lem_508 := hst.mono (c' := artinGaloisDef_92) (C₀' := h_step_hyp_40832) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have IsCoreArithmeticEqPred2394 := hst.mono (c' := mvpoly_poly_coeff_le_lem_92) (C₀' := h_step_hyp_41074) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have convexMeasureDef_132 := hst.mono (c' := cN) (C₀' := h_step_hyp_49930) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have coreArithmeticDef_2286 := hst.mono (c' := cS) (C₀' := h_step_hyp_50504) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  set W : σ → ℝ := fun α => AbelianHeightsNs136.wt (P α) η m 0 (TensorLiouvilleNs168.logDef_38 η) with h_step_hyp_22118
  have hW : ∀ α, 0 ≤ W α ∧ W α ≤ sc.n := by
    intro α
    obtain ⟨h0, h1⟩ := convex_measure_le_lem_2490 (P := P α) (m := m) hη (hst.step.convex_measure_le_lem_2342.trans (by norm_num)) (hP α).2.1
    exact ⟨h0, h1.trans (by exact_mod_cast hm)⟩
  obtain ⟨h_step_hyp_58990, h_step_hyp_47758, h_step_hyp_25342, h_step_hyp_52160, h_step_hyp_61452, h_step_hyp_62384, h_step_hyp_17782, h_step_hyp_2480, h_step_hyp_34182, h_step_hyp_40894, h_step_hyp_4376, h_step_hyp_42122, h_step_hyp_41272, h_step_hyp_42922, h_step_hyp_22644, h_step_hyp_7468, h_step_hyp_16048⟩ :=
    hN (W := W) hx convexMeasureDef_132 hD0 h_le_hyp_6236 h_le_hyp_1724 h_le_hyp_14604 hε0 prop_fld_734 hlo he h_step_hyp_5260 hf2 hN1 hN2 hW
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_eq_hyp_6 : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    intro k; push_cast; exact Real.log_pow 2 k
  have hfe : ∀ α, (f α : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    intro α
    have : (f α : ℝ) ≤ e := by exact_mod_cast (le_trans (Nat.le_add_right _ _) (hf2 α))
    exact mul_le_mul_of_nonneg_right this polynomial_rings_mem_of_mvpoly_poly_lem_170.le
  have h_eq_hyp_1908 : Θ ^ 2 ≤ (N : ℝ) := (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)).trans hN1
  obtain ⟨log_height_finrank_le_lem_62, h_step_hyp_47996, -⟩ := h_mvpoly_poly_ne_zero_hyp_6 N hx IsCoreArithmeticEqPred2394 hm hP (fun _ => by rw [h_log_eq_hyp_6]; linarith) h_step_hyp_14068 h_step_hyp_12692 hD0 h_le_hyp_6236 h_le_hyp_1724 h_le_hyp_14604
    hε0 (by linarith) h_eq_hyp_1908 hN2 s
  obtain ⟨hsupp, -⟩ := hS (U := sc.T / 4) hx coreArithmeticDef_2286 hm le_rfl
  have h_step_hyp_23306 : ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (2 ^ e) ((P α).convex_measure_eq_lem_2594 h η)) := by
    intro α
    refine (hsupp (P α) (hP α)).1 _ ?_ ?_
    · rw [h_log_eq_hyp_6]; exact hlo
    · rw [h_log_eq_hyp_6]; linarith
  let J : ∀ α, w.ConvexMeasureNs1206 sc ((fun _ : σ => 2 ^ e) α) (convexMeasureDef_770 h η P α) := fun α => (h_step_hyp_23306 α).some
  have hcell : ∀ α, ∃ ζ : ZmodLogZmodStruct w sc (2 ^ f α) ((P α).convex_measure_eq_lem_2594 h η), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro α
    refine (hsupp _ (hP α)).2 _ ?_ ?_
    · rw [h_log_eq_hyp_6]
      have : (5 * sc.n : ℝ) ≤ f α := by exact_mod_cast h_step_hyp_5260 α
      push_cast
      exact mul_le_mul_of_nonneg_right this polynomial_rings_mem_of_mvpoly_poly_lem_170.le
    · rw [h_log_eq_hyp_6]; linarith [hfe α]
  set G := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (TensorLiouvilleNs168.logDef_38 η) with hG
  have hβ : G.β = h := by simp [hG, ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred]
  have h_step_hyp_10188 := hM (M := Fintype.card σ) (z := e * Real.log 2) hh hη val_fld_128 hx sM h_step_hyp_25342 he h_step_hyp_52160
  have hE : ∀ α : σ, 3 * sc.n * Real.log sc.Y ≤ (((fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ∧
      (((fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ≤ e * Real.log 2 := fun _ => ⟨hlo, le_rfl⟩
  obtain ⟨Ω, h_step_hyp_39358⟩ := hF (σ := σ) (P := P) (N := N) (e := fun _ : σ => e) (z := e * Real.log 2) hh hη val_fld_128 hx sF hm
    hP hst.step.names hE h_step_hyp_61452 h_step_hyp_62384
  obtain ⟨hB1, val_fld_2436, val_fld_5392⟩ := hB (w := w) (σ := σ) (P := P) (e := fun _ : σ => e) (z := e * Real.log 2) hx artin_galois_le_lem_508 hm hP
    he hE
  have hI : IsArtinGaloisEqPred1330 w.A := fun ℓ _ _ hx hx' => convex_measure_eq_lem_1334 w.exact ℓ hx hx'
  obtain ⟨CoreArithmeticNs3504, _, -, -, -, IsConvexMeasureExistsPred82⟩ := core_arithmetic_eq_lem_22782 w hI sc G Θ (e * Real.log 2) h_step_hyp_10188 σ N (convexMeasureDef_770 h η P) (fun _ : σ => 2 ^ e) Ω h_step_hyp_39358
    J (fun _ : σ => 2 ^ (e + 2 * sc.n)) (fun α => by rw [hβ]; exact hB1 α) (fun α => val_fld_2436 α)
    (fun α Q _ h1 h2 => val_fld_5392 α Q h1 h2) Finset.univ (fun α => 2 ^ f α) (fun α _ => h_step_hyp_17782 α)
    (fun α _ => by rw [hβ]; exact h_step_hyp_2480 α) (fun α _ => (hcell α).choose)
    (fun α _ X hX => (hcell α).choose_spec.finrank_abs_zmod_eq_lem X hX)
    (CombinatoricsGraphNs54.IsZmodPropPred8 N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) (ε + η)
    (fun X hX => ⟨log_height_finrank_le_lem_62 X hX, h_step_hyp_47996 J X hX⟩) h_step_hyp_34182 h_step_hyp_40894 (by positivity) (by rw [hβ]; exact h_step_hyp_4376)
    (by positivity) h_step_hyp_42122 (by positivity) h_step_hyp_41272
  obtain ⟨st⟩ := CoreArithmeticNs1842.core_arithmetic_prop_of_zmod_lem_12 (w := w) (sc := sc) (h := h) (η := η) (P := P) J
    (fun α _ => (hcell α).choose) (fun α _ => (hcell α).choose_spec) _ IsConvexMeasureExistsPred82
    (ε' := ε + 2 * η) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right h_step_hyp_16048 (Real.sqrt_nonneg _))
  have hsum : ∑ α ∈ Finset.univ, ArtinDedekindLSeries.sumIntegralDef_12 sc.n (convexMeasureDef_770 h η P α) *
        (Real.log (((fun _ : σ => 2 ^ e) α : ℕ) : ℝ) - Real.log (((fun α => 2 ^ f α) α : ℕ) : ℝ) -
          (2 * cr + 1) * Real.log (G.β * sc.T)) =
      ∑ α, h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) - (2 * cr + 1) * Real.log (h * sc.T)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    have h1 : ArtinDedekindLSeries.sumIntegralDef_12 sc.n (convexMeasureDef_770 h η P α) = h * W α := convex_measure_eq_lem_1684 hh hη hm (hP α)
    rw [h1, hβ, h_log_eq_hyp_6 e]
  obtain ⟨st', -⟩ := AbelianHeightsNs16.mono (D' := N * (D - h * (∑ α, AbelianHeightsNs136.wt (P α) η m 0 (TensorLiouvilleNs168.logDef_38 η) * ((e : ℝ) - f α)) *
      Real.log 2) + C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
    (R' := Θ ^ 13 * Real.sqrt N) (o' := Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε' := ε + 2 * η)
    (by
      show N * D + h - N * ∑ α ∈ Finset.univ, ArtinDedekindLSeries.sumIntegralDef_12 sc.n (convexMeasureDef_770 h η P α) *
          (Real.log (((fun _ : σ => 2 ^ e) α : ℕ) : ℝ) - Real.log (((fun α => 2 ^ f α) α : ℕ) : ℝ) -
            (2 * cr + 1) * Real.log (G.β * sc.T)) +
          ((Fintype.card σ * N : ℕ) : ℝ) * G.β *
            (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) ≤ _
      rw [hsum, hβ]
      exact h_step_hyp_22644)
    h_step_hyp_42922 h_step_hyp_7468 le_rfl st
  exact ⟨st'⟩

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872
