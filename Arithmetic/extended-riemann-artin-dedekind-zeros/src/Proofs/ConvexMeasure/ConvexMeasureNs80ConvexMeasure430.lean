module

public import Proofs.CoreArithmetic.ConvexMeasureNs80CoreArithmetic1222
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
public import Proofs.ConvexMeasure.ConvexMeasureNs80LogCardLe
public import Proofs.ConvexMeasure.ConvexMeasureNs80ConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2200MonoEqZero
public import Proofs.ConvexMeasure.CoreArithmeticNs2200LogExpLe
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

private theorem convex_measure_prop_lem_430 {σ : Type} {P : σ → AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0)
    (hP : ∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) (α : σ) : (convexMeasureDef_368 θ P α).ConvexMeasureSitesNs2 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k coeff_ne_zero_of_val_lem => ?_⟩
  · show min (P α b k) θ ≤ min (P α a k) θ
    exact min_le_min_right θ (h1 k hab)
  · show min (P α i k) θ ≤ 1
    exact (min_le_left _ _).trans (h2 i k)
  · show min (P α i k) θ = 0
    rw [h3 i k hi]
    exact min_eq_left bot_le
  · refine h4 i k fun h0 => coeff_ne_zero_of_val_lem ?_
    show min (P α i k) θ = 0
    rw [h0]
    exact min_eq_left bot_le

private theorem convex_measure_eq_lem_1048 {σ : Type} (P : σ → AbelianHeightsNs136) :
    convexMeasureDef_692 2 (Sum.elim (convexMeasureDef_368 (1 / 2) P) (convexMeasureDef_176 (1 / 2) P)) = coreArithmeticDef_1222 P := by
  funext x
  cases x <;> rfl

private theorem log_le_lem_438 (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
  push_cast
  rw [Real.log_pow]

private theorem log_le_lem_790 {k l : ℕ} (artin_galois_exists_lem_838 : k ≤ l) :
    Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log ((2 ^ l : ℕ) : ℝ) := by
  rw [log_le_lem_438, log_le_lem_438]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast artin_galois_exists_lem_838) (Real.log_nonneg (by norm_num))

private theorem convex_measure_le_lem_1018 {T : ℝ} {a b j : ℕ} (hT : 1 ≤ T) (h_step_hyp_1460 : T ^ 10 ≤ (2 : ℝ) ^ j)
    (hab : a + j ≤ b) : ((2 ^ a : ℕ) : ℝ) * T ^ 4 ≤ ((2 ^ b : ℕ) : ℝ) := by
  push_cast
  have h4 : T ^ 4 ≤ T ^ 10 := pow_le_pow_right₀ hT (by norm_num)
  calc (2 : ℝ) ^ a * T ^ 4 ≤ 2 ^ a * 2 ^ j := mul_le_mul_of_nonneg_left (h4.trans h_step_hyp_1460) (by positivity)
    _ = 2 ^ (a + j) := (pow_add 2 a j).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem log_card_le_lem_256 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → AbelianHeightsNs136} {D R o ε S S₁ h_step_hyp_30626 : ℝ} (e j : ℕ),
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → zc ≤ Real.log ((2 ^ (e - 2 * j) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 →
    2 * (Fintype.card σ : ℝ) * z ≤ S₁ → 10 ^ 5 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → R ≤ S₁ / 8 → D ≤ S / 10 ^ 11 →
    e * Real.log 2 + 60 * Real.log sc.T ≤ U →
    lo + (c + 30) * Real.log sc.T ≤ U - 30 * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 →
    2 * j ≤ e →
    ∀ s : AbelianHeightsNs16 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : AbelianHeightsNs16 w sc h η (coreArithmeticDef_1222 P) (fun _ => 2 ^ (e - 2 * j)) (2 * D + 50 * S₁ ^ 6 * Real.log S)
          (2 * R + 5000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + h_step_hyp_30626) (2 * o + 70 * h_step_hyp_30626)
          (2 * ε + 4 * o₁ sc),
        s'.y = core_arithmetic_prop_of_inj_lem 1 (fun _ => 2 ^ (e - 2 * j))
          ((ConvexMeasureNs1482.IsZmodZmodPropPred10 (1 / 2) (fun _ : σ => 2 ^ (e - j)) s.y).smul 2) ∧
        ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) s.y lo U δ →
          ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (coreArithmeticDef_1222 P)) s'.y lo (U - 30 * Real.log sc.T) (2 * δ + 4 * o₁ sc) := by
  obtain ⟨c₁, hsplit⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.log_card_le_lem_84
  obtain ⟨c₂, nat_deg_eq_of_mvpoly_poly_lem_12⟩ := log_card_le_lem_280
  obtain ⟨c₃, hres⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.log_card_le_lem_160
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P D R o ε S S₁ h_step_hyp_30626 e j hT hce hSup hP deriv_card_coeff_prop_lem h_norm_hyp_18 matrix_linear_eq_lem_13028 hcard h_eq_hyp_1778
    h_step_hyp_35856 h_le_hyp_15132 hS hR hD hU hlo h_log_le_hyp_308 h_cont_hyp_160 hUT h_step_hyp_1460 h_step_hyp_26426 h_le_hyp_12018 s
  rw [← convex_measure_eq_lem_1048 P]
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_6406 : (2 : ℝ) ≤ sc.T := le_trans ((by norm_num : (2 : ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_eq_hyp_4798 : ∀ c, c ≤ max c₁ (max c₂ c₃) → sc.e ≤ (sc.T ^ c)⁻¹ := fun c hc =>
    hce.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hc))
  have h_le_hyp_1344 := h_eq_hyp_1778.prop_fld_1016
  have h_le_hyp_4056 := h_eq_hyp_1778.prop_fld_2148
  have hδ1 := h_eq_hyp_1778.prop_fld_1112
  have hδ2 := h_eq_hyp_1778.prop_fld_2226
  have prop_fld_1244 : 0 ≤ h_step_hyp_30626 := le_trans (by positivity) hδ1
  have h_log_hyp_372 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_log_le_hyp_826 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hy0 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_log_hyp_372
  have hx0 : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) h_log_le_hyp_826
  have hcz : 0 ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_step_hyp_8424 : (Fintype.card (σ ⊕ σ) : ℝ) = 2 * Fintype.card σ := by
    rw [Fintype.card_sum]
    push_cast
    ring
  have hσ2 : 1 ≤ Fintype.card (σ ⊕ σ) := by
    rw [Fintype.card_sum]; omega
  have hloc : ∀ c' : ℕ, c' ≤ max c₁ (max c₂ c₃) →
      lo + (c' + 30) * Real.log sc.T ≤ U - 30 * Real.log sc.T := fun c' hc' => by
    have hm := mul_le_mul_of_nonneg_right
      (show (c' : ℝ) ≤ ((max c₁ (max c₂ c₃) : ℕ) : ℝ) by exact_mod_cast hc') hL
    linarith
  have h_step_hyp_56404 : Real.sqrt (Fintype.card (σ ⊕ σ) * z) = Real.sqrt 2 * Real.sqrt (Fintype.card σ * z) := by
    rw [h_step_hyp_8424, mul_assoc, Real.sqrt_mul (by norm_num)]
  have det_eq_lem_132 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hx2 : Real.sqrt 2 * (Real.sqrt (Fintype.card σ * z) * Real.log S₁) ≤
      3 / 2 * (Real.sqrt (Fintype.card σ * z) * Real.log S₁) := mul_le_mul_of_nonneg_right det_eq_lem_132 hx0
  have h_step_hyp_27312 : ∀ {k : ℕ}, k ≤ e → Real.log ((2 ^ k : ℕ) : ℝ) ≤ e * Real.log 2 := fun hk =>
    (log_le_lem_790 hk).trans (le_of_eq (log_le_lem_438 e))
  have h_log_le_hyp_376 : zc ≤ Real.log ((2 ^ (e - j) : ℕ) : ℝ) := deriv_card_coeff_prop_lem.trans (log_le_lem_790 (by omega))
  have h_step_hyp_62572 : zc ≤ Real.log ((2 ^ e : ℕ) : ℝ) := deriv_card_coeff_prop_lem.trans (log_le_lem_790 (by omega))
  have h_step_hyp_56240 : ∀ α : σ ⊕ σ,
      zc ≤ Real.log ((Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j)) α : ℕ) : ℝ) := by
    rintro (a | a)
    exacts [h_step_hyp_62572, h_log_le_hyp_376]
  have h_mem_hyp_2646 : ∀ α : σ ⊕ σ,
      Real.log ((Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j)) α : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rintro (a | a)
    exacts [h_step_hyp_27312 le_rfl, h_step_hyp_27312 (by omega)]
  have hP' : ∀ α, (Sum.elim (convexMeasureDef_368 (1 / 2) P) (convexMeasureDef_176 (1 / 2) P) α).ConvexMeasureSitesNs2 m k₀ k₁ := by
    rintro (a | a)
    exacts [convex_measure_prop_lem_430 _ hP a, convex_measure_prop_lem_948 _ hP a]
  have hκ : ∀ α i k, (2 : ℝ≥0) * Sum.elim (convexMeasureDef_368 (1 / 2) P) (convexMeasureDef_176 (1 / 2) P) α i k ≤ 1 := by
    rintro (a | a) i k
    · show 2 * min (P a i k) (1 / 2) ≤ 1
      calc (2 : ℝ≥0) * min (P a i k) (1 / 2) ≤ 2 * (1 / 2) := by gcongr; exact min_le_right _ _
        _ = 1 := by norm_num
    · show 2 * (P a i k - 1 / 2) ≤ 1
      have h1 : P a i k - 1 / 2 ≤ 1 / 2 := by
        rw [tsub_le_iff_right, add_halves]
        exact (hP a).2.1 i k
      calc (2 : ℝ≥0) * (P a i k - 1 / 2) ≤ 2 * (1 / 2) := by gcongr
        _ = 1 := by norm_num
  have hθ : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  obtain ⟨s₁, hy₁, hab₁⟩ := hsplit (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U) (zc := zc) (z := z) (P := P) (q := fun _ => 2 ^ e) (1 / 2)
    (fun _ => 2 ^ (e - j)) hT (h_eq_hyp_4798 c₁ (le_max_left _ _)) hSup hP (fun _ => h_step_hyp_62572)
    (fun _ => (h_step_hyp_27312 le_rfl).trans h_norm_hyp_18) matrix_linear_eq_lem_13028 (by linarith) h_eq_hyp_1778 (by linarith) (by linarith)
    (by linarith) (fun _ => by linarith [h_step_hyp_27312 (le_refl e)]) (by linarith [hloc c₁ (le_max_left _ _)]) h_log_le_hyp_308 hUT hθ
    (by norm_num) (fun _ => convex_measure_le_lem_1018 val_fld_5822 h_step_hyp_1460 (by omega)) (fun _ => h_log_le_hyp_376) h_cont_hyp_160 (by linarith) s
  obtain ⟨s₂, hy₂, hab₂⟩ := nat_deg_eq_of_mvpoly_poly_lem_12 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T) (zc := zc) (z := z) (σ := σ ⊕ σ)
    (P := Sum.elim (convexMeasureDef_368 (1 / 2) P) (convexMeasureDef_176 (1 / 2) P))
    (q := Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j))) (2 : ℝ≥0) hT
    (h_eq_hyp_4798 c₂ (le_trans (le_max_left _ _) (le_max_right _ _))) (ConvexMeasureNs848.mono (by linarith) hSup) hP' h_step_hyp_56240
    (fun α => (h_mem_hyp_2646 α).trans h_norm_hyp_18) matrix_linear_eq_lem_13028 (by rw [h_step_hyp_8424]; linarith) h_eq_hyp_1778 (by push_cast; linarith)
    (by rw [h_step_hyp_8424]; linarith) (by push_cast; linarith) (fun α => by linarith [h_mem_hyp_2646 α])
    (by linarith [hloc c₂ (le_trans (le_max_left _ _) (le_max_right _ _))]) h_log_le_hyp_308 hσ2
    (by linarith) (by norm_num) (by norm_num) hκ s₁
  obtain ⟨s₃, h_ne_zero_hyp_1500, h_step_hyp_39372⟩ := hres (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T - 10 * Real.log sc.T) (zc := zc) (z := z) (σ := σ ⊕ σ)
    (P := convexMeasureDef_692 2 (Sum.elim (convexMeasureDef_368 (1 / 2) P) (convexMeasureDef_176 (1 / 2) P)))
    (q := Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j))) (fun _ => 2 ^ (e - 2 * j)) hT
    (h_eq_hyp_4798 c₃ (le_trans (le_max_right _ _) (le_max_right _ _))) (ConvexMeasureNs848.mono (by linarith) hSup)
    (fun α => by rw [convex_measure_eq_lem_1048 P]; exact abs_eq_lem_196 hP α) h_step_hyp_56240 (fun α => (h_mem_hyp_2646 α).trans h_norm_hyp_18) matrix_linear_eq_lem_13028
    (by rw [h_step_hyp_8424]; linarith) h_eq_hyp_1778 (by push_cast; linarith) (by rw [h_step_hyp_8424]; linarith)
    (by push_cast; linarith) (fun α => by linarith [h_mem_hyp_2646 α])
    (by linarith [hloc c₃ (le_trans (le_max_right _ _) (le_max_right _ _))]) h_log_le_hyp_308 (by linarith)
    (by
      rintro (a | a)
      exacts [convex_measure_le_lem_1018 val_fld_5822 h_step_hyp_1460 (by omega), convex_measure_le_lem_1018 val_fld_5822 h_step_hyp_1460 (by omega)])
    (fun _ => deriv_card_coeff_prop_lem) hσ2 s₂
  obtain ⟨s₄, h_step_hyp_61204⟩ := AbelianHeightsNs16.mono (D' := 2 * D + 50 * S₁ ^ 6 * Real.log S)
    (R' := 2 * R + 5000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + h_step_hyp_30626) (o' := 2 * o + 70 * h_step_hyp_30626)
    (ε' := 2 * ε + 4 * o₁ sc) (by push_cast; linarith) (by rw [h_step_hyp_56404]; push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith) s₃
  refine ⟨s₄, ?_, fun δ hδ => ?_⟩
  · rw [h_step_hyp_61204, h_ne_zero_hyp_1500, hy₂, hy₁]
  · rw [h_step_hyp_61204]
    exact convex_measure_prop_lem_32 (by linarith) (by push_cast; linarith) (h_step_hyp_39372 _ (hab₂ _ (hab₁ δ hδ)))

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80
