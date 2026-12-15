module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482LogCardZmod
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3054LogLe964

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs3054

theorem convex_measure_le_lem_3650 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) : 3 * ConvexMeasureNs1482.tendstoDef sc 4 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  set x := sc.T ^ ((2 : ℝ) / 243) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx3 : 3 ≤ x := by
    have hx2 : x ^ (243 : ℕ) = sc.T ^ (2 : ℕ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
    by_contra h_eq_hyp_2556
    have hlt : x < 3 := lt_of_not_ge h_eq_hyp_2556
    have h1 : x ^ (243 : ℕ) < 3 ^ (243 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : sc.T ≤ sc.T ^ (2 : ℕ) := le_self_pow₀ val_fld_5822 (by norm_num)
    have h3 : (3 : ℝ) ^ (243 : ℕ) ≤ 10 ^ 5000 :=
      calc (3 : ℝ) ^ (243 : ℕ) ≤ 10 ^ (243 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h5 : sc.T ^ (2 : ℕ) < sc.T ^ (2 : ℕ) :=
      calc sc.T ^ (2 : ℕ) = x ^ (243 : ℕ) := hx2.symm
        _ < 3 ^ (243 : ℕ) := h1
        _ ≤ 10 ^ 5000 := h3
        _ ≤ sc.T := hT.1
        _ ≤ sc.T ^ (2 : ℕ) := h2
    exact lt_irrefl _ h5
  have matrix_linear_eq_lem_8308 : ConvexMeasureNs1482.tendstoDef sc 5 = x * ConvexMeasureNs1482.tendstoDef sc 4 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [hx, ← Real.rpow_add val_fld_2864]
    norm_num
  have h4 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  rw [matrix_linear_eq_lem_8308]
  nlinarith

theorem log_card_le_lem_308 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → AbelianHeightsNs136} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_hyp_30626 : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    θ ≤ 1 → (∀ α, q' α ∣ q α ∧ (q' α : ℝ) * sc.T ^ c ≤ q α ∧ zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ → 0 ≤ zc →
    ∀ s : AbelianHeightsNs16 w sc h η P q D R o ε,
      ∃ s' : AbelianHeightsNs16 w sc h η (convexMeasureDef_176 θ P) q (D + S₁ ^ 6 * Real.log S) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 5 * h_step_hyp_30626) (ε + o₁ sc),
        s'.y = card_prop_lem_8 θ s.y ∧ ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) s.y lo U δ →
          ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_176 θ P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  obtain ⟨cc, hcc⟩ := ConvexMeasureNs1482.log_exists_lem_70
  obtain ⟨matrix_deriv_coeff_eq_lem, hca⟩ := ConvexMeasureNs1482.log_card_zmod_le_lem_12
  refine ⟨max cc matrix_deriv_coeff_eq_lem, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_hyp_30626 θ q' _ hT _ hsup h_step_hyp_22166 deriv_card_coeff_prop_lem hqz matrix_linear_eq_lem_13028 h_ne_zero_hyp_434
    h_card_lt_hyp hRS val_fld_1746 h_mem_hyp_3828 h_mem_hyp_3974 h_log_le_hyp_304 h_log_le_hyp_308 hU hθ hq' hM1 h_step_hyp_62572 s
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_6406 : (2 : ℝ) ≤ sc.T :=
    le_trans (by norm_num) (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT.1)
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_le_hyp_690 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) val_fld_6406
  have h_step_hyp_19836 : ∀ n : ℕ, (1 : ℝ) ≤ sc.T ^ n := fun n => one_le_pow₀ val_fld_5822
  have hpos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h_card_le_hyp_86 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have h_step_hyp_44146 : ((cc : ℕ) : ℝ) ≤ ((max cc matrix_deriv_coeff_eq_lem : ℕ) : ℝ) := by exact_mod_cast le_max_left cc matrix_deriv_coeff_eq_lem
  have h_step_hyp_16886 : ((matrix_deriv_coeff_eq_lem : ℕ) : ℝ) ≤ ((max cc matrix_deriv_coeff_eq_lem : ℕ) : ℝ) := by exact_mod_cast le_max_right cc matrix_deriv_coeff_eq_lem
  have eL : (((max cc matrix_deriv_coeff_eq_lem : ℕ) : ℝ) + 30) * Real.log sc.T = ((max cc matrix_deriv_coeff_eq_lem : ℕ) : ℝ) * Real.log sc.T + 30 * Real.log sc.T := by ring
  have h_log_supp_eq_hyp_4 : 0 ≤ ((max cc matrix_deriv_coeff_eq_lem : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_log_height_hyp_12
  have h_log_le_hyp_1002 : lo + 30 * Real.log sc.T ≤ U := by linarith
  have h_step_hyp_6336 : lo + ((matrix_deriv_coeff_eq_lem : ℕ) + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (add_le_add_right h_step_hyp_16886 30) h_log_height_hyp_12
    linarith
  have h_eq_zero_hyp_134 : ((matrix_deriv_coeff_eq_lem : ℝ) + 30) * Real.log sc.T ≤ U := by linarith
  have h_step_hyp_15634 : ∀ α, (q' α : ℝ) * sc.T ^ cc ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (le_max_left cc matrix_deriv_coeff_eq_lem)) (Nat.cast_nonneg _)) (hq' α).2.1
  have h_step_hyp_59844 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by linarith) matrix_linear_eq_lem_13028) h_ne_zero_hyp_434
  have hlq : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_mem_hyp_3974 α]
  have h_step_hyp_25678 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (h_step_hyp_19836 cc)) (h_step_hyp_15634 α)
  have h_step_hyp_14350 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos (q' α)) (h_step_hyp_25678 α)).trans (hlq α)
  have h_step_hyp_52480 : ∀ α, (convexMeasureDef_176 θ P α).ConvexMeasureSitesNs2 m k₀ k₁ := convex_measure_prop_lem_948 θ h_step_hyp_22166
  have h_step_hyp_19404 : ∀ α, (convexMeasureDef_368 θ P α).ConvexMeasureSitesNs2 m k₀ k₁ := fun α => core_arithmetic_eq_lem_20130 θ (h_step_hyp_22166 α)
  have h_step_hyp_26442 : ∀ α, AbelianHeightsNs136.ConvexMeasureSitesNs2 (fun j k => (1 / 2 : ℝ≥0) * (P α j k + min (P α j k) θ)) m k₀ k₁ :=
    fun α => convex_measure_eq_lem_3092 θ (h_step_hyp_22166 α)
  have h_lt_hyp_1386 : ∀ α, (convexMeasureDef_176 θ P α).convex_measure_eq_lem_2594 h η = fun j μ => (P α).convex_measure_eq_lem_2594 h η j μ - θ := fun α =>
    core_arithmetic_eq_lem_24866 (P α) h η θ
  have h_step_hyp_21566 : ∀ α, (convexMeasureDef_368 θ P α).convex_measure_eq_lem_2594 h η = fun j μ => min ((P α).convex_measure_eq_lem_2594 h η j μ) θ := fun α =>
    core_arithmetic_eq_lem_17376 (P α) h η θ
  have h_step_hyp_4584 := fun α => convex_measure_eq_lem_6334 (P α) h η θ
  have h_exists_hyp_284 : ∀ α, ∃ ζ : ZmodLogZmodStruct w sc (q α) ((convexMeasureDef_176 θ P α).convex_measure_eq_lem_2594 h η), ConvexMeasureNs1482.AbsZmodStruct2 ζ := fun α =>
    (hsup _ (h_step_hyp_52480 α)).2 (q α) (deriv_card_coeff_prop_lem α) (hlq α)
  choose h_step_hyp_42650 h_step_hyp_31230 using h_exists_hyp_284
  have h_step_hyp_39380 : ∀ α, MatrixLinearExpansionNs (card_prop_lem_8 θ (s.ζ α).toConvexMeasureNs1988) (h_step_hyp_42650 α).toConvexMeasureNs1988 (ConvexMeasureNs1482.tendstoDef sc 4) := by
    intro α
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
    have hx1 : (1 : ℝ) ≤ (q α : ℝ) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le polynomial_rings_eq_lem_774 (h_step_hyp_19836 10)
    obtain ⟨Q, h_ne_zero_hyp_604, hQx, h_step_hyp_20778, h_le_hyp_1918⟩ := log_le_lem_964 (lo := lo) hx1
    have : NeZero Q := ⟨h_ne_zero_hyp_604.ne'⟩
    have h_eq_hyp_6570 : (0 : ℝ) < Q := by exact_mod_cast h_ne_zero_hyp_604
    have hx2 : (1 : ℝ) ≤ (Q : ℝ) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast h_ne_zero_hyp_604) (h_step_hyp_19836 10)
    obtain ⟨Q₂, h_lt_hyp_440, h_step_hyp_27824, h_lt_hyp_2098, h_log_le_hyp_10⟩ := log_le_lem_964 (lo := lo) hx2
    have : NeZero Q₂ := ⟨h_lt_hyp_440.ne'⟩
    have h_log_hyp_338 : Real.log ((q α : ℝ) * sc.T ^ 10) = Real.log (q α) + 10 * Real.log sc.T := by
      rw [Real.log_mul (hpos (q α)).ne' (pow_pos val_fld_2864 10).ne', Real.log_pow]; push_cast; ring
    have h_log_le_hyp_172 : Real.log ((Q : ℝ) * sc.T ^ 10) = Real.log Q + 10 * Real.log sc.T := by
      rw [Real.log_mul h_eq_hyp_6570.ne' (pow_pos val_fld_2864 10).ne', Real.log_pow]; push_cast; ring
    rw [h_log_hyp_338] at h_le_hyp_1918
    rw [h_log_le_hyp_172] at h_log_le_hyp_10
    have h_log_le_hyp_328 : Real.log Q ≤ U - 19 * Real.log sc.T := by
      have hm : max (Real.log (q α) + 10 * Real.log sc.T) lo ≤ U - 20 * Real.log sc.T :=
        max_le (by linarith [h_mem_hyp_3974 α]) (by linarith)
      linarith
    have h_log_le_hyp_1138 : Real.log Q ≤ U + 30 * Real.log sc.T := by linarith
    have h_log_le_hyp_882 : Real.log Q₂ ≤ U + 30 * Real.log sc.T := by
      have hm : max (Real.log Q + 10 * Real.log sc.T) lo ≤ U + 20 * Real.log sc.T :=
        max_le (by linarith) (by linarith)
      linarith
    have h_log_hyp_64 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_log_le_hyp_1138.trans hU
    have h_log_hyp_436 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := h_log_le_hyp_882.trans hU
    have fa : Nonempty (w.ConvexMeasureNs1206 sc Q ((P α).convex_measure_eq_lem_2594 h η)) := (hsup _ (h_step_hyp_22166 α)).1 Q h_step_hyp_20778 h_log_le_hyp_1138
    have polynomial_rings_iff_lem_218 : Nonempty (w.ConvexMeasureNs1206 sc Q fun j μ => min ((P α).convex_measure_eq_lem_2594 h η j μ) θ) := by
      rw [← h_step_hyp_21566 α]; exact (hsup _ (h_step_hyp_19404 α)).1 Q h_step_hyp_20778 h_log_le_hyp_1138
    have fr : Nonempty (w.ConvexMeasureNs1206 sc Q fun j μ => (P α).convex_measure_eq_lem_2594 h η j μ - θ) := by
      rw [← h_lt_hyp_1386 α]; exact (hsup _ (h_step_hyp_52480 α)).1 Q h_step_hyp_20778 h_log_le_hyp_1138
    have core_arithmetic_prop_lem_1016 : Nonempty (w.ConvexMeasureNs1206 sc Q₂ ((P α).convex_measure_eq_lem_2594 h η)) := (hsup _ (h_step_hyp_22166 α)).1 Q₂ h_lt_hyp_2098 h_log_le_hyp_882
    have sum_eq_of_mvpoly_poly_lem_32 : Nonempty (w.ConvexMeasureNs1206 sc Q₂ fun j μ => min ((P α).convex_measure_eq_lem_2594 h η j μ) θ) := by
      rw [← h_step_hyp_21566 α]; exact (hsup _ (h_step_hyp_19404 α)).1 Q₂ h_lt_hyp_2098 h_log_le_hyp_882
    have sum_exists_lem_330 : Nonempty (w.ConvexMeasureNs1206 sc Q
        ((1 / 2 : ℝ≥0) • ((P α).convex_measure_eq_lem_2594 h η + fun j μ => min ((P α).convex_measure_eq_lem_2594 h η j μ) θ))) := by
      rw [← h_step_hyp_4584 α]; exact (hsup _ (h_step_hyp_26442 α)).1 Q h_step_hyp_20778 h_log_le_hyp_1138
    have ch : ∃ h_step_hyp_2982 : ZmodLogZmodStruct w sc (q α)
        ((1 / 2 : ℝ≥0) • ((P α).convex_measure_eq_lem_2594 h η + fun j μ => min ((P α).convex_measure_eq_lem_2594 h η j μ) θ)), ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_2982 := by
      rw [← h_step_hyp_4584 α]; exact (hsup _ (h_step_hyp_26442 α)).2 (q α) (deriv_card_coeff_prop_lem α) (hlq α)
    have val_le_lem_230 : ∃ ζ' : ZmodLogZmodStruct w sc (q' α) (fun j μ => min ((P α).convex_measure_eq_lem_2594 h η j μ) θ), ConvexMeasureNs1482.AbsZmodStruct2 ζ' := by
      rw [← h_step_hyp_21566 α]; exact (hsup _ (h_step_hyp_19404 α)).2 (q' α) (hq' α).2.2 (h_step_hyp_14350 α)
    obtain ⟨h_step_hyp_9794, h_mem_hyp_2364⟩ : ∃ h_step_hyp_9794 : ZmodLogZmodStruct w sc (q α) (fun j μ => min ((P α).convex_measure_eq_lem_2594 h η j μ) θ), ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_9794 := by
      rw [← h_step_hyp_21566 α]; exact (hsup _ (h_step_hyp_19404 α)).2 (q α) (deriv_card_coeff_prop_lem α) (hlq α)
    have key : ∀ (b : ℕ → ℝ → ℝ≥0), (fun j μ => (P α).convex_measure_eq_lem_2594 h η j μ - θ) = b →
        ∀ h_step_hyp_50368 : ZmodLogZmodStruct w sc (q α) b, ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_50368 →
          MatrixLinearExpansionNs (card_prop_lem_8 θ (s.ζ α).toConvexMeasureNs1988) h_step_hyp_50368.toConvexMeasureNs1988 (ConvexMeasureNs1482.tendstoDef sc 4) := by
      intro b hb h_step_hyp_50368 h_step_hyp_28466
      subst hb
      exact hcc (w := w) (sc := sc) (q := q α) (q' := q' α) (Q := Q) (a := (P α).convex_measure_eq_lem_2594 h η) (θ := θ)
        hT hθ (hq' α).1 (h_step_hyp_15634 α) hQx h_log_hyp_64 fa polynomial_rings_iff_lem_218 fr val_le_lem_230 (Q₂ := Q₂) h_step_hyp_27824 h_log_hyp_436 core_arithmetic_prop_lem_1016 sum_eq_of_mvpoly_poly_lem_32 sum_exists_lem_330 ch
        (s.good α) h_mem_hyp_2364 h_step_hyp_28466
    exact key _ (h_lt_hyp_1386 α).symm (h_step_hyp_42650 α) (h_step_hyp_31230 α)
  have h_ne_zero_hyp_552 : 0 < ConvexMeasureNs1482.tendstoDef sc 4 := by
    unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_pos_of_pos val_fld_2864 _
  have h_le_hyp_15132 : Real.sqrt (∑ _α : σ, ConvexMeasureNs1482.tendstoDef sc 4 ^ 2) = ConvexMeasureNs1482.tendstoDef sc 4 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h_ne_zero_hyp_552.le, mul_comm]
  have matrix_linear_eq_lem_10524 : ConvexMeasureNs1482.tendstoDef sc 4 ≤ o₁ sc := by
    show ConvexMeasureNs1482.tendstoDef sc 4 ≤ ConvexMeasureNs1482.tendstoDef sc 5
    exact matrix_linear_le_lem_866 val_fld_5822 (by norm_num)
  have complex_analytic_lt_lem_12 : 3 * ConvexMeasureNs1482.tendstoDef sc 4 ≤ o₁ sc := convex_measure_le_lem_3650 hT
  have h_step_hyp_47996 : MatrixLinearExpansionNs (card_prop_lem_8 θ s.y) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_42650 α).toConvexMeasureNs1988)
      ((ε + o₁ sc) * Real.sqrt (Fintype.card σ)) := by
    intro X hX
    have h1 := MatrixLinearExpansionNs.card_prop_lem_8 θ s.sum_ne_zero_of_abs_lem X hX
    have h2 : dist ((card_prop_lem_8 θ (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)).Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_42650 α).toConvexMeasureNs1988).Y X) ≤
        ConvexMeasureNs1482.tendstoDef sc 4 * Real.sqrt (Fintype.card σ) := by
      rw [convex_measure_eq_lem_3404 θ (fun α => (s.ζ α).toConvexMeasureNs1988) X hX, ← h_le_hyp_15132]
      exact (MatrixLinearExpansionNs.coreArithmeticDef_34 (e := fun _ => ConvexMeasureNs1482.tendstoDef sc 4) fun α => h_step_hyp_39380 α) X hX
    have h3 := dist_triangle ((card_prop_lem_8 θ s.y).Y X) ((card_prop_lem_8 θ (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)).Y X)
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_42650 α).toConvexMeasureNs1988).Y X)
    have h4 : ConvexMeasureNs1482.tendstoDef sc 4 * Real.sqrt (Fintype.card σ) ≤ o₁ sc * Real.sqrt (Fintype.card σ) :=
      mul_le_mul_of_nonneg_right matrix_linear_eq_lem_10524 (Real.sqrt_nonneg _)
    have e : (ε + o₁ sc) * Real.sqrt (Fintype.card σ) =
        ε * Real.sqrt (Fintype.card σ) + o₁ sc * Real.sqrt (Fintype.card σ) := by ring
    rw [e]
    linarith
  have h_le_hyp_638 : 1 ≤ (Fintype.card σ : ℝ) * z := one_le_mul_of_one_le_of_one_le h_card_le_hyp_86 matrix_linear_eq_lem_13028
  have h_sqrt_le_hyp_84 : 1 ≤ Real.sqrt (Fintype.card σ * z) := Real.one_le_sqrt.mpr h_le_hyp_638
  have h_step_hyp_2780 : Real.sqrt (Fintype.card σ * z) ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by linarith)
  have h_sqrt_hyp_44 : Real.sqrt (Fintype.card σ * z) ≤ S₁ := by nlinarith
  have hH : Real.log (Fintype.card (Box q)) ≤ Real.sqrt (Fintype.card σ * z) ^ 2 := by
    rw [h_step_hyp_2780]; exact log_card_le_lem_104 hqz
  have hS₁ := h_card_lt_hyp.prop_fld_2148
  have prop_fld_1244 : 0 < h_step_hyp_30626 := lt_of_lt_of_le (by positivity) h_card_lt_hyp.prop_fld_1112
  have h_le_hyp_10488 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have h_mem_hyp_2278 := log_le_lem_1438 hS₁ h_card_lt_hyp.prop_fld_1112 h_card_lt_hyp.prop_fld_2226 h_sqrt_le_hyp_84 h_sqrt_hyp_44 h_le_hyp_10488
  have h_le_hyp_11280 := log_le_lem_202 hS₁ (by linarith) (le_of_eq_of_le h_step_hyp_2780 val_fld_1746)
  have hR : R ≤ S₁ := by linarith
  have hR' : R + 20 * θ * Real.sqrt (Fintype.card σ * z) * (1 + Real.log (Real.sqrt (Fintype.card σ * z) / h_step_hyp_30626)) + 1
      ≤ S₁ := by linarith
  have hD : D ≤ S / 10 ^ 9 := by linarith [h_card_lt_hyp.prop_fld_1016]
  have log_height_finrank_le_lem_62 := log_prop_of_card_lem_4 h_card_lt_hyp θ (h_le_hyp_10488.trans (by linarith)) h_sqrt_le_hyp_84 h_sqrt_hyp_44 hH hR hR' hD s.rat
  have h_step_hyp_37330 : WittSubspaceNs42 (card_prop_lem_8 θ s.y) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D + S₁ ^ 6 * Real.log S) (o + 5 * h_step_hyp_30626) :=
    witt_subspace_prop_lem_1006 log_height_finrank_le_lem_62 (by linarith) le_rfl (by nlinarith)
  have h_step_hyp_58224 : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q' α) (convexMeasureDef_770 h η P α)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q' α) (fun m μ => min (convexMeasureDef_770 h η P α m μ) θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q' α) (fun m μ => convexMeasureDef_770 h η P α m μ - θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q' α) ((1 / 2 : ℝ≥0) • (convexMeasureDef_770 h η P α + fun m μ => min (convexMeasureDef_770 h η P α m μ) θ))) := by
    intro Q' _ _ hQ' α
    have h1 := (hQ' α).1
    have h2 := (hQ' α).2
    show Nonempty (w.ConvexMeasureNs1206 sc (Q' α) ((P α).convex_measure_eq_lem_2594 h η)) ∧
      Nonempty (w.ConvexMeasureNs1206 sc (Q' α) (fun m μ => min ((P α).convex_measure_eq_lem_2594 h η m μ) θ)) ∧
      Nonempty (w.ConvexMeasureNs1206 sc (Q' α) (fun m μ => (P α).convex_measure_eq_lem_2594 h η m μ - θ)) ∧
      Nonempty (w.ConvexMeasureNs1206 sc (Q' α) ((1 / 2 : ℝ≥0) • ((P α).convex_measure_eq_lem_2594 h η + fun m μ => min ((P α).convex_measure_eq_lem_2594 h η m μ) θ)))
    refine ⟨(hsup _ (h_step_hyp_22166 α)).1 (Q' α) h1 h2, ?_, ?_, ?_⟩
    · rw [← h_step_hyp_21566 α]; exact (hsup _ (h_step_hyp_19404 α)).1 (Q' α) h1 h2
    · rw [← h_lt_hyp_1386 α]; exact (hsup _ (h_step_hyp_52480 α)).1 (Q' α) h1 h2
    · rw [← h_step_hyp_4584 α]; exact (hsup _ (h_step_hyp_26442 α)).1 (Q' α) h1 h2
  have hfc : ∀ (n : ℕ) [NeZero n], lo ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : ZmodLogZmodStruct w sc n (fun m μ => min (convexMeasureDef_770 h η P α m μ) θ), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro n _ h1 h2 α
    show ∃ ζ : ZmodLogZmodStruct w sc n (fun m μ => min ((P α).convex_measure_eq_lem_2594 h η m μ) θ), ConvexMeasureNs1482.AbsZmodStruct2 ζ
    rw [← h_step_hyp_21566 α]
    exact (hsup _ (h_step_hyp_19404 α)).2 n (h_log_le_hyp_308.trans h1) h2
  have h_eq_hyp_6354 : (fun α j μ => convexMeasureDef_770 h η P α j μ - θ) = convexMeasureDef_770 h η (convexMeasureDef_176 θ P) := by
    funext α
    exact (h_lt_hyp_1386 α).symm
  have h_step_hyp_46372 : ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) s.y lo U δ →
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_176 θ P)) (card_prop_lem_8 θ s.y) lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
    intro δ hδ
    have h1 := hca (w := w) (sc := sc) (σ := σ) (q := q) (p := convexMeasureDef_770 h η P) (lo := lo) (U := U) (δ := δ) (θ := θ)
      hT h_step_hyp_59844 hU hθ h_step_hyp_6336 h_eq_zero_hyp_134 s.y h_step_hyp_58224 hfc hδ
    rw [h_eq_hyp_6354] at h1
    exact convex_measure_prop_lem_32 le_rfl (by linarith) h1
  exact ⟨{ ζ := h_step_hyp_42650, good := h_step_hyp_31230, y := card_prop_lem_8 θ s.y, rat := h_step_hyp_37330, sum_ne_zero_of_abs_lem := h_step_hyp_47996 }, rfl, h_step_hyp_46372⟩

end ArtinDedekindLSeries.CoreArithmeticNs2200
