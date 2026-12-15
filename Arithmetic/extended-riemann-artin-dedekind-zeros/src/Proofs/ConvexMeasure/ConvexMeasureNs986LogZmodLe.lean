module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart2
public import Proofs.CoreArithmetic.ConvexMeasureNs986AbsZmodZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs986ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs986ConvexMeasureEqPart3
public import Proofs.CombinatoricsGraph.ConvexMeasureNs986CardZmodLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs986

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem log_zmod_le_lem_14 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → AbelianHeightsNs136} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ MatrixLinearNs1250 S₁ h_step_hyp_30626 s : ℝ} (θ : ℝ≥0) (u : ConvexMeasureNs1988 w (∀ α, ZMod (q α))),
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, (P' α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (convexMeasureDef_770 h η K α),
      MatrixLinearExpansionNs u (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ε * Real.sqrt (Fintype.card σ))) →
    WittSubspaceNs42 u R D o → ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η K) u lo U δ →
    (∀ ζ : ∀ α, ZmodLogZmodStruct w sc (q₁ α) (convexMeasureDef_770 h η P' α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      Le IsZmodZmodEqPred20 u (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (δ₁ * Real.sqrt (Fintype.card σ))) →
    TensorLiouvilleNs16 u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    ConvexMeasureStruct30 MatrixLinearNs1250 S₁ h_step_hyp_30626 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → D ≤ MatrixLinearNs1250 / 10 ^ 9 →
    (∀ h_step_hyp_47706 : ∀ i, ZmodLogZmodStruct w sc (q₃ i) (convexMeasureDef_770 h η P i), (∀ i, ConvexMeasureNs1482.AbsZmodStruct2 (h_step_hyp_47706 i)) →
        Le IsAbsZmodZmodEqPred2 (ConvexMeasureNs1482.IsZmodZmodPropPred10 θ qx u) (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (h_step_hyp_47706 i).toConvexMeasureNs1988)
          (2 * (δ₁ * Real.sqrt (Fintype.card σ) + e₀ + Λ * artinGaloisDef_72 ((sc.T ^ 9)⁻¹) S +
              ConvexMeasureNs1482.tendstoDef sc 3 * (1 + 2 * Real.sqrt (Fintype.card σ))) +
            2 * ConvexMeasureNs1482.tendstoDef sc 2 * Real.sqrt (Fintype.card σ) + e₀ +
            (Λ + 20) * artinGaloisDef_72 (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) := by
  obtain ⟨cc, hcc⟩ := ConvexMeasureNs1482.matrix_linear_le_of_matrix_det_lem_30
  refine ⟨max cc 4, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _
    R D o ε δ δ₁ S Λ e₀ MatrixLinearNs1250 S₁ h_step_hyp_30626 s θ u
    hT _ hsup _ h_step_hyp_17628 h_step_hyp_22166 hθ₀ hθ _ h_step_hyp_32178 h_step_hyp_25610 hU hlo _ matrix_linear_eq_lem_13028 h_mem_hyp_3974 deriv_card_coeff_prop_lem h_ideal_hyp_46 hq₁ h_step_hyp_25224 h_step_hyp_48930 h_le_hyp_5302
    _ _ _ _ _ hle absDef_164 h_ideal_hyp_96 h_step_hyp_18282 _ _ _ _ _ _ h_step_hyp_47706 h_step_hyp_20238
  have h_step_hyp_20182 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_norm_hyp_30 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hn : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have h_eq_hyp_1426 : 4 ≤ c := le_trans (le_max_right _ _) hc
  have h_le_hyp_5786 : cc ≤ c := le_trans (le_max_left _ _) hc
  obtain ⟨Q₀, Q₂, h_step_hyp_60958, h_step_hyp_29032, h_le_hyp_11202, h_step_hyp_28930, h_step_hyp_6382, h_step_hyp_53156⟩ := log_le_lem_794 h_step_hyp_20182 q hlo h_mem_hyp_3974
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(h_step_hyp_60958 α).ne'⟩
  have : ∀ α, NeZero (Q₂ α) := fun α => ⟨(h_step_hyp_29032 α).ne'⟩
  have h_log_hyp : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_step_hyp_6382 α).2.trans hU
  have h_log_le_hyp_482 : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_step_hyp_53156 α).2.trans hU
  have hpos : ∀ (r : ℕ) [NeZero r], (0 : ℝ) < r := fun r _ => by exact_mod_cast NeZero.pos r
  have h_step_hyp_59222 : ∀ {x y : ℝ}, 0 ≤ x → x * sc.T ^ 10 ≤ y → x ≤ y := fun hx hxy =>
    le_trans (le_mul_of_one_le_right hx h_ne_zero_hyp_2010) hxy
  have h_le_hyp_2766 : ∀ α, (q₁ α : ℝ) ≤ q α := fun α => h_step_hyp_59222 (hpos _).le (hq₁ α)
  have h_le_hyp_5842 : ∀ α, (q₁' α : ℝ) ≤ q₁ α := fun α => h_step_hyp_59222 (hpos _).le (h_step_hyp_48930 α)
  have h_step_hyp_35324 : ∀ α, (q₃ α : ℝ) ≤ q₁' α := fun α =>
    le_trans (le_mul_of_one_le_right (hpos _).le (one_le_pow₀ val_fld_5822)) (h_le_hyp_5302 α)
  have h_step_hyp_27598 : ∀ α, (q α : ℝ) ≤ Q₀ α := fun α => by exact_mod_cast h_le_hyp_11202 α
  have h_step_hyp_3366 : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hq₁ α).trans (h_step_hyp_27598 α)
  have h_step_hyp_42196 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α =>
    (mul_le_mul_of_nonneg_right (h_le_hyp_5842 α) (by positivity)).trans (h_step_hyp_3366 α)
  have h_step_hyp_35620 : ∀ α, (q₁' α : ℝ) * sc.T ^ 4 ≤ q₁ α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (hpos _).le) (h_step_hyp_48930 α)
  have h_log_le_hyp_1198 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_mem_hyp_3974 α]
  have h_log_le_hyp_1210 : ∀ α, zc ≤ Real.log (q₁' α) := fun α =>
    (deriv_card_coeff_prop_lem α).trans (Real.log_le_log (hpos _) (h_step_hyp_35324 α))
  have h_log_hyp_506 : ∀ α, Real.log (q₁' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos _) ((h_le_hyp_5842 α).trans (h_le_hyp_2766 α))).trans (h_log_le_hyp_1198 α)
  have h_log_le_hyp_424 : ∀ α, zc ≤ Real.log (q₁ α) := fun α =>
    (h_log_le_hyp_1210 α).trans (Real.log_le_log (hpos _) (h_le_hyp_5842 α))
  have h_log_hyp_42 : ∀ α, Real.log (q₁ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos _) (h_le_hyp_2766 α)).trans (h_log_le_hyp_1198 α)
  have h_step_hyp_58902 : ∀ (g : ℝ≥0 → ℝ≥0), g 0 = 0 → Monotone g → (∀ x, x ≤ 1 → g x ≤ 1) → ∀ α,
      (∀ (r : ℕ) [NeZero r], lo ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
        Nonempty (w.ConvexMeasureNs1206 sc r fun j μ => g (convexMeasureDef_770 h η P' α j μ))) ∧
      ∀ (r : ℕ) [NeZero r], zc ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
        ∃ ζ : ZmodLogZmodStruct w sc r (fun j μ => g (convexMeasureDef_770 h η P' α j μ)), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro g hg0 hgm hg1 α
    have := hsup _ (convex_measure_exists_lem_294 (h_step_hyp_17628 α) g hg0 hgm hg1)
    rw [convex_measure_eq_lem_2232 _ h η g hg0] at this
    exact this
  have IsCoreArithmeticExistsPred54 : ∀ {r : ℕ} [NeZero r] {f g : ℕ → ℝ → ℝ≥0}, f = g →
      (∃ ζ : ZmodLogZmodStruct w sc r f, ConvexMeasureNs1482.AbsZmodStruct2 ζ) → ∃ ζ : ZmodLogZmodStruct w sc r g, ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    rintro r _ f g rfl hf
    exact hf
  have h_step_hyp_15758 : ∀ {r : ℕ} [NeZero r] {f g : ℕ → ℝ → ℝ≥0}, f = g →
      Nonempty (w.ConvexMeasureNs1206 sc r f) → Nonempty (w.ConvexMeasureNs1206 sc r g) := by
    rintro r _ f g rfl hf
    exact hf
  have det_eq_lem_278 : ∀ x y : ℝ≥0, x ≤ 1 → y ≤ 1 → (1 / 2 : ℝ≥0) * (x + y) ≤ 1 := fun x y hx hy =>
    (mul_le_mul_of_nonneg_left (add_le_add hx hy) zero_le).trans (by norm_num)
  have CoreArithmeticNs3798 := h_step_hyp_58902 (fun x => min x θ) (by simp) (fun a b hab => min_le_min_right θ hab)
    (fun x hx => (min_le_left _ _).trans hx)
  have MatrixLinearNs1250 := h_step_hyp_58902 (fun x => x - θ) (by simp) (fun a b hab => tsub_le_tsub_right hab θ)
    (fun x hx => tsub_le_self.trans hx)
  have S0 := h_step_hyp_58902 (fun x => (1 / 2 : ℝ≥0) * x) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left hab zero_le)
    (fun x hx => by simpa using det_eq_lem_278 x 0 hx zero_le_one)
  have S1 := h_step_hyp_58902 (fun x => (1 / 2 : ℝ≥0) * (x + min x θ)) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (min_le_min_right θ hab)) zero_le)
    (fun x hx => det_eq_lem_278 x _ hx ((min_le_left _ _).trans hx))
  have CoreArithmeticNs2740 := h_step_hyp_58902 (fun x => (1 / 2 : ℝ≥0) * (x + (x - θ))) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (tsub_le_tsub_right hab θ)) zero_le)
    (fun x hx => det_eq_lem_278 x _ hx (tsub_le_self.trans hx))
  have h_step_hyp_62208 : ∀ α,
      (fun j μ => (1 / 2 : ℝ≥0) * convexMeasureDef_770 h η P' α j μ) = (1 / 2 : ℝ≥0) • convexMeasureDef_770 h η P' α :=
    fun α => by funext j μ; simp
  have heq1 : ∀ α,
      (fun j μ => (1 / 2 : ℝ≥0) * (convexMeasureDef_770 h η P' α j μ + min (convexMeasureDef_770 h η P' α j μ) θ)) =
      (1 / 2 : ℝ≥0) • (convexMeasureDef_770 h η P' α + fun m μ => min (convexMeasureDef_770 h η P' α m μ) θ) :=
    fun α => by funext j μ; simp
  have heq2 : ∀ α, (fun j μ => (1 / 2 : ℝ≥0) * (convexMeasureDef_770 h η P' α j μ + (convexMeasureDef_770 h η P' α j μ - θ))) =
      (1 / 2 : ℝ≥0) • (convexMeasureDef_770 h η P' α + fun m μ => convexMeasureDef_770 h η P' α m μ - θ) :=
    fun α => by funext j μ; simp
  have h_step_hyp_44884 : ∀ α, convexMeasureDef_770 h η P α = fun j μ => convexMeasureDef_770 h η P' α j μ - θ := fun α => by
    have h_step_hyp_29500 : P α = fun j k => P' α j k - θ := by funext j k; exact (h_step_hyp_32178 α j k).symm
    simp only [convexMeasureDef_770]
    rw [h_step_hyp_29500, convex_measure_eq_lem_2232 _ h η (fun x => x - θ) (by simp)]
  choose ζ hζ using fun α => (hsup (P' α) (h_step_hyp_17628 α)).2 (q₁ α) (h_log_le_hyp_424 α) (h_log_hyp_42 α)
  choose h_step_hyp_55514 h_step_hyp_7920 using fun α => (CoreArithmeticNs3798 α).2 (q₁ α) (h_log_le_hyp_424 α) (h_log_hyp_42 α)
  choose h_step_hyp_50368 h_step_hyp_28466 using fun α => (MatrixLinearNs1250 α).2 (q₁' α) (h_log_le_hyp_1210 α) (h_log_hyp_506 α)
  choose h_step_hyp_38028 h_step_hyp_43496 using fun α => (MatrixLinearNs1250 α).2 (q₁ α) (h_log_le_hyp_424 α) (h_log_hyp_42 α)
  choose h_step_hyp_44986 h_step_hyp_25536 using fun α => IsCoreArithmeticExistsPred54 (h_step_hyp_62208 α) ((S0 α).2 (q₁ α) (h_log_le_hyp_424 α) (h_log_hyp_42 α))
  choose h_step_hyp_16724 h_step_hyp_48780 using fun α => IsCoreArithmeticExistsPred54 (heq1 α) ((S1 α).2 (q₁ α) (h_log_le_hyp_424 α) (h_log_hyp_42 α))
  choose h_step_hyp_49226 h_step_hyp_51512 using fun α => IsCoreArithmeticExistsPred54 (heq2 α) ((CoreArithmeticNs2740 α).2 (q₁ α) (h_log_le_hyp_424 α) (h_log_hyp_42 α))
  have h_step_hyp_47996 := ConvexMeasureNs1482.card_le_lem_336 (Q := Q₀) (a := convexMeasureDef_770 h η P') hθ₀ hθ hT hn ζ h_step_hyp_55514 h_step_hyp_50368 h_step_hyp_38028
    hζ h_step_hyp_7920 h_step_hyp_28466 h_step_hyp_43496
    h_step_hyp_44986 h_step_hyp_16724 h_step_hyp_49226 h_step_hyp_25536 h_step_hyp_48780 h_step_hyp_51512 h_step_hyp_35620 h_step_hyp_3366 h_log_hyp
    (fun α => ⟨(hsup (P' α) (h_step_hyp_17628 α)).1 (Q₀ α) (h_step_hyp_6382 α).1 (h_step_hyp_6382 α).2,
      (CoreArithmeticNs3798 α).1 (Q₀ α) (h_step_hyp_6382 α).1 (h_step_hyp_6382 α).2, (MatrixLinearNs1250 α).1 (Q₀ α) (h_step_hyp_6382 α).1 (h_step_hyp_6382 α).2⟩)
    (fun α => ⟨h_step_hyp_15758 (h_step_hyp_62208 α) ((S0 α).1 (Q₀ α) (h_step_hyp_6382 α).1 (h_step_hyp_6382 α).2),
      h_step_hyp_15758 (heq1 α) ((S1 α).1 (Q₀ α) (h_step_hyp_6382 α).1 (h_step_hyp_6382 α).2),
      h_step_hyp_15758 (heq2 α) ((CoreArithmeticNs2740 α).1 (Q₀ α) (h_step_hyp_6382 α).1 (h_step_hyp_6382 α).2)⟩)
    Q₂ h_step_hyp_28930 h_log_le_hyp_482 (fun α => (CoreArithmeticNs3798 α).1 (Q₂ α) (h_step_hyp_53156 α).1 (h_step_hyp_53156 α).2)
  have polynomial_rings_eq_lem_148 : ∀ α,
      Le (ConvexMeasureNs1482.zmodZmodDef_162 (q₁' α) (q₃ α)) (h_step_hyp_50368 α).toConvexMeasureNs1988 (h_step_hyp_47706 α).toConvexMeasureNs1988 (ConvexMeasureNs1482.tendstoDef sc 2) := fun α =>
    hcc (a := fun m μ => convexMeasureDef_770 h η P' α m μ - θ) (b := convexMeasureDef_770 h η P α)
      (fun m μ => (congrFun (congrFun (h_step_hyp_44884 α) m) μ).ge)
      ((MatrixLinearNs1250 α).1 (Q₀ α) (h_step_hyp_6382 α).1 (h_step_hyp_6382 α).2).some
      ((hsup (P α) (h_step_hyp_22166 α)).1 (Q₀ α) (h_step_hyp_6382 α).1 (h_step_hyp_6382 α).2).some
      ((MatrixLinearNs1250 α).1 (Q₂ α) (h_step_hyp_53156 α).1 (h_step_hyp_53156 α).2).some (h_step_hyp_28466 α) (h_step_hyp_20238 α)
      (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 h_le_hyp_5786) (hpos _).le) (h_le_hyp_5302 α))
      (h_step_hyp_42196 α) (h_step_hyp_28930 α) (h_log_le_hyp_482 α) (h_log_hyp α) hT
  have hpi := PolynomialRingsNs52.sqrt_sum_eq_lem (act := fun α => ConvexMeasureNs1482.zmodZmodDef_162 (q₁' α) (q₃ α)) (F := fun α => (h_step_hyp_50368 α).toConvexMeasureNs1988)
    (G := fun α => (h_step_hyp_47706 α).toConvexMeasureNs1988) (δ := fun _ => ConvexMeasureNs1482.tendstoDef sc 2) polynomial_rings_eq_lem_148
  have prod_prop_lem := convex_measure_eq_lem_5004 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988) hpi
  have h1 := ConvexMeasureNs1482.convex_measure_prop_of_card_zmod_lem_42 (q' := qx) (q₁' := q₁') θ u (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
    (hle ζ hζ) absDef_164 hT hn hq₁ h_step_hyp_25224 h_step_hyp_48930
  have h2 := PolynomialRingsNs52.convex_measure_prop_lem_1752 h1 h_step_hyp_47996
  have h3 := PolynomialRingsNs52.convex_measure_eq_lem_4032 h2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))
  have hM := PolynomialRingsNs52.convex_measure_prop_lem_1650
    (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s)))
    (ConvexMeasureNs1482.convex_measure_prop_of_log_sum_lem hθ absDef_164 h_ideal_hyp_96 h_step_hyp_18282)
  have h_le_hyp_8702 : (0 : ℝ) ≤ Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have val_fld_1524 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    rw [mul_inv_le_iff₀ val_fld_1524, one_mul]
    linarith
  have h_step_hyp_18700 : ∀ d, Function.Bijective fun a => IsAbsZmodZmodEqPred2 (P := Sum.elim q qx) (Q := q₃) a d := fun d =>
    Finite.injective_iff_bijective.mp fun a b hab => by
      funext s
      have := congrFun hab s
      cases s with
      | inl i => simpa [IsAbsZmodZmodEqPred2] using this
      | inr i => exact add_right_cancel (by simpa [IsAbsZmodZmodEqPred2] using this)
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (PolynomialRingsNs52.convex_measure_prop_of_bij_card_lem_2 (h_step_hyp_41292 := IsAbsZmodZmodEqPred2) (τ := (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹)
    h3 prod_prop_lem h_step_hyp_18700 h_le_hyp_8702 hτ1 ?_ hM) ?_
  · have h_eq_hyp_1168 : ∀ i, ((Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) ≤
        (sc.T ^ 4)⁻¹ * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) := fun i => by
      have h_card_hyp_132 :=
        card_ne_of_abs_lem (Γ := ∀ s, ZMod (Sum.elim q qx s)) (Δ₁ := ∀ α, ZMod (q₁ α)) q₁' q₃ i
      have hq : (q₃ i : ℝ) ≤ (sc.T ^ 4)⁻¹ * q₁' i := by
        rw [inv_mul_eq_div, le_div_iff₀ val_fld_1524]
        exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 h_eq_hyp_1426) (hpos _).le) (h_le_hyp_5302 i)
      refine le_of_mul_le_mul_right ?_ (hpos (q₁' i))
      calc _ ≤ (q₃ i : ℝ) * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
            ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) := by
              exact_mod_cast h_card_hyp_132
        _ ≤ _ := by
          nlinarith [hq, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card
            ((∀ s, ZMod (Sum.elim q qx s)) ×
              ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))))]
    calc _ ≤ ((Finset.univ.biUnion fun i =>
          Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) := by
          refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
          by_contra hno
          simp only [not_exists, not_le] at hno
          apply hp
          funext s
          cases s with
          | inl i => simp [IsAbsZmodZmodEqPred2, ConvexMeasureNs1482.IsZmodZmodPropPred36, IsZmodZmodEqPred20, Equiv.sumPiEquivProdPi]
          | inr i =>
            simp only [Sum.elim_inr, Equiv.sumPiEquivProdPi, Sum.elim_inl, Equiv.symm_mk,
              ConvexMeasureNs1482.IsZmodZmodPropPred36, Equiv.coe_fn_mk, IsAbsZmodZmodEqPred2, IsZmodZmodEqPred20, ZMod.natCast_val, ConvexMeasureNs1482.zmodZmodDef_162]
            simp only [← ZMod.natCast_val]
            rw [zmod_eq_lem_408 _ _ (hno i)]
            exact (add_assoc _ _ _).trans (congrArg _ (add_comm _ _))
      _ ≤ ∑ i, ((Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : σ, (sc.T ^ 4)⁻¹ * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) :=
          Finset.sum_le_sum fun i _ => h_eq_hyp_1168 i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
            Fintype.card_prod]
          push_cast
          ring
  · have hsq :
        Real.sqrt (∑ _α : σ, ConvexMeasureNs1482.tendstoDef sc 2 ^ 2) = ConvexMeasureNs1482.tendstoDef sc 2 * Real.sqrt (Fintype.card σ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul core_arithmetic_le_lem_1142,
        Real.sqrt_sq (by unfold ConvexMeasureNs1482.tendstoDef; positivity), mul_comm]
    apply le_of_eq
    simp only [ConvexMeasureNs1482.convexMeasureDef_656]
    rw [hsq]
    ring

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs986
