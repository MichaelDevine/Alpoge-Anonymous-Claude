module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs562ZmodEq1066
public import Proofs.ConvexMeasure.ConvexMeasureNs1482PolynomialRingsExists

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

private def IsMonoEqZeroPred (f : ℝ≥0 → ℝ≥0) : Prop := f 0 = 0 ∧ Monotone f ∧ ∀ x ≤ 1, f x ≤ 1

private def convexMeasureDef_700 (f : ℝ≥0 → ℝ≥0) (P : AbelianHeightsNs136) : AbelianHeightsNs136 := fun j k => f (P j k)

private theorem convex_measure_eq_lem_6582 {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) (P : AbelianHeightsNs136) (h η : ℝ) :
    (convexMeasureDef_700 f P).convex_measure_eq_lem_2594 h η = fun j μ => f (P.convex_measure_eq_lem_2594 h η j μ) := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, convexMeasureDef_700]; split_ifs <;> simp [hf]

private theorem convex_measure_prop_lem_542 {f : ℝ≥0 → ℝ≥0} (hf : IsMonoEqZeroPred f) {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ}
    (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) : (convexMeasureDef_700 f P).ConvexMeasureSitesNs2 m k₀ k₁ := by
  obtain ⟨core_arithmetic_eq_zero_lem_46, hfm, hf1⟩ := hf
  obtain ⟨ha, hl, hz, hs⟩ := hP
  refine ⟨fun k => hfm.comp_antitone (ha k), fun j k => hf1 _ (hl j k), fun j k hj => ?_,
    fun j k coeff_ne_zero_of_val_lem => hs j k fun h0 => coeff_ne_zero_of_val_lem ?_⟩
  · simp [convexMeasureDef_700, hz j k hj, core_arithmetic_eq_zero_lem_46]
  · simp [convexMeasureDef_700, h0, core_arithmetic_eq_zero_lem_46]

private theorem convex_measure_eq_lem_1860 (θ : ℝ≥0) : IsMonoEqZeroPred fun x => min x θ :=
  ⟨by simp, fun _ _ h => min_le_min_right θ h, fun x hx => (min_le_left x θ).trans hx⟩

private theorem convex_measure_eq_lem_5650 (θ : ℝ≥0) : IsMonoEqZeroPred fun x => x - θ :=
  ⟨by simp, fun _ _ h => tsub_le_tsub_right h θ, fun x hx => tsub_le_self.trans hx⟩

private theorem convex_measure_le_lem_698 : IsMonoEqZeroPred fun x => (1 / 2 : ℝ≥0) * x := by
  refine ⟨by simp, fun a b hab => mul_le_mul_of_nonneg_left hab zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * x ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left hx zero_le
    _ ≤ 1 := by norm_num

private theorem convex_measure_eq_lem_5690 {g : ℝ≥0 → ℝ≥0} (hg : IsMonoEqZeroPred g) :
    IsMonoEqZeroPred fun x => (1 / 2 : ℝ≥0) * (x + g x) := by
  obtain ⟨h0, hm, h1⟩ := hg
  refine ⟨by simp [h0], fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (hm hab)) zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * (x + g x) ≤ (1 / 2) * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hx (h1 x hx)) zero_le
    _ = 1 := by norm_num

private def IsExpLtPred4 (x : ℝ) : ℕ := ⌈Real.exp x⌉₊

private theorem exp_le_lem_652 (x : ℝ) : 0 < IsExpLtPred4 x := Nat.ceil_pos.mpr (Real.exp_pos x)

private theorem log_exp_le_lem_170 (x : ℝ) : Real.exp x ≤ IsExpLtPred4 x := Nat.le_ceil _

private theorem log_exp_le_lem_132 (x : ℝ) : x ≤ Real.log (IsExpLtPred4 x) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast exp_le_lem_652 x)]
  exact log_exp_le_lem_170 x

private theorem exp_le_lem_602 {x : ℝ} (hx : 0 ≤ x) : (IsExpLtPred4 x : ℝ) ≤ Real.exp (x + 1) := by
  rw [Real.exp_add]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : ((IsExpLtPred4 x : ℕ) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

private theorem log_le_lem_534 {x : ℝ} (hx : 0 ≤ x) : Real.log (IsExpLtPred4 x) ≤ x + 1 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast exp_le_lem_652 x)]
  exact exp_le_lem_602 hx

private theorem log_exp_le_lem_188 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

private theorem log_le_lem_1078 : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

private theorem core_arithmetic_le_lem_5544 {c z S₁ h_step_hyp_30626 θ : ℝ} (hcz : 1 ≤ c * z) (h_le_hyp_8990 : c * z ≤ S₁)
    (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ h_step_hyp_30626) (h_ne_zero_hyp_2022 : 0 ≤ θ) (hθ : θ ≤ 1) :
    100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / h_step_hyp_30626)) + 10 ≤
        1000 * √(c * z) * Real.log S₁ ∧
      100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / h_step_hyp_30626)) + 10 ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have prop_fld_1244 : 0 < h_step_hyp_30626 := lt_of_lt_of_le (by positivity) hδ
  have val_fld_4420 : 3 ≤ Real.log S₁ := log_exp_le_lem_188 hS₁
  set L := Real.log S₁ with hL
  set t := √(c * z) with ht
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by
    rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hcz
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have hs0 : √(2 * (c * z)) = √2 * t := by rw [ht, Real.sqrt_mul (by norm_num)]
  have h_step_hyp_56404 : √2 ≤ 1.5 := by
    calc √2 ≤ √(1.5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1.5 := Real.sqrt_sq (by norm_num)
  have h_lt_hyp_1694 : 0 < √2 := by positivity
  have h_log_eq_hyp_6 : Real.log √2 ≤ 0.35 := by
    rw [Real.log_sqrt (by norm_num)]; have := Real.log_two_lt_d9; linarith
  have hu : √S₁ ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt h_le_hyp_8990
  have h_log_hyp_156 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log matrix_linear_exists_lem_1318 htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / h_step_hyp_30626 ≤ S₁ := by
    rw [div_le_iff₀ prop_fld_1244]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (√(2 * (c * z)) / h_step_hyp_30626) ≤ 1.35 + 1.5 * L := by
    have h1 : √(2 * (c * z)) / h_step_hyp_30626 ≤ √2 * t * S₁ := by
      rw [hs0, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : Real.log (√(2 * (c * z)) / h_step_hyp_30626) ≤ Real.log (√2 * t * S₁) :=
      Real.log_le_log (by rw [hs0]; positivity) h1
    rw [Real.log_mul (by positivity) hS0.ne', Real.log_mul h_lt_hyp_1694.ne' matrix_linear_exists_lem_1318.ne'] at h2
    linarith
  have hK : 100 * (θ + 2) * √(2 * (c * z)) ≤ 450 * t := by
    rw [hs0]
    have : (θ + 2) * √2 ≤ 3 * 1.5 := mul_le_mul (by linarith) h_step_hyp_56404 h_lt_hyp_1694.le (by norm_num)
    nlinarith
  have hK0 : 0 ≤ 100 * (θ + 2) * √(2 * (c * z)) := by positivity
  have h_eq_hyp_1326 : 100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / h_step_hyp_30626)) + 10 ≤
      617.5 * t + 675 * t * L := by
    have e1 := mul_le_mul_of_nonneg_left hB hK0
    have e2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1.35 + 1.5 * L)
    nlinarith
  refine ⟨?_, ?_⟩
  · have : 0 ≤ t * (L - 3) := mul_nonneg matrix_linear_exists_lem_1318.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have h_step_hyp_10218 : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have h_log_hyp_118 : Real.log u ≤ 9.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := log_le_lem_1078
      linarith
    have h_le_hyp_4022 : 0 ≤ L := by linarith
    have e1 : 617.5 * t + 675 * t * L ≤ 617.5 * u + 675 * u * L := by
      have := mul_le_mul_of_nonneg_right htu h_le_hyp_4022
      nlinarith
    have e2 : 675 * u * L ≤ 1350 * u * (9.4 + u / 31622) := by
      rw [h_step_hyp_10218]; have := mul_le_mul_of_nonneg_left h_log_hyp_118 (by linarith : (0 : ℝ) ≤ 1350 * u); nlinarith
    have matrix_linear_eq_lem_9940 : 0 ≤ u * (0.4573 * u - 13307.5) := mul_nonneg (by linarith) (by linarith)
    have matrix_linear_eq_lem_662 : S₁ = u ^ 2 := hu.symm
    nlinarith

private theorem convex_measure_eq_lem_7400 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : ZmodLogZmodStruct w sc n a) : (cast (congrArg (ZmodLogZmodStruct w sc n) e) ζ).toConvexMeasureNs1988 = ζ.toConvexMeasureNs1988 := by
  subst e; rfl

private theorem convex_measure_prop_lem_476 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : ZmodLogZmodStruct w sc n a) (hζ : ConvexMeasureNs1482.AbsZmodStruct2 ζ) :
    ConvexMeasureNs1482.AbsZmodStruct2 (cast (congrArg (ZmodLogZmodStruct w sc n) e) ζ) := by
  subst e; exact hζ

theorem log_card_le_lem_152 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → AbelianHeightsNs136} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_hyp_30626 : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (sc.T)⁻¹ ≤ θ → θ ≤ 1 → (∀ α, q' α ∣ q α) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α ∧ (q α : ℝ) ≤ 2 * sc.T ^ 10 * q' α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    R + 1000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    ∀ s : AbelianHeightsNs16 w sc h η P q D R o ε,
      ∃ s' : AbelianHeightsNs16 w sc h η (convexMeasureDef_368 θ P) q (D + 10 * S₁ ^ 6 * Real.log S)
          (R + 1000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 20 * h_step_hyp_30626) (ε + o₁ sc),
        s'.y = IsZmodZmodPropPred38 θ q' s.y ∧ ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) s.y lo U δ →
          ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_368 θ P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_hyp_30626 θ q' _ hT _ hS hP deriv_card_coeff_prop_lem hz matrix_linear_eq_lem_13028 hcz hr hR
    h_le_hyp_8990 hD h_mem_hyp_3974 prop_fld_2134 _ h_lt_hyp_20 h_le_hyp_7182 h_le_hyp_10488 _ h_step_hyp_62604 h_ne_zero_hyp_748 _ _ s
  have hlo : lo + 30 * Real.log sc.T ≤ U := by norm_num at prop_fld_2134; linarith
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have val_fld_5822 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_log_height_hyp_12 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le val_fld_2864]; have := Real.exp_one_lt_d9
    have h_step_hyp_48100 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    have h_le_hyp_11718 : (10 : ℝ) ≤ sc.T := h_step_hyp_48100.trans hT.1
    linarith
  have h_lt_hyp_768 : (θ : ℝ) ≤ 1 := by exact_mod_cast h_le_hyp_10488
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) matrix_linear_eq_lem_13028) hcz
  have polynomial_rings_eq_lem_774 : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have h_le_hyp_10924 : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have h_log_hyp_70 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_mem_hyp_3974 α]
  have h_step_hyp_25678 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ val_fld_5822; have := (h_step_hyp_62604 α).1
    nlinarith [h_le_hyp_10924 α]
  have h_log_le_hyp_586 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [h_le_hyp_10924 α]) (h_step_hyp_25678 α)).trans (h_log_hyp_70 α)
  have h_step_hyp_15758 : ∀ f, IsMonoEqZeroPred f → ∀ α (n : ℕ) [NeZero n], lo ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T → Nonempty (w.ConvexMeasureNs1206 sc n fun j μ => f ((P α).convex_measure_eq_lem_2594 h η j μ)) := by
    intro f hf α n _ h1 h2
    rw [← convex_measure_eq_lem_6582 hf.1 (P α) h η]; exact (hS _ (convex_measure_prop_lem_542 hf (hP α))).1 n h1 h2
  have IsCoreArithmeticExistsPred54 : ∀ f, IsMonoEqZeroPred f → ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : ZmodLogZmodStruct w sc n (fun j μ => f ((P α).convex_measure_eq_lem_2594 h η j μ)), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro f hf α n _ h1 h2
    rw [← convex_measure_eq_lem_6582 hf.1 (P α) h η]; exact (hS _ (convex_measure_prop_lem_542 hf (hP α))).2 n h1 h2
  have hc' : ∀ α, ∃ ζ : ZmodLogZmodStruct w sc (q α) ((convexMeasureDef_368 θ P α).convex_measure_eq_lem_2594 h η), ConvexMeasureNs1482.AbsZmodStruct2 ζ :=
    fun α => (hS _ (convex_measure_prop_lem_542 (convex_measure_eq_lem_1860 θ) (hP α))).2 (q α) (deriv_card_coeff_prop_lem α) (h_log_hyp_70 α)
  choose ζ' hζ' using hc'
  have h_step_hyp_21394 : ∀ α, (convexMeasureDef_368 θ P α).convex_measure_eq_lem_2594 h η = fun j μ => min ((P α).convex_measure_eq_lem_2594 h η j μ) θ :=
    fun α => convex_measure_eq_lem_6582 (f := fun x => min x θ) (by simp) (P α) h η
  choose h_step_hyp_50368 h_step_hyp_28466 using fun α => IsCoreArithmeticExistsPred54 _ (convex_measure_eq_lem_5650 θ) α (q' α) (h_ne_zero_hyp_748 α) (h_log_le_hyp_586 α)
  choose h_step_hyp_38028 h_step_hyp_43496 using fun α => IsCoreArithmeticExistsPred54 _ (convex_measure_eq_lem_5650 θ) α (q α) (deriv_card_coeff_prop_lem α) (h_log_hyp_70 α)
  choose h_step_hyp_44986 h_step_hyp_25536 using fun α => IsCoreArithmeticExistsPred54 _ convex_measure_le_lem_698 α (q α) (deriv_card_coeff_prop_lem α) (h_log_hyp_70 α)
  choose h_step_hyp_16724 h_step_hyp_48780 using fun α =>
    IsCoreArithmeticExistsPred54 _ (convex_measure_eq_lem_5690 (convex_measure_eq_lem_1860 θ)) α (q α) (deriv_card_coeff_prop_lem α) (h_log_hyp_70 α)
  choose h_step_hyp_49226 h_step_hyp_51512 using fun α =>
    IsCoreArithmeticExistsPred54 _ (convex_measure_eq_lem_5690 (convex_measure_eq_lem_5650 θ)) α (q α) (deriv_card_coeff_prop_lem α) (h_log_hyp_70 α)
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have prop_fld_1538 : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (polynomial_rings_eq_lem_774 α)) (by linarith))
  have h_le_hyp_14438 : ∀ α, lo ≤ M α := fun α => by rw [hM]; exact le_max_left _ _
  have hMU : ∀ α, M α + 10 * Real.log sc.T + 2 ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [h_mem_hyp_3974 α]
    · rw [max_eq_left hle]; linarith
  obtain ⟨CoreArithmeticNs2378, hQf⟩ : ∃ CoreArithmeticNs2378 : σ → ℕ, ∀ α, CoreArithmeticNs2378 α = IsExpLtPred4 (M α) := ⟨_, fun _ => rfl⟩
  obtain ⟨h_step_hyp_5768, h_step_hyp_26424⟩ : ∃ h_step_hyp_5768 : σ → ℕ, ∀ α, h_step_hyp_5768 α = IsExpLtPred4 (M α + 10 * Real.log sc.T + 1) :=
    ⟨_, fun _ => rfl⟩
  have : ∀ α, NeZero (CoreArithmeticNs2378 α) := fun α => ⟨by rw [hQf]; exact (exp_le_lem_652 _).ne'⟩
  have : ∀ α, NeZero (h_step_hyp_5768 α) := fun α => ⟨by rw [h_step_hyp_26424]; exact (exp_le_lem_652 _).ne'⟩
  have h_ne_zero_hyp_2010 : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log val_fld_2864]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ CoreArithmeticNs2378 α := fun α => by
    rw [hQf]
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [polynomial_rings_eq_lem_774 α]), h_ne_zero_hyp_2010]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ IsExpLtPred4 (M α) := log_exp_le_lem_170 _
  have h_log_le_hyp_744 : ∀ α, M α ≤ Real.log (CoreArithmeticNs2378 α) := fun α => by rw [hQf]; exact log_exp_le_lem_132 _
  have h_log_hyp_536 : ∀ α, Real.log (CoreArithmeticNs2378 α) ≤ M α + 1 := fun α => by rw [hQf]; exact log_le_lem_534 (prop_fld_1538 α)
  have hQ₂ : ∀ α, (CoreArithmeticNs2378 α : ℝ) * sc.T ^ 10 ≤ h_step_hyp_5768 α := fun α => by
    rw [hQf, h_step_hyp_26424]
    calc (IsExpLtPred4 (M α) : ℝ) * sc.T ^ 10 ≤ Real.exp (M α + 1) * Real.exp (10 * Real.log sc.T) := by
          rw [h_ne_zero_hyp_2010]; exact mul_le_mul_of_nonneg_right (exp_le_lem_602 (prop_fld_1538 α)) (by positivity)
      _ = Real.exp (M α + 10 * Real.log sc.T + 1) := by rw [← Real.exp_add]; ring_nf
      _ ≤ IsExpLtPred4 (M α + 10 * Real.log sc.T + 1) := log_exp_le_lem_170 _
  have h_log_le_hyp_460 : ∀ α, M α + 10 * Real.log sc.T + 1 ≤ Real.log (h_step_hyp_5768 α) := fun α => by
    rw [h_step_hyp_26424]; exact log_exp_le_lem_132 _
  have h_log_hyp_454 : ∀ α, Real.log (h_step_hyp_5768 α) ≤ M α + 10 * Real.log sc.T + 2 := fun α => by
    rw [h_step_hyp_26424]; have := log_le_lem_534 (x := M α + 10 * Real.log sc.T + 1) (by linarith [prop_fld_1538 α])
    linarith
  have h_step_hyp_20778 : ∀ α, lo ≤ Real.log (CoreArithmeticNs2378 α) := fun α => (h_le_hyp_14438 α).trans (h_log_le_hyp_744 α)
  have h_log_le_hyp_132 : ∀ α, Real.log (CoreArithmeticNs2378 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_log_hyp_536 α, hMU α]
  have h_lt_hyp_2098 : ∀ α, lo ≤ Real.log (h_step_hyp_5768 α) := fun α => by linarith [h_le_hyp_14438 α, h_log_le_hyp_460 α]
  have h_le_hyp_14644 : ∀ α, Real.log (h_step_hyp_5768 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_log_hyp_454 α, hMU α]
  have h_sum_hyp_8 : ConvexMeasureNs1482.convexMeasureDef_656 sc ≤ o₁ sc := by
    unfold ConvexMeasureNs1482.convexMeasureDef_656 o₁ ConvexMeasureNs1482.tendstoDef; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_3768 : ConvexMeasureNs1482.tendstoDef sc 3 ≤ o₁ sc := h_sum_hyp_8
  have hn2 := ConvexMeasureNs1482.card_le_lem_582 (q := q) (q' := q') (Q := CoreArithmeticNs2378) h_le_hyp_7182 h_le_hyp_10488 hT hcard s.ζ
    (fun α => cast (congrArg (ZmodLogZmodStruct w sc (q α)) (h_step_hyp_21394 α)) (ζ' α)) h_step_hyp_50368 h_step_hyp_38028 s.good
    (fun α => convex_measure_prop_lem_476 (h_step_hyp_21394 α) (ζ' α) (hζ' α)) h_step_hyp_28466 h_step_hyp_43496 h_step_hyp_44986 h_step_hyp_16724 h_step_hyp_49226 h_step_hyp_25536 h_step_hyp_48780 h_step_hyp_51512
    (fun α => (h_step_hyp_62604 α).1) hQ (fun α => (h_log_le_hyp_132 α).trans h_lt_hyp_20)
    (fun α => ⟨(hS _ (hP α)).1 (CoreArithmeticNs2378 α) (h_step_hyp_20778 α) (h_log_le_hyp_132 α),
      h_step_hyp_15758 _ (convex_measure_eq_lem_1860 θ) α (CoreArithmeticNs2378 α) (h_step_hyp_20778 α) (h_log_le_hyp_132 α),
      h_step_hyp_15758 _ (convex_measure_eq_lem_5650 θ) α (CoreArithmeticNs2378 α) (h_step_hyp_20778 α) (h_log_le_hyp_132 α)⟩)
    (fun α => ⟨h_step_hyp_15758 _ convex_measure_le_lem_698 α (CoreArithmeticNs2378 α) (h_step_hyp_20778 α) (h_log_le_hyp_132 α),
      h_step_hyp_15758 _ (convex_measure_eq_lem_5690 (convex_measure_eq_lem_1860 θ)) α (CoreArithmeticNs2378 α) (h_step_hyp_20778 α) (h_log_le_hyp_132 α),
      h_step_hyp_15758 _ (convex_measure_eq_lem_5690 (convex_measure_eq_lem_5650 θ)) α (CoreArithmeticNs2378 α) (h_step_hyp_20778 α) (h_log_le_hyp_132 α)⟩)
    h_step_hyp_5768 hQ₂ (fun α => (h_le_hyp_14644 α).trans h_lt_hyp_20)
    (fun α => h_step_hyp_15758 _ (convex_measure_eq_lem_1860 θ) α (h_step_hyp_5768 α) (h_lt_hyp_2098 α) (h_le_hyp_14644 α))
  refine ⟨⟨ζ', hζ', IsZmodZmodPropPred38 θ q' s.y, ?_, ?_⟩, rfl, ?_⟩
  · rcases isEmpty_or_nonempty σ with hσ | hσ
    · intro X hX
      have e0 : √(Fintype.card σ : ℝ) = 0 := by simp [Fintype.card_eq_zero]
      have a1 := MatrixLinearExpansionNs.IsZmodZmodPropPred38 θ q' s.sum_ne_zero_of_abs_lem X hX; have a2 := hn2 X hX
      have a3 := s.sum_ne_zero_of_abs_lem X hX
      have hpi : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (cast (congrArg (ZmodLogZmodStruct w sc (q α)) (h_step_hyp_21394 α)) (ζ' α)).toConvexMeasureNs1988) =
          ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988 := congrArg ConvexMeasureNs1988.coreArithmeticDef_34 (funext fun α => isEmptyElim α)
      rw [hpi] at a2; rw [e0, mul_zero] at a1 a2 a3
      have hxy : (IsZmodZmodPropPred38 θ q' s.y).Y X = s.y.Y X := by
        apply dist_le_zero.mp
        have t1 := dist_triangle ((IsZmodZmodPropPred38 θ q' s.y).Y X)
          ((IsZmodZmodPropPred38 θ q' (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)).Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).Y X)
        have t2 := dist_triangle ((IsZmodZmodPropPred38 θ q' s.y).Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).Y X) (s.y.Y X)
        rw [dist_comm ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).Y X)] at t2
        linarith
      rw [hxy]
      have hS1 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [hr.prop_fld_2148])
      have hS0 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.prop_fld_1016])
      have prop_fld_1244 : 0 ≤ h_step_hyp_30626 := le_trans (div_nonneg zero_le_one (by linarith [hr.prop_fld_2148])) hr.prop_fld_1112
      exact PolynomialRingsNs52.witt_subspace_prop_lem_1006 s.rat
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hS1))
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hS0))
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) prop_fld_1244)) X hX
    have h_card_hyp_100 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have h_step_hyp_48008 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
    obtain ⟨hb1, hb2⟩ := core_arithmetic_le_lem_5544 h_step_hyp_48008 h_le_hyp_8990 hr.prop_fld_2148 hr.prop_fld_1112 θ.coe_nonneg h_lt_hyp_768
    have h_le_hyp_12680 : 0 < S₁ := by linarith [hr.prop_fld_2148]
    have prop_fld_1244 : 0 < h_step_hyp_30626 := lt_of_lt_of_le (by positivity) hr.prop_fld_1112
    set s0 := √(2 * ((Fintype.card σ : ℝ) * z)) with hs0
    have h_step_hyp_26216 : 1 ≤ s0 := by
      rw [hs0, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have h_le_hyp_270 : s0 ≤ S₁ := by
      rw [hs0]
      calc √(2 * ((Fintype.card σ : ℝ) * z)) ≤ √(S₁ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [hr.prop_fld_2148])
        _ = S₁ := Real.sqrt_sq h_le_hyp_12680.le
    have hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s0 ^ 2 := by
      have polynomial_rings_eq_lem_1442 : ∀ α, (q α : ℝ) ≠ 0 := fun α => (by linarith [polynomial_rings_eq_lem_774 α] : (0 : ℝ) < q α).ne'
      have h_ne_zero_hyp_1986 : ∀ α, (q' α : ℝ) ≠ 0 := fun α => (by linarith [h_le_hyp_10924 α] : (0 : ℝ) < q' α).ne'
      rw [hs0, Real.sq_sqrt (by linarith),
        Real.log_mul (Finset.prod_ne_zero_iff.mpr fun α _ => polynomial_rings_eq_lem_1442 α)
          (Finset.prod_ne_zero_iff.mpr fun α _ => h_ne_zero_hyp_1986 α),
        Real.log_prod (fun α _ => polynomial_rings_eq_lem_1442 α), Real.log_prod (fun α _ => h_ne_zero_hyp_1986 α)]
      have e1 : ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hz α
      have e2 : ∑ α, Real.log (q' α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ =>
        (Real.log_le_log (by linarith [h_le_hyp_10924 α]) (h_step_hyp_25678 α)).trans (hz α)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e1 e2; linarith
    have h_le_hyp_688 : D ≤ S / 10 ^ 9 := by have := hr.prop_fld_1016; linarith
    have log_height_finrank_le_lem_62 := PolynomialRingsNs52.log_prop_of_prod_lem_6 hr θ (by linarith [hr.prop_fld_2148] : (θ : ℝ) ≤ S₁) q' h_step_hyp_26216 h_le_hyp_270 hH
      (by linarith : R ≤ S₁)
      (by linarith : R + 100 * ((θ : ℝ) + 2) * s0 * (1 + Real.log (s0 / h_step_hyp_30626)) + 10 ≤ S₁) h_le_hyp_688 s.rat
    exact PolynomialRingsNs52.witt_subspace_prop_lem_1006 log_height_finrank_le_lem_62 (by linarith) le_rfl
      (by nlinarith [mul_le_mul_of_nonneg_right h_lt_hyp_768 prop_fld_1244.le])
  · intro X hX
    have a1 := MatrixLinearExpansionNs.IsZmodZmodPropPred38 θ q' s.sum_ne_zero_of_abs_lem X hX; have a2 := hn2 X hX
    rw [show (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (cast (congrArg (ZmodLogZmodStruct w sc (q α)) (h_step_hyp_21394 α)) (ζ' α)).toConvexMeasureNs1988) =
      ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988 from congrArg ConvexMeasureNs1988.coreArithmeticDef_34 (funext fun α => convex_measure_eq_lem_7400 (h_step_hyp_21394 α) (ζ' α))] at a2
    have hsq : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
    have := dist_triangle ((IsZmodZmodPropPred38 θ q' s.y).Y X)
      ((IsZmodZmodPropPred38 θ q' (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)).Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y X)
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_3768 hsq]
  · intro δ hA
    have hp : ∀ α m μ, convexMeasureDef_770 h η P α m μ ≤ 1 := by
      intro α j μ; simp only [convexMeasureDef_770, AbelianHeightsNs136.convex_measure_eq_lem_2594]; split_ifs; exacts [(hP α).2.1 _ _, zero_le_one]
    have hA' := ConvexMeasureNs1482.convex_measure_prop_of_log_card_lem_84 hT hcard h_lt_hyp_20 h_le_hyp_10488 h_le_hyp_7182 hp (fun α => (h_step_hyp_62604 α).1) h_mem_hyp_3974 s.y
      (fun Q _ _ hl α => ⟨(hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2,
        h_step_hyp_15758 _ (convex_measure_eq_lem_1860 θ) α (Q α) (hl α).1 (hl α).2,
        h_step_hyp_15758 _ (convex_measure_eq_lem_5650 θ) α (Q α) (hl α).1 (hl α).2,
        h_step_hyp_15758 _ convex_measure_le_lem_698 α (Q α) (hl α).1 (hl α).2,
        h_step_hyp_15758 _ (convex_measure_eq_lem_5690 (convex_measure_eq_lem_1860 θ)) α (Q α) (hl α).1 (hl α).2,
        h_step_hyp_15758 _ (convex_measure_eq_lem_5690 (convex_measure_eq_lem_5650 θ)) α (Q α) (hl α).1 (hl α).2⟩)
      (fun α => IsCoreArithmeticExistsPred54 _ (convex_measure_eq_lem_5650 θ) α (q' α) (h_ne_zero_hyp_748 α) (h_log_le_hyp_586 α)) hA
    have heq : convexMeasureDef_770 h η (convexMeasureDef_368 θ P) = fun α m μ => min (convexMeasureDef_770 h η P α m μ) θ := funext h_step_hyp_21394
    have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 4 ≤ o₁ sc := by
      unfold o₁ ConvexMeasureNs1482.tendstoDef; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (hA' Q hQ' hl J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end ArtinDedekindLSeries.CoreArithmeticNs2200
