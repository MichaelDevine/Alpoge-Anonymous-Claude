module
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
public import Proofs.ConvexMeasure.AnalyticZeroFreeFlatConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1060

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem log_exp_le_lem_166 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 20 ≤ Real.log S₁ := by
  have he : Real.exp 20 < 10 ^ 9 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    calc Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 2.7182818286 ^ 20 := by gcongr
      _ ≤ 10 ^ 9 := by norm_num
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

theorem log_sqrt_le_lem_2 {S₁ δ θ u : ℝ} (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ δ) (h_ne_zero_hyp_2022 : 0 ≤ θ)
    (hδ1 : δ ≤ 1) (hθ : θ ≤ 1) (hu : 1 ≤ u) (hs : Real.sqrt 2 * u ≤ S₁) :
    200 * (θ + 2) * (Real.sqrt 2 * u) * (1 + Real.log (Real.sqrt 2 * u / δ)) + 20 ≤ 2000 * u * Real.log S₁ := by
  have hL := log_exp_le_lem_166 hS₁
  have hS0 : 0 < S₁ := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have norm_le_lem_480 : Real.sqrt 2 ≤ 1.415 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hr1 : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have artin_galois_eq_lem_9628 : 0 < Real.sqrt 2 * u := by positivity
  have hSd : 1 ≤ S₁ * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have diff_on_diff_exists_lem_8 : Real.log (Real.sqrt 2 * u / δ) ≤ 2 * Real.log S₁ := by
    have h1 : Real.sqrt 2 * u / δ ≤ S₁ * S₁ := by
      rw [div_le_iff₀ prop_fld_1244]
      nlinarith
    calc Real.log (Real.sqrt 2 * u / δ) ≤ Real.log (S₁ * S₁) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_mul hS0.ne' hS0.ne']; ring
  have hB : 1 + Real.log (Real.sqrt 2 * u / δ) ≤ 2.05 * Real.log S₁ := by linarith
  have hA : 0 ≤ 1 + Real.log (Real.sqrt 2 * u / δ) := by
    have h1 : 1 ≤ Real.sqrt 2 * u / δ := by
      rw [le_div_iff₀ prop_fld_1244]; nlinarith
    have := Real.log_nonneg h1; linarith
  have hC : 200 * (θ + 2) * (Real.sqrt 2 * u) ≤ 600 * 1.415 * u := by nlinarith
  have val_fld_5594 : 0 ≤ 200 * (θ + 2) * (Real.sqrt 2 * u) := by positivity
  calc 200 * (θ + 2) * (Real.sqrt 2 * u) * (1 + Real.log (Real.sqrt 2 * u / δ)) + 20
      ≤ 600 * 1.415 * u * (2.05 * Real.log S₁) + 20 := by gcongr
    _ ≤ 2000 * u * Real.log S₁ := by nlinarith

theorem convex_measure_prop_of_log_sqrt_lem_10 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {S S₁ h_step_hyp_30626 z R D o : ℝ} {θ : ℝ≥0}
    (hr : ConvexMeasureStruct30 S S₁ h_step_hyp_30626) (hθ : θ ≤ 1) (hz : 1 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z)
    (hq' : ∀ α, (q' α : ℝ) ≤ q α) (h_ne_zero_hyp_434 : (Fintype.card σ : ℝ) * z ≤ S₁)
    (hR : R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁) (hD : D ≤ S / 10 ^ 10)
    {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs42 (ConvexMeasureNs1482.IsZmodZmodPropPred10 θ q' y) (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + 30 * h_step_hyp_30626) := by
  have hS₁ := hr.prop_fld_2148
  have hS0 : 0 < S₁ := by linarith
  have prop_fld_1244 : 0 < h_step_hyp_30626 := lt_of_lt_of_le (by positivity) hr.prop_fld_1112
  have hM : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  set u := Real.sqrt (Fintype.card σ * z) with h_step_hyp_27284
  have h_card_le_hyp_332 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  have hu1 : 1 ≤ u := by rw [h_step_hyp_27284, Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hu2 : u ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by positivity)
  have norm_le_lem_480 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs1 : 1 ≤ Real.sqrt 2 * u := by nlinarith
  have hsS : Real.sqrt 2 * u ≤ S₁ := by
    have h2 : (Real.sqrt 2 * u) ^ 2 ≤ S₁ ^ 2 := by
      rw [mul_pow, norm_le_lem_480, hu2]; nlinarith
    nlinarith [h2]
  have h_mem_hyp_2086 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_le_hyp_7746 : ∀ α, (0 : ℝ) < q' α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q' α))
  have hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ (Real.sqrt 2 * u) ^ 2 := by
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun α _ => (h_mem_hyp_2086 α).ne')
      (Finset.prod_ne_zero_iff.2 fun α _ => (h_le_hyp_7746 α).ne'),
      Real.log_prod (fun α _ => (h_mem_hyp_2086 α).ne'), Real.log_prod (fun α _ => (h_le_hyp_7746 α).ne'),
      mul_pow, norm_le_lem_480, hu2]
    have h1 : ∑ α, Real.log (q α) ≤ Fintype.card σ * z := by
      calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hq α
        _ = Fintype.card σ * z := by simp
    have h2 : ∑ α, Real.log (q' α) ≤ Fintype.card σ * z := by
      calc ∑ α, Real.log (q' α) ≤ ∑ _α : σ, z :=
            Finset.sum_le_sum fun α _ => (Real.log_le_log (h_le_hyp_7746 α) (hq' α)).trans (hq α)
        _ = Fintype.card σ * z := by simp
    linarith
  have h_norm_le_hyp_48 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ := θ.coe_nonneg
  have h_eq_hyp_534 := log_sqrt_le_lem_2 hS₁ hr.prop_fld_1112 h_ne_zero_hyp_2022 hr.prop_fld_2226 h_norm_le_hyp_48 hu1 hsS
  have hL := log_exp_le_lem_166 hS₁
  have hpos : 0 ≤ 2000 * u * Real.log S₁ := by positivity
  have h_le_hyp_1344 := hr.prop_fld_1016
  have h1 := ConvexMeasureNs1482.log_prop_of_prod_lem_10 (q' := q') hr θ (by linarith) hs1 hsS hH (by linarith) (by linarith)
    (by linarith) h
  unfold ConvexMeasureNs1482.IsZmodZmodPropPred10
  refine witt_subspace_prop_lem_1006 (convex_measure_prop_lem_496 _ h1) (by linarith) le_rfl ?_
  nlinarith


theorem convex_measure_prop_lem_1224 {σ : Type} {P : σ → AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0)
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

theorem convex_measure_eq_lem_3602 {σ : Type} (θ : ℝ≥0) (P : σ → AbelianHeightsNs136) (h η : ℝ) (α : σ) :
    (convexMeasureDef_368 θ P α).convex_measure_eq_lem_2594 h η = fun j μ => min ((P α).convex_measure_eq_lem_2594 h η j μ) θ := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, convexMeasureDef_368]
  split_ifs <;> simp

theorem convex_measure_eq_lem_160 {σ : Type} (θ : ℝ≥0) (P : σ → AbelianHeightsNs136) (h η : ℝ) (α : σ) :
    (convexMeasureDef_176 θ P α).convex_measure_eq_lem_2594 h η = fun j μ => (P α).convex_measure_eq_lem_2594 h η j μ - θ := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, convexMeasureDef_176]
  split_ifs <;> simp

theorem zmod_le_lem_44 {sc : CoreArithmeticNs3364} (hT : 1 ≤ sc.T) : ConvexMeasureNs1482.convexMeasureDef_656 sc ≤ o₁ sc := by
  unfold ConvexMeasureNs1482.convexMeasureDef_656 o₁ ConvexMeasureNs1482.tendstoDef
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)


theorem zmod_eq_lem_506 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (F : ∀ x : σ ⊕ σ, ConvexMeasureNs1988 w (ZMod (Sum.elim q q' x))) :
    MatrixLinearExpansionNs (tensorLiouvilleDef_10 (Equiv.sumPiEquivProdPi fun x => ZMod (Sum.elim q q' x)) (MatrixLinearNs370.convex_measure_eq_lem_4216 _)
        (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => F (Sum.inl α)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => F (Sum.inr α)))) (ConvexMeasureNs1988.coreArithmeticDef_34 F) 0 := by
  intro X hX
  obtain ⟨h_det_hyp_82, hI⟩ := (convex_measure_iff_lem_316 (E := fun x o => X o x)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210) hI
    (x := fun x => (F x).Y fun o => X o x) fun x =>
      ⟨convex_measure_eq_lem_3976 ((F x).mean _ (h_det_hyp_82 x)), (F x).fix _ (h_det_hyp_82 x)⟩
  have heq : (tensorLiouvilleDef_10 (Equiv.sumPiEquivProdPi fun x => ZMod (Sum.elim q q' x)) (MatrixLinearNs370.convex_measure_eq_lem_4216 _)
      (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => F (Sum.inl α)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => F (Sum.inr α)))).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 F).Y X := by
    show _ = core_arithmetic_prop_lem_1546 Finset.univ (fun x => (F x).Y fun o => X o x)
    rw [convex_measure_eq_lem_4132 hK hmem]
    rfl
  rw [heq, dist_self]

theorem convex_measure_eq_lem_7192 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (ζ : ZmodLogZmodStruct w sc q a) (hζ : ConvexMeasureNs1482.AbsZmodStruct2 ζ) : ConvexMeasureNs1482.AbsZmodStruct2 (e ▸ ζ) ∧ (e ▸ ζ).toConvexMeasureNs1988 = ζ.toConvexMeasureNs1988 := by
  subst e; exact ⟨hζ, rfl⟩

theorem convex_measure_nonempty_lem_4 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (h : Nonempty (w.ConvexMeasureNs1206 sc Q a)) : Nonempty (w.ConvexMeasureNs1206 sc Q b) := by
  subst e; exact h

theorem convex_measure_eq_lem_3092 {P P' : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (hP' : P'.ConvexMeasureSitesNs2 m k₀ k₁) :
    AbelianHeightsNs136.ConvexMeasureSitesNs2 (fun j k => (1 / 2 : ℝ≥0) * (P j k + P' j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  obtain ⟨h_eq_hyp_8490, h2', h_eq_hyp_9622, h_eq_hyp_1048⟩ := hP'
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k coeff_ne_zero_of_val_lem => ?_⟩
  · have := add_le_add (h1 k hab) (h_eq_hyp_8490 k hab)
    show (1 / 2 : ℝ≥0) * (P b k + P' b k) ≤ (1 / 2 : ℝ≥0) * (P a k + P' a k)
    gcongr
  · have := add_le_add (h2 i k) (h2' i k)
    calc (1 / 2 : ℝ≥0) * (P i k + P' i k) ≤ (1 / 2 : ℝ≥0) * (1 + 1) := by gcongr
      _ = 1 := by norm_num
  · simp [h3 i k hi, h_eq_hyp_9622 i k hi]
  · by_cases h0 : P i k = 0
    · refine h_eq_hyp_1048 i k fun h_deriv_hyp_28 => coeff_ne_zero_of_val_lem ?_
      simp [h0, h_deriv_hyp_28]
    · exact h4 i k h0

theorem convex_measure_eq_lem_6334 (P P' : AbelianHeightsNs136) (h η : ℝ) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (1 / 2 : ℝ≥0) * (P j k + P' j k)) h η = (1 / 2 : ℝ≥0) • (P.convex_measure_eq_lem_2594 h η + P'.convex_measure_eq_lem_2594 h η) := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

theorem artin_galois_subset_lem_36 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} {e e' : ℝ} (h : MatrixLinearExpansionNs y y' e)
    (he : e ≤ e') : MatrixLinearExpansionNs y y' e' := fun X hX => (h X hX).trans he

theorem convex_measure_eq_lem_3854 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y y' y'' : ConvexMeasureNs1988 w Γ} {e e' : ℝ}
    (h : MatrixLinearExpansionNs y y' e) (h' : MatrixLinearExpansionNs y' y'' e') : MatrixLinearExpansionNs y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))


theorem log_exp_le_lem_126 {x : ℝ} (hx : 0 ≤ x) :
    ∃ N : ℕ, 1 ≤ N ∧ Real.exp x ≤ N ∧ Real.log N ≤ x + 1 := by
  refine ⟨⌈Real.exp x⌉₊, ?_, Nat.le_ceil _, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  · have h1 : (⌈Real.exp x⌉₊ : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
    have h2 : 1 ≤ Real.exp x := Real.one_le_exp hx
    have h3 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h4 : Real.exp x + 1 ≤ Real.exp (x + 1) := by
      rw [Real.exp_add]; nlinarith
    have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by
      exact_mod_cast Nat.ceil_pos.2 (Real.exp_pos x)
    calc Real.log ⌈Real.exp x⌉₊ ≤ Real.log (Real.exp (x + 1)) := Real.log_le_log hpos (by linarith)
      _ = x + 1 := Real.log_exp _

theorem log_le_lem_868 {σ : Type} {q : σ → ℕ} [∀ α, NeZero (q α)] {T lo U : ℝ}
    (hT : (10 : ℝ) ^ 5000 ≤ T) (h_mem_hyp_3974 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U)
    (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q Q₂ : σ → ℕ, (∀ α, 1 ≤ Q α) ∧ (∀ α, 1 ≤ Q₂ α) ∧
      (∀ α, (q α : ℝ) * T ^ 10 ≤ Q α) ∧ (∀ α, (Q α : ℝ) * T ^ 10 ≤ Q₂ α) ∧
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log T) ∧
      (∀ α, lo ≤ Real.log (Q₂ α) ∧ Real.log (Q₂ α) ≤ U + 30 * Real.log T) := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le val_fld_2864]
    have := Real.exp_one_lt_d9
    have h_step_hyp_48100 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    exact le_trans (le_trans this.le (by norm_num)) (le_trans h_step_hyp_48100 hT)
  have h_ne_zero_hyp_2010 : T ^ 10 = Real.exp (10 * Real.log T) := by
    rw [show (10 : ℝ) * Real.log T = Real.log (T ^ 10) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have polynomial_rings_eq_lem_1442 : ∀ α, 0 ≤ Real.log (q α) := fun α =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have h_mem_hyp_2086 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne (q α)))
  set x : σ → ℝ := fun α => max lo (Real.log (q α) + 10 * Real.log T) with hx
  have hx0 : ∀ α, 0 ≤ x α := fun α => le_max_of_le_right (by linarith [polynomial_rings_eq_lem_1442 α])
  choose Q h_step_hyp_9322 hQe hQl using fun α => log_exp_le_lem_126 (hx0 α)
  choose Q₂ h_le_hyp_692 h_step_hyp_58392 h_step_hyp_18266 using fun α => log_exp_le_lem_126 (x := x α + 1 + 10 * Real.log T) (by linarith [hx0 α])
  have h_lt_hyp_742 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast h_step_hyp_9322 α
  have h_step_hyp_11076 : ∀ α, (0 : ℝ) < Q₂ α := fun α => by exact_mod_cast h_le_hyp_692 α
  have hxl : ∀ α, lo ≤ x α := fun α => le_max_left _ _
  have hxu : ∀ α, x α + 2 + 10 * Real.log T ≤ U + 30 * Real.log T := fun α => by
    have h1 : x α ≤ U + 20 * Real.log T - 2 := max_le (by linarith) (by linarith [h_mem_hyp_3974 α])
    linarith
  refine ⟨Q, Q₂, h_step_hyp_9322, h_le_hyp_692, fun α => ?_, fun α => ?_, fun α => ⟨?_, ?_⟩, fun α => ⟨?_, ?_⟩⟩
  · calc (q α : ℝ) * T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log T) := by
          rw [Real.exp_add, Real.exp_log (h_mem_hyp_2086 α), h_ne_zero_hyp_2010]
      _ ≤ Real.exp (x α) := Real.exp_le_exp.2 (le_max_right _ _)
      _ ≤ Q α := hQe α
  · have h1 : (Q α : ℝ) ≤ Real.exp (x α + 1) := by
      rw [← Real.exp_log (h_lt_hyp_742 α)]; exact Real.exp_le_exp.2 (hQl α)
    calc (Q α : ℝ) * T ^ 10 ≤ Real.exp (x α + 1) * Real.exp (10 * Real.log T) := by
          rw [h_ne_zero_hyp_2010]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (x α + 1 + 10 * Real.log T) := by rw [← Real.exp_add]
      _ ≤ Q₂ α := h_step_hyp_58392 α
  · rw [Real.le_log_iff_exp_le (h_lt_hyp_742 α)]
    exact (Real.exp_le_exp.2 (hxl α)).trans (hQe α)
  · linarith [hQl α, hxu α]
  · rw [Real.le_log_iff_exp_le (h_step_hyp_11076 α)]
    exact (Real.exp_le_exp.2 (by linarith [hxl α])).trans (h_step_hyp_58392 α)
  · linarith [h_step_hyp_18266 α, hxu α]

end ArtinDedekindLSeries.ConvexMeasureNs1060
