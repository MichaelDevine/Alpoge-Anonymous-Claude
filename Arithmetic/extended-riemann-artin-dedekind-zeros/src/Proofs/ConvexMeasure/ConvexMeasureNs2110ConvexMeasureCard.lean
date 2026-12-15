module

public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs508ConvexMeasureNs326
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart2
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct
public import Proofs.CoreArithmetic.AnalyticZeroFreePrimeSumLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs2110

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

private theorem convex_measure_prop_of_card_lem_28 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] (x : σ → w.A.M.F)
    {T G e : ℝ} (c₁ : ℕ) (hT : 100 ≤ T) (h_step_hyp_47444 : T ^ (c₁ + 3) ≤ G) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (he : e ≤ (T ^ (c₁ + 3))⁻¹) (hx0 : ∀ i, (x i).integrable_integral_eq_of_tendsto_lem = 0) (hx : ∀ i, w.ConvexMeasureNs14 (x i) G G e) :
    w.ConvexMeasureNs14 (core_arithmetic_prop_lem_1546 Finset.univ x) (8 * G ^ 2) (10 ^ 6 * G ^ 6) (T ^ (c₁ + 1))⁻¹ := by
  classical
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_mem_hyp_1064 : T ≤ T ^ (c₁ + 3) := le_self_pow₀ val_fld_5822 (by omega)
  have h_step_hyp_206 : T ≤ G := h_mem_hyp_1064.trans h_step_hyp_47444
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have hpos : 0 < T ^ (c₁ + 3) := by positivity
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = (T ^ (c₁ + 3))⁻¹ := ⟨_, rfl⟩
  have h_le_hyp_13278 : 0 < e₀ := by rw [he₀]; positivity
  have h_le_hyp_3900 : e₀ ≤ 1 := by rw [he₀]; exact inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  obtain ⟨N, h_step_hyp_57466⟩ : ∃ N : ℕ, N = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by
    rw [h_step_hyp_57466]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have hN2 : (N : ℝ) ≤ 2 * T := by rw [h_step_hyp_57466]; push_cast; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = N * (G + 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  have h_nat_deg_hyp_62 : S ≤ 4 * G ^ 2 := by
    rw [hS]
    calc (N : ℝ) * (G + 2) ≤ (2 * G) * (2 * G) := by gcongr <;> linarith
      _ = 4 * G ^ 2 := by ring
  have hS1 : 1 ≤ S := by rw [hS]; nlinarith
  have diff_on_diff_exists_lem_8 : Real.log (2 * S / e₀) ≤ 8 * G ^ 3 := by
    have hq : 2 * S / e₀ = 2 * S * T ^ (c₁ + 3) := by rw [he₀, div_inv_eq_mul]
    rw [hq]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 * S * T ^ (c₁ + 3) by positivity)
    have h2 : 2 * S * T ^ (c₁ + 3) ≤ 2 * (4 * G ^ 2) * G := by gcongr
    nlinarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * S / e₀) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_le_hyp_13278]
    linarith
  obtain ⟨ω, -, -, hΛ, -⟩ := log_prime_sum_iff_lem_2 (x := max (10 ^ 6)
      (8 * S * (N : ℝ) ^ 3 * ((N : ℝ) * G + 2000 * N * S * Real.log (2 * S / e₀)) / (1 / 2 : ℝ) ^ 3))
      (le_max_left _ _)
  have hsum := (w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := N) (by rw [h_step_hyp_57466]; simp) (by rw [h_step_hyp_57466]; omega) x
    (fun _ => 1) ω (R₀ := G) (B₀ := G) (e₀ := e₀) (e₁ := 1 / 2) (S := S) (fun i _ => hx0 i)
    (fun i _ => CombinatoricsGraphNs232.ConvexMeasureNs14.mono w (hx i) le_rfl le_rfl (he.trans he₀.symm.le)) (fun _ _ => le_rfl)
    (by linarith) h_ne_zero_hyp_1506.le h_le_hyp_13278 h_le_hyp_3900 (by norm_num) hS ((le_max_right _ _).trans hΛ)).1
  simp only [one_smul] at hsum
  refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono w hsum (by linarith) ?_ ?_
  · have h_dvd_hyp_186 : (N : ℝ) ≤ 2 * G := by linarith
    have h1 : (N : ℝ) * G ≤ 2 * G ^ 6     := by
      have : G ^ 2 ≤ G ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have h2 : 2000 * (N : ℝ) * S * Real.log (2 * S / e₀) ≤ 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 3) := by
      gcongr
    nlinarith
  · have hp : T ^ (c₁ + 3) = T ^ (c₁ + 1) * T ^ 2 := by rw [← pow_add]
    have hp0 : 0 < T ^ (c₁ + 1) := by positivity
    calc 20 * (N : ℝ) * e₀ ≤ 20 * (2 * T) * e₀ := by gcongr
      _ = (T ^ (c₁ + 1))⁻¹ * (40 / T) := by rw [he₀, hp]; field_simp; ring
      _ ≤ (T ^ (c₁ + 1))⁻¹ * 1 := by
          gcongr
          rw [div_le_one val_fld_2864]; linarith
      _ = (T ^ (c₁ + 1))⁻¹ := mul_one _

private theorem log_le_lem_228 {c c₁ : ℕ} (hc : c₁ + 5 ≤ c) {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hR : ConvexMeasureNs326 c sc g)
    (hG : (g.β * sc.T) ^ c ≤ sc.G) : sc.T ^ (c₁ + 5) ≤ sc.G ∧ sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹ := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  unfold ConvexMeasureNs326 ArtinGaloisNs1314 at hR
  obtain ⟨⟨he, -⟩, -, -, hβ, -⟩ := hR
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans hβ
  have h1 : sc.T ^ (c₁ + 5) ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 hc
  have h2 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_le_hyp_2972) c
  refine ⟨h1.trans (h2.trans hG), he.trans ?_⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega))

private theorem convex_measure_eq_of_card_lem_4 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {Pl h_step_hyp_49496 σ : Type} [Fintype σ] [DecidableEq σ]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ) (c₁ : ℕ) (hT : 100 ≤ sc.T) (h_step_hyp_47444 : sc.T ^ (c₁ + 3) ≤ sc.G)
    (hcard : (Fintype.card σ : ℝ) ≤ sc.T) (he : sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹) (X : towerBound → Box Q) (hX : MatrixLinearNs1134 X) :
    w.ConvexMeasureNs14 ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y X) (8 * sc.G ^ 2) (10 ^ 6 * sc.G ^ 6)
      (sc.T ^ (c₁ + 1))⁻¹ := by
  classical
  have hY : MatrixLinearNs1134 fun o => e.wittSubspaceDef_454 u (X o) := PolynomialRingsNs52.convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 u) X hX
  have matrix_linear_eq_lem_10524 : ∀ α, MatrixLinearNs1134 fun o => e.wittSubspaceDef_454 u (X o) α :=
    ((convex_measure_iff_lem_316 (E := fun α o => e.wittSubspaceDef_454 u (X o) α)).mp hY).1
  exact convex_measure_prop_of_card_lem_28 (fun α => (J α).Y fun o => e.wittSubspaceDef_454 u (X o) α) c₁ hT h_step_hyp_47444 hcard he
    (fun α => (J α).mean _ (matrix_linear_eq_lem_10524 α)) (fun α => (J α).approx _ (matrix_linear_eq_lem_10524 α))

private theorem card_le_lem_164 {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ]
    (h : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)) : (Fintype.card σ : ℝ) ≤ sc.T := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  refine h.trans ?_
  simpa using Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 : ℝ) / 100 ≤ 1 by norm_num)

theorem convex_measure_le_lem_896 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      PolynomialRingsNs52.WittSubspaceNs42 (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u) (sc.G ^ 4) (sc.G ^ 20) (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 5, ?_⟩
  intro c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u _ X hX
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h_step_hyp_56868, he⟩ := log_le_lem_228 hc hR hG
  have h_step_hyp_47444 : sc.T ^ (c₁ + 3) ≤ sc.G := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans h_step_hyp_56868
  have hG : 100 ≤ sc.G := (le_self_pow₀ val_fld_5822 (by omega)).trans h_step_hyp_47444 |>.trans' hT
  have h := convex_measure_eq_of_card_lem_4 e J u c₁ hT h_step_hyp_47444 (card_le_lem_164 hC.card_le) he X hX
  refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono w h ?_ ?_ ?_
  · have val_fld_4718 : 100 ≤ sc.G ^ 2 := by nlinarith
    have h4 : sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 := by ring
    rw [h4]
    nlinarith
  · have h_step_hyp_27294 : (100 : ℝ) ^ 14 ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
    have core_arithmetic_eq_lem_23628 : 0 ≤ sc.G ^ 6 := by positivity
    have : sc.G ^ 20 = sc.G ^ 6 * sc.G ^ 14 := by ring
    rw [this]
    nlinarith
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega))

theorem convex_measure_le_lem_70 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      PolynomialRingsNs52.WittSubspaceNs42 (ConvexMeasureNs440.zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N) (sc.G ^ 4) (sc.G ^ 20) (sc.T ^ c₁)⁻¹ := by
  classical
  refine ⟨c₁ + 5, ?_⟩
  intro c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ MatrixLinearNs2250 hC J u _ X hX
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨h_step_hyp_56868, he⟩ := log_le_lem_228 hc hR hG
  have h_step_hyp_47444 : sc.T ^ (c₁ + 3) ≤ sc.G := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans h_step_hyp_56868
  have h_le_hyp_5752 : sc.T ^ 5 ≤ sc.G := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans h_step_hyp_56868
  have h_le_hyp_596 : sc.T ≤ sc.G := (le_self_pow₀ val_fld_5822 (by omega)).trans h_le_hyp_5752
  have h_le_hyp_13034 : (10 : ℝ) ^ 10 ≤ sc.G := by
    refine le_trans ?_ h_le_hyp_5752
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ sc.T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have hcard := card_le_lem_164 hC.card_le
  have hAdd : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (X o).1 (X o).2 := PolynomialRingsNs52.convex_measure_eq_lem_5558 convex_measure_eq_lem_6780 X hX
  have hA := convex_measure_eq_of_card_lem_4 e J u c₁ hT h_step_hyp_47444 hcard he _ hAdd
  have hfst : MatrixLinearNs1134 fun o => (X o).1 := PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9628 X hX
  have hH : H (fun o => (X o).1) ≤ sc.T ^ 2 := by
    have h1 := AnalyticZeroFree.log_card_sum_le_lem_20 hfst.1
    have h_card_hyp_24 : (Fintype.card (CoreArithmeticNs2200.Box Q) : ℝ) = ∏ α, (Q α : ℝ) := by
      simp [CoreArithmeticNs2200.Box, Fintype.card_pi, ZMod.card]
    have h2 : Real.log (∏ α, (Q α : ℝ)) = ∑ α, Real.log (Q α) :=
      Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))
    have h3 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun α => Real.log (Q α)) (sc.T / 100)
        (fun α _ => hC.log_fld_2 α)
      simpa [nsmul_eq_mul] using this
    rw [h_card_hyp_24, h2] at h1
    have h4 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) := by gcongr
    nlinarith
  have h_ne_zero_hyp_1506 : 0 < sc.G := by linarith
  have val_fld_2938 : 1 ≤ sc.G := by linarith
  have val_fld_4290 : sc.G ≤ sc.G ^ 3 := le_self_pow₀ val_fld_2938 (by norm_num)
  obtain ⟨ω, -, -, hΛ, -⟩ := log_prime_sum_iff_lem_2 (x := max (10 ^ 6) ((sc.G ^ 24) ^ 140)) (le_max_left _ _)
  have hr : PolynomialRingsNs52.ConvexMeasureNs508.ConvexMeasureNs326 (sc.G ^ 24) (sc.G ^ 3) (1 / (4 * sc.G ^ 3)) := by
    refine ⟨by linarith, le_of_eq (by ring), le_rfl, ?_, ⟨ω, (le_max_right _ _).trans hΛ⟩⟩
    rw [div_le_one (by positivity)]
    linarith
  have hB := PolynomialRingsNs52.ConvexMeasureNs508.log_prop_lem_16 hr hA (by nlinarith) (by
      have h_step_hyp_41014 : (4 * 10 ^ 6 : ℝ) ≤ sc.G ^ 18 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_13034 18)
      have : sc.G ^ 24 = sc.G ^ 6 * sc.G ^ 18 := by ring
      rw [this]
      nlinarith [pow_pos h_ne_zero_hyp_1506 6])
    1 (by simpa using one_le_pow₀ val_fld_2938) hfst.1 (σ := sc.T) val_fld_5822 (by linarith) hH (η := 1 / sc.G ^ 24) le_rfl
    (div_le_one_of_le₀ (one_le_pow₀ val_fld_2938) (by positivity))
  simp only [NNReal.coe_one, one_mul] at hB
  refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono w hB ?_ ?_ ?_
  ·
    have hq : sc.T / (1 / (4 * sc.G ^ 3)) = 4 * sc.T * sc.G ^ 3 := by rw [one_div, div_inv_eq_mul]; ring
    have h_log_le_hyp_990 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506).trans (by linarith)
    have h5 : 4 * sc.T * sc.G ^ 3 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G * sc.G * sc.G ^ 3 := by ring
      rw [this]
      gcongr
      linarith
    have hl : Real.log (sc.T / (1 / (4 * sc.G ^ 3))) ≤ 5 * sc.G := by
      rw [hq]
      calc Real.log (4 * sc.T * sc.G ^ 3) ≤ Real.log (sc.G ^ 5) := Real.log_le_log (by positivity) h5
        _ = 5 * Real.log sc.G := by rw [Real.log_pow]; norm_num
        _ ≤ 5 * sc.G := by linarith
    have h_ne_zero_hyp_608 : 0 ≤ 1 + Real.log (sc.T / (1 / (4 * sc.G ^ 3))) := by
      have : 0 ≤ Real.log (sc.T / (1 / (4 * sc.G ^ 3))) := by
        rw [hq]; apply Real.log_nonneg; nlinarith [one_le_pow₀ (n := 3) val_fld_2938]
      linarith
    have hR1 : 20 * sc.T * (1 + Real.log (sc.T / (1 / (4 * sc.G ^ 3)))) ≤ 20 * sc.G * (6 * sc.G) := by
      gcongr
      linarith
    have hη : 1 / sc.G ^ 24 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ val_fld_2938) (by positivity)
    have val_fld_4718 : 1000 ≤ sc.G ^ 2 := by nlinarith
    have h4 : sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 := by ring
    rw [h4]
    nlinarith
  ·
    have h_log_le_hyp_990 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506).trans (by linarith)
    have hl : Real.log (sc.G ^ 24) ≤ 24 * sc.G := by rw [Real.log_pow]; push_cast; linarith
    have h7 : (10 : ℝ) ^ 9 ≤ sc.G ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_13034 7)
    have h_le_hyp_12564 : 0 ≤ sc.G ^ 13 := by positivity
    have e1 : 10 ^ 6 * sc.G ^ 6 ≤ 10 ^ 6 * sc.G ^ 13 := by
      gcongr
      · norm_num
    have e2 : 2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * Real.log (sc.G ^ 24) ≤ 2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * (24 * sc.G) := by
      gcongr
    have matrix_linear_eq_lem_9940 : (2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * (24 * sc.G) : ℝ) = 48 * 10 ^ 6 * sc.G ^ 13 := by ring
    have matrix_linear_eq_lem_662 : sc.G ^ 20 = sc.G ^ 13 * sc.G ^ 7 := by ring
    rw [matrix_linear_eq_lem_662]
    nlinarith
  ·
    have ht : 0 < (sc.T ^ c₁)⁻¹ := by positivity
    have e1 : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ * 100⁻¹ := by
      rw [pow_succ, mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) ht.le
    have e2 : 1 / sc.G ≤ (sc.T ^ c₁)⁻¹ * 100⁻¹ := by
      rw [one_div]
      refine (inv_anti₀ (by positivity) h_step_hyp_56868).trans ?_
      rw [pow_add, mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) ?_) ht.le
      exact hT.trans (le_self_pow₀ val_fld_5822 (by norm_num))
    have matrix_linear_eq_lem_9940 : 1 / (4 * sc.G ^ 3) ≤ 1 / sc.G := one_div_le_one_div_of_le h_ne_zero_hyp_1506 (by linarith)
    have matrix_linear_eq_lem_662 : 1 / sc.G ^ 24 ≤ 1 / sc.G := one_div_le_one_div_of_le h_ne_zero_hyp_1506 (le_self_pow₀ val_fld_2938 (by norm_num))
    linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs2110
