module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs1532ExpLePred32
public import Proofs.ArtinGalois.ArtinGaloisNs2358ArtinGalois2216

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs1532 in
theorem artin_galois_prop_of_card_lem_6 {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c cH c'' c' : ℕ} {B : ℝ}
    (h_le_hyp_11060 : IsExpLePred32 L (c + 10) cH) (S : ConvexMeasureNs30 w sc c cH c'' c' B) {ν : Type} [Fintype ν] [DecidableEq ν]
    (m : ℕ) (a : ν → ConvexMeasureNs884 L) (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, towerBound → convexMeasureDef_696 w.D (q i)) (κ : ν → ℝ≥0)
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (ht : ∀ i, ArtinGaloisNs2378 w sc c B m (a i)) (hq : ∀ i, ConvexMeasureNs1540 w sc m (q i))
    (hX : ∀ i, MatrixLinearNs1134 (X i)) (hκ : ∀ i, κ i ≤ 1) :
    w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth sc m) (fun p => κ p.1 • a p.1 p.2) (fun i => w.artinGaloisDef_1058 1 (X i))
      (core_arithmetic_prop_lem_1546 Finset.univ fun i => κ i • ArtinGaloisNs1532.matrix_linear_exists_lem_470 h_le_hyp_11060 S (a i) (q i) (X i)) := by
  classical
  have hT := S.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨core_arithmetic_eq_lem_3242, hdc, h_card_hyp_30⟩ := S.card_le_of_matrix_lem_2
  have h_step_hyp_40126 : 0 ≤ w.artinGaloisDef_1328 := by linarith
  have h_step_hyp_58940 : ∀ i, CoreArithmeticNs3170 w sc c B (a i) (q i) := fun i => polynomial_rings_prop_lem_1122 (ht i) (hq i)
  have h_step_hyp_21394 : ∀ i β, ConvexMeasureNs1910 (CoreArithmeticNs3364.depth sc m).n (a i β) := fun i β => by
    rw [CoreArithmeticNs3364.artin_galois_eq_lem_5298 (ht i).1 (ht i).2.1]
    obtain ⟨-, -, g, -, -, h_mem_hyp_1824⟩ := ht i
    exact (h_mem_hyp_1824 β).1
  have hω : w.ArtinGaloisNs846 (CoreArithmeticNs3364.depth sc m).ω := S.thin.artin_galois_le_lem_506
  obtain ⟨-, -, -, -, h_le_hyp_14316⟩ := CoreArithmeticNs1274.core_arithmetic_le_lem_4320 hT S.prop_fld_584 S.hc S.prop_fld_290 S.hc' S.prop_fld_2106
  have supp_deg_mem_lem := CoreArithmeticNs1274.log_le_lem_938 hT S.prop_fld_584 core_arithmetic_eq_lem_3242 hdc h_card_hyp_30 S.prop_fld_290 S.hc' S.prop_fld_2106
  have h_le_hyp_6652 : (0 : ℝ) ≤ (sc.T ^ (c + 10))⁻¹ := by positivity
  have h_mem_hyp_1064 : (100 : ℝ) ≤ sc.T ^ (c + 10) := hT.trans (le_self_pow₀ val_fld_5822 (by omega))
  have h_step_hyp_62094 : (sc.T ^ (c + 10))⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) h_mem_hyp_1064
  have matrix_eq_zero_lem_168 : ∀ p : ν × (L ≃ₐ[ℚ] L), ∃ J : w.ArtinGaloisNs814 (CoreArithmeticNs3364.depth sc m).ω p.2 (q p.1) (CoreArithmeticNs3364.depth sc m).n
      (κ p.1 • a p.1 p.2) (2 * (sc.T ^ cH + 2))
      (B * sc.T ^ cH + w.artinGaloisDef_1328 * (sc.T ^ cH + 2) * Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹))
      (31 * (sc.T ^ (c + 10))⁻¹) (CoreArithmeticNs3364.depth sc m).τ (31 * (sc.T ^ (c + 10))⁻¹),
      ∀ Z, J.Y Z = κ p.1 • (mvpoly_poly_ideal_eq_zero_lem_10 h_le_hyp_11060 S (h_step_hyp_58940 p.1) p.2).Y Z := by
    rintro ⟨i, β⟩
    obtain ⟨ConvexMeasureNs1344, hJ1⟩ := ArtinGaloisNs2574.artin_galois_eq_lem_4516 w (artin_galois_prop_lem_1656 (h_step_hyp_58940 i) β) (artin_galois_le_lem_20 (h_step_hyp_58940 i) (ht i) (hq i))
      (mvpoly_poly_ideal_eq_zero_lem_10 h_le_hyp_11060 S (h_step_hyp_58940 i) β)
    obtain ⟨CoreArithmeticNs820, hJ2⟩ := ArtinGaloisNs2574.artin_galois_prop_of_log_card_lem_6 w (e₁ := (sc.T ^ (c + 10))⁻¹) ConvexMeasureNs1344 (h_step_hyp_21394 i β) (κ i) (hκ i) hω
      h_le_hyp_6652 (one_le_pow₀ val_fld_5822) (by have := S.prop_fld_584; positivity) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)) (by positivity) supp_deg_mem_lem
    obtain ⟨CoreArithmeticNs2978, val_fld_5744⟩ := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs814.mono w (R' := 2 * (sc.T ^ cH + 2))
      (B' := B * sc.T ^ cH + w.artinGaloisDef_1328 * (sc.T ^ cH + 2) * Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹))
      (e' := 31 * (sc.T ^ (c + 10))⁻¹) (τ' := (CoreArithmeticNs3364.depth sc m).τ) (ε' := 31 * (sc.T ^ (c + 10))⁻¹) CoreArithmeticNs820
      le_rfl le_rfl (by linarith) (by show sc.τ ≤ _; rw [S.τ_eq]; exact h_le_hyp_14316) (by linarith)
    exact ⟨CoreArithmeticNs2978, fun Z => by rw [val_fld_5744, hJ2 Z, hJ1]⟩
  choose J hJY using matrix_eq_zero_lem_168
  let a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun p => κ p.1 • a p.1 p.2
  let injSumDef_2 : Finset (ν × (L ≃ₐ[ℚ] L)) := Finset.univ.filter fun p => a' p ≠ 0
  have ha0 : ∀ p ∉ injSumDef_2, a' p = 0 := fun p hp => by simpa [injSumDef_2] using hp
  have hs : ∀ p, ConvexMeasureNs1910 (CoreArithmeticNs3364.depth sc m).n (a' p) := fun p => (h_step_hyp_21394 p.1 p.2).smul (κ p.1)
  have hN : (injSumDef_2.card : ℝ) ≤ sc.T ^ 2 := by
    have h1 : injSumDef_2.card ≤ Fintype.card (ν × (L ≃ₐ[ℚ] L)) := Finset.card_le_univ _
    rw [Fintype.card_prod, galois_finrank_card_exists_lem] at h1
    calc (injSumDef_2.card : ℝ) ≤ ((Fintype.card ν * Fintype.card w.D : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (Fintype.card ν : ℝ) * Fintype.card w.D := by push_cast; ring
      _ ≤ sc.T * sc.T := mul_le_mul hν (hdc.trans h_card_hyp_30) (by positivity) (by linarith)
      _ = sc.T ^ 2 := by ring
  obtain ⟨hε, he⟩ := CoreArithmeticNs1274.core_arithmetic_le_lem_5636 (c := c) hT S.hc (Nat.cast_nonneg _) hN
  have h_step_hyp_24144 : (1 : ℝ) ≤ 2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹ := by
    rw [div_inv_eq_mul]
    have h1 := one_le_pow₀ (n := cH) val_fld_5822
    have h2 := one_le_pow₀ (n := c + 10) val_fld_5822
    nlinarith
  have hB₀ : 0 ≤ B * sc.T ^ cH + w.artinGaloisDef_1328 * (sc.T ^ cH + 2) *
      Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹) := by
    have := S.prop_fld_584
    exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg h_step_hyp_40126 (by positivity)) (Real.log_nonneg h_step_hyp_24144))
  have matrix_linear_mem_lem_1702 := ArtinGaloisNs2358.artin_galois_prop_of_card_lem_16 w (sc := CoreArithmeticNs3364.depth sc m) hω injSumDef_2 ha0 hs (fun p => J p.1)
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.T) cH; linarith) hB₀ (by positivity) (by linarith)
    (by show _ + sc.e / 2 ≤ _; rw [S.polynomial_rings_iff_lem_178]; exact hε) (by show _ ≤ sc.e; rw [S.polynomial_rings_iff_lem_178]; exact he)
    (fun h1 => by
      show ArtinGaloisNs2358.IsLogLePred10 _ _ _ _ _ _ sc.e sc.G sc.ω.Λ
      rw [S.polynomial_rings_iff_lem_178, S.sum_eq_lem_1440]
      exact CoreArithmeticNs1274.log_prop_lem_14 hT S.prop_fld_584 core_arithmetic_eq_lem_3242 hdc h_card_hyp_30 (by exact_mod_cast h1) hN S.prop_fld_290 S.hc' S.prop_fld_2106)
    X hX
  have matrix_linear_exists_lem_288 : (core_arithmetic_prop_lem_1546 Finset.univ fun i => κ i • ArtinGaloisNs1532.matrix_linear_exists_lem_470 h_le_hyp_11060 S (a i) (q i) (X i)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun γ => core_arithmetic_prop_lem_1546 Finset.univ fun τ' =>
        if h : (γ, τ') ∈ injSumDef_2 then (J (γ, τ')).Y (X γ) else 0 := by
    congr 1
    funext γ
    rw [matrix_eq_lem_658 h_le_hyp_11060 S (h_step_hyp_58940 γ), PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.convex_measure_eq_lem_336]
    congr 1
    funext τ'
    by_cases hl : (γ, τ') ∈ injSumDef_2
    · rw [dif_pos hl, hJY (γ, τ')]
      have coeff_ne_zero_of_val_lem : a γ τ' ≠ 0 := by
        intro h0
        simp only [injSumDef_2, a', Finset.mem_filter, Finset.mem_univ, true_and] at hl
        exact hl (by rw [h0, _root_.smul_zero])
      rw [if_neg coeff_ne_zero_of_val_lem]
    · rw [dif_neg hl]
      have h0 : κ γ = 0 ∨ a γ τ' = 0 := by
        simp only [injSumDef_2, a', Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hl
        exact smul_eq_zero.1 hl
      rcases h0 with hk | ha
      · rw [hk, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
      · rw [if_pos ha, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]
  rw [matrix_linear_exists_lem_288]
  exact matrix_linear_mem_lem_1702

open ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs1532 in
def artinGaloisDef_704 {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c cH c'' c' : ℕ} {B : ℝ} (h_le_hyp_11060 : IsExpLePred32 L (c + 10) cH)
    (S : ConvexMeasureNs30 w sc c cH c'' c' B) : ArtinGaloisNs36 w sc c B where
  matrix_linear_exists_lem_470 := ArtinGaloisNs1532.matrix_linear_exists_lem_470 h_le_hyp_11060 S
  eqv := by intro m q _ a ht hq; exact artin_galois_prop_lem_1810 h_le_hyp_11060 S ht hq
  coreArithmeticDef_824 := by intro m q _ a X ht hq hX; exact artin_galois_prop_lem_1968 h_le_hyp_11060 S X ht hq hX
  fix := by intro m q _ a X ht hq hX; exact artin_galois_prop_lem_1512 h_le_hyp_11060 S X ht hq hX
  approx := by intro m q _ a X ht hq hX; exact artin_galois_prop_lem_3074 h_le_hyp_11060 S X ht hq hX
  zero := by intro q _ X; exact artin_galois_eq_lem_2412 h_le_hyp_11060 S q X
  prop_fld_2346 := by
    intro ν _ _ m a q _ X κ hν ht hq hX hκ
    exact artin_galois_prop_of_card_lem_6 h_le_hyp_11060 S m a q X κ hν ht hq hX hκ

theorem log_exists_lem_36 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) (c : ℕ) (hc : 1 ≤ c) : ∃ c' : ℕ, c ≤ c' ∧
    ∀ (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) (prop_fld_1632 : CoreArithmeticNs3364) (T' : ℝ) (n' : ℕ) (B : ℝ),
      w.ArtinGaloisNs718 prop_fld_1632.ω ⌊prop_fld_1632.lo⌋₊ (prop_fld_1632.T ^ c')⁻¹ → prop_fld_1632.Y ≤ 2 * prop_fld_1632.lo → prop_fld_1632.lo = (⌊prop_fld_1632.lo⌋₊ : ℝ) →
      100 ≤ T' → w.artinGaloisDef_1328 ^ 10 ≤ T' → T' ^ c' ≤ prop_fld_1632.T → 1 ≤ n' → (n' : ℝ) * Real.log prop_fld_1632.Y ≤ T' →
      1 ≤ B → B ^ c' ≤ prop_fld_1632.lo → (B * T') ^ c' ≤ prop_fld_1632.ω.Λ →
      ∃ (c'' : ℕ) (sc : CoreArithmeticNs3364), c'' ≤ c' ∧ sc.ω = prop_fld_1632.ω ∧ sc.lo = prop_fld_1632.lo ∧ sc.Y = prop_fld_1632.Y ∧ sc.n = n' ∧
        sc.T = T' ∧ sc.e = (T' ^ c)⁻¹ ∧ sc.τ = (T' ^ c'')⁻¹ ∧ sc.G = B * T' ^ c'' ∧
        Nonempty (ArtinGaloisNs36 w sc c B) := by
  obtain ⟨cH, h_le_hyp_11060⟩ := hH (c + 10)
  refine ⟨21 * ((2 * cH + 5 * c + 50) + c), by omega, ?_⟩
  intro w prop_fld_1632 T' n' B h_step_hyp_14172 hY hlo hT prop_fld_2202 h_step_hyp_26376 hn h_le_hyp_15186 hB h_le_hyp_8376 hΛ
  have val_fld_5822 : (1 : ℝ) ≤ T' := by linarith
  have val_fld_2864 : (0 : ℝ) < T' := by linarith
  obtain ⟨hs1, det_eq_lem_132, h_le_hyp_13608, h_le_hyp_1842, -⟩ := CoreArithmeticNs1274.core_arithmetic_le_lem_4320 (c'' := 2 * cH + 5 * c + 50) hT hB hc le_rfl
    le_rfl hΛ
  let sc : CoreArithmeticNs3364 := ⟨prop_fld_1632.ω, n', T', (T' ^ c)⁻¹, (T' ^ (2 * cH + 5 * c + 50))⁻¹, B * T' ^ (2 * cH + 5 * c + 50),
    prop_fld_1632.lo, prop_fld_1632.Y, prop_fld_1632.computable_exists_lem_38, hn, h_le_hyp_15186, hT, h_le_hyp_1842, inv_pos.2 (pow_pos val_fld_2864 _), hs1, inv_pos.2 (pow_pos val_fld_2864 _),
    det_eq_lem_132, h_le_hyp_13608⟩
  have h_step_hyp_16896 : 1 ≤ 21 * ((2 * cH + 5 * c + 50) + c) := by omega
  have h_le_hyp_13476 : cH ≤ 21 * ((2 * cH + 5 * c + 50) + c) := by omega
  have h_sum_hyp_338 : T' ^ cH ≤ prop_fld_1632.T ^ (21 * ((2 * cH + 5 * c + 50) + c)) := by
    have h1 : T' ^ cH ≤ T' ^ (21 * ((2 * cH + 5 * c + 50) + c)) := pow_le_pow_right₀ val_fld_5822 h_le_hyp_13476
    have h2 : (1 : ℝ) ≤ prop_fld_1632.T := (one_le_pow₀ val_fld_5822).trans h_step_hyp_26376
    exact (h1.trans h_step_hyp_26376).trans (le_self_pow₀ h2 (by omega))
  have S : ArtinGaloisNs1532.ConvexMeasureNs30 w sc c cH (2 * cH + 5 * c + 50) (21 * ((2 * cH + 5 * c + 50) + c)) B :=
    { hc := hc, artin_galois_le_lem_1846 := hT, artin_galois_le_lem_1856 := prop_fld_2202
      thin := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs718.mono w (inv_anti₀ (pow_pos val_fld_2864 _) h_sum_hyp_338) h_step_hyp_14172
      prop_fld_1294 := hlo, artin_galois_le_lem_1012 := hY, prop_fld_584 := hB, prop_fld_1188 := h_le_hyp_8376, prop_fld_2106 := hΛ, polynomial_rings_iff_lem_178 := rfl, τ_eq := rfl, sum_eq_lem_1440 := rfl
      prop_fld_290 := le_rfl, hc' := le_rfl }
  exact ⟨2 * cH + 5 * c + 50, sc, by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨artinGaloisDef_704 h_le_hyp_11060 S⟩⟩

end ArtinDedekindLSeries.ArtinGaloisNs36
