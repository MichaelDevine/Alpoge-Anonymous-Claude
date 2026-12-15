module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.ArtinGalois.ArtinGaloisNs2588ConvexMeasureExists
public import Proofs.CoreArithmetic.CoreArithmeticNs3094CoreArithmeticLog
public import Proofs.ArtinGalois.QuantitativeConvexMeasureLePart6
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogAbsLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

theorem artin_galois_le_of_card_lem {prop_fld_1632 : CoreArithmeticNs3364} (hω : prop_fld_1632.ω = sc.ω) (hlo : prop_fld_1632.lo = sc.lo) (hY : prop_fld_1632.Y = sc.Y) {m q : ℕ}
    [NeZero q] (hm : prop_fld_1632.n ≤ m) (he : prop_fld_1632.e ≤ sc.e / sc.T ^ 2)
    (hd : (Fintype.card w.D : ℝ) ≤ prop_fld_1632.τ * sc.lo) {a : ConvexMeasureNs884 L}
    (J : w.PolynomialRingsNs1196 prop_fld_1632 q a) (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    dist (w.mvpoly_poly_matrix_eq_lem_62 J X) (R.matrix_linear_exists_lem_470 a q X) ≤ sc.e * sc.T ^ 2 := by
  classical
  have h_le_hyp_3136 := ArtinGaloisNs2588.artin_galois_le_lem_28 ha
  obtain ⟨g, h_step_hyp_6722, -, -⟩ := ha.2.2
  have h_lt_hyp_1864 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := h_step_hyp_6722.2.2.2
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have hc1 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hdc
  have h_card_hyp_30 : w.artinGaloisDef_1328 ≤ sc.T := (le_self_pow₀ hc1 (by norm_num)).trans h_lt_hyp_1864
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have hep := sc.polynomial_rings_lt_lem_40
  have h_ideal_eq_hyp_18 := sc.tot_deg_le_lem_36
  have he0 := prop_fld_1632.polynomial_rings_lt_lem_40
  have val_fld_2864 := prop_fld_1632.artin_galois_le_lem_1846
  have h_le_hyp_10898 := prop_fld_1632.polynomial_rings_le_lem_1844
  have h_eq_hyp_812 := prop_fld_1632.tot_deg_le_lem_36
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := h_ideal_eq_hyp_18.trans (by rw [div_le_one h_lt_hyp_1728]; linarith)
  have h_eq_hyp_7504 : prop_fld_1632.e ≤ 1 := h_eq_hyp_812.trans (by rw [div_le_one (by linarith)]; linarith)
  have prop_fld_972 : ∀ τ : L ≃ₐ[ℚ] L, ∃ ζ : w.ArtinGaloisNs814 sc.ω τ q prop_fld_1632.n (a τ) prop_fld_1632.G prop_fld_1632.G prop_fld_1632.e prop_fld_1632.τ prop_fld_1632.e,
      ζ.Y = (J τ).Y := by
    intro τ
    rw [← hω]
    exact ⟨(J τ).toArtinGaloisNs814, rfl⟩
  choose ζ hζ using prop_fld_972
  have matrix_linear_exists_lem_288 : w.mvpoly_poly_matrix_eq_lem_62 J X = core_arithmetic_prop_lem_1546 Finset.univ fun τ => (ζ τ).Y X := by
    simp only [AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.mvpoly_poly_matrix_eq_lem_62, hζ]
  rw [matrix_linear_exists_lem_288]
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : ℝ, M = max (prop_fld_1632.G / prop_fld_1632.e) (sc.G / sc.e) := ⟨_, rfl⟩
  have h_step_hyp_8892 : prop_fld_1632.G / prop_fld_1632.e ≤ M := h_step_hyp_22732 ▸ le_max_left _ _
  have hM₁ : sc.G / sc.e ≤ M := h_step_hyp_22732 ▸ le_max_right _ _
  have h_le_hyp_5864 : prop_fld_1632.G ≤ prop_fld_1632.G / prop_fld_1632.e := le_div_self (by linarith) he0 h_eq_hyp_7504
  have h_step_hyp_26470 : sc.G ≤ sc.G / sc.e := le_div_self (by linarith) hep he1
  have h_le_hyp_408 : 100 ≤ M := by linarith
  have hΛ : M ^ 20 ≤ sc.ω.Λ := by
    rcases le_total (prop_fld_1632.G / prop_fld_1632.e) (sc.G / sc.e) with h | h
    · rw [h_step_hyp_22732, max_eq_right h]; exact sc.prop_fld_1558
    · rw [h_step_hyp_22732, max_eq_left h, ← hω]; exact prop_fld_1632.prop_fld_1558
  have h_le_hyp_12548 : 1 ≤ prop_fld_1632.e * M ^ 3 := by
    have h1 : 1 ≤ M := by linarith
    have h2 : M ≤ M ^ 3 := le_self_pow₀ h1 (by norm_num)
    have h3 : prop_fld_1632.e * (prop_fld_1632.G / prop_fld_1632.e) = prop_fld_1632.G := by field_simp
    have h4 : prop_fld_1632.e * M ≤ prop_fld_1632.e * M ^ 3 := mul_le_mul_of_nonneg_left h2 he0.le
    have h5 : prop_fld_1632.e * (prop_fld_1632.G / prop_fld_1632.e) ≤ prop_fld_1632.e * M := mul_le_mul_of_nonneg_left h_step_hyp_8892 he0.le
    linarith
  have h_mem_hyp_2276 : 1 ≤ sc.e * M := by
    have h5 : sc.e * (sc.G / sc.e) ≤ sc.e * M := mul_le_mul_of_nonneg_left hM₁ hep.le
    have h3 : sc.e * (sc.G / sc.e) = sc.G := by field_simp
    linarith
  have hcM : w.artinGaloisDef_1328 ≤ M := by linarith
  have h_le_hyp_8548 : prop_fld_1632.G ≤ M := by linarith
  have h_finrank_le_hyp_18 : sc.G ≤ M := by linarith
  obtain ⟨h_step_hyp_27026, h_step_hyp_48482⟩ := CoreArithmeticNs3094.core_arithmetic_prop_of_log_lem_12 (submoduleAbsDef_18 := prop_fld_1632.G) (matrixDetMatrixDef_18 := prop_fld_1632.G) (e₁ := prop_fld_1632.e) (e := sc.e) (G := sc.G)
    core_arithmetic_eq_lem_3242 hdc hcM (by linarith) h_le_hyp_8548 (by linarith) h_le_hyp_8548 he0 h_eq_hyp_7504 h_le_hyp_12548 hep he1 h_mem_hyp_2276 (by linarith) h_finrank_le_hyp_18 h_le_hyp_408 hΛ
    rfl rfl rfl
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans h_card_hyp_30
  have hde : (Fintype.card w.D : ℝ) * prop_fld_1632.e ≤ sc.e / sc.T := by
    calc (Fintype.card w.D : ℝ) * prop_fld_1632.e ≤ sc.T * (sc.e / sc.T ^ 2) := mul_le_mul h_step_hyp_60940 he he0.le h_lt_hyp_1728.le
      _ = sc.e / sc.T := by field_simp
  have h_le_hyp_1250 : sc.e / sc.T ≤ sc.e / 100 := div_le_div_of_nonneg_left hep.le (by norm_num) hT
  have hε : (Fintype.card w.D : ℝ) * prop_fld_1632.e ≤ 1 / 20 := by linarith
  have hτ : (Fintype.card w.D : ℝ) / sc.lo ≤ prop_fld_1632.τ := by
    rw [div_le_iff₀ (by linarith)]; exact hd
  have h_norm_lt_hyp_26 := ArtinGaloisNs2588.artin_galois_prop_lem_2242 R hc ha hq hm hX (fun τ => (ζ τ).Y X)
    (fun τ => ((ζ τ).coreArithmeticDef_824 X hX).integrable_integral_eq_of_tendsto_lem) (fun τ => (ζ τ).approx X hX) (fun τ => (ζ τ).names X hX)
    (fun τ => (J τ).convex_measure_eq_lem_2594) (by linarith) (by linarith) he0 h_eq_hyp_7504 he0.le he0.le hε hτ rfl rfl rfl h_step_hyp_27026 h_step_hyp_48482
  have val_fld_6406 : (14 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have h_le_hyp_7346 := mul_le_mul_of_nonneg_left val_fld_6406 hep.le
  linarith

theorem artin_galois_prop_of_card_zmod_lem {m q n : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q)
    (hn : n ≤ m) {submoduleAbsDef_18 matrixDetMatrixDef_18 e₁ τ₁ ε₁ : ℝ} (J : ∀ τ : L ≃ₐ[ℚ] L, w.ArtinGaloisNs814 sc.ω τ q n (a τ) submoduleAbsDef_18 matrixDetMatrixDef_18 e₁ τ₁ ε₁)
    (hst : ∀ τ, ConvexMeasureNs1910 n (a τ)) (he₁ : e₁ ≤ 1)
    (hR : submoduleAbsDef_18 ≤ sc.G) (h_step_hyp_18248 : matrixDetMatrixDef_18 ≤ sc.G) (hε : ε₁ ≤ 1 / (20 * Fintype.card w.D)) {X : towerBound → convexMeasureDef_696 w.D q}
    (hX : MatrixLinearNs1134 X)
    (h_eq_hyp_4374 : ∀ P ∈ sc.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : towerBound → ZMod ((P : ℕ) ^ n), w.ConvexMeasureNs1418 P n τ₁ E (w.artinGaloisDef_1058 τ X)) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ fun τ => (J τ).Y X) (R.matrix_linear_exists_lem_470 a q X) ≤
      Fintype.card w.D * (1000 * e₁ + 1000 * coreArithmeticDef_620 (2 * τ₁) sc.T) + sc.e * sc.T ^ 2 := by
  classical
  have h_le_hyp_3136 := ArtinGaloisNs2588.artin_galois_le_lem_28 ha
  have h_step_hyp_3828 := ArtinGaloisNs2588.card_le_lem_236 hc ha
  obtain ⟨g, h_step_hyp_6722, -, h_mem_hyp_1824⟩ := ha.2.2
  have h_lt_hyp_1864 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := h_step_hyp_6722.2.2.2
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := by linarith
  have h_mem_hyp_4368 : (Fintype.card w.D : ℝ) ≠ 0 := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have hc1 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hdc
  have h_card_hyp_30 : w.artinGaloisDef_1328 ≤ sc.T := (le_self_pow₀ hc1 (by norm_num)).trans h_lt_hyp_1864
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have hep := sc.polynomial_rings_lt_lem_40
  have h_ideal_eq_hyp_18 := sc.tot_deg_le_lem_36
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := h_ideal_eq_hyp_18.trans (by rw [div_le_one h_lt_hyp_1728]; linarith)
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans h_card_hyp_30
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num : ∑ P ∈ sc.ω.S, sc.ω.w P ≠ 0)
  have h_le_hyp_8702 : 0 ≤ τ₁ := by
    obtain ⟨E, hE⟩ := h_eq_hyp_4374 P₀ hP₀ 1
    exact le_trans (by exact MeasureTheory.measureReal_nonneg) hE.2
  have he0 : 0 ≤ e₁ := by
    by_contra h
    push_neg at h
    obtain ⟨y, -, hy⟩ := (J 1).approx X hX
    linarith [dist_nonneg (x := y) (y := (J 1).Y X)]
  have val_fld_5644 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_le_hyp_3254 : 0 < sc.e / sc.T ^ 3 := by positivity
  have h_le_hyp_2394 : sc.e / sc.T ^ 3 ≤ sc.e / sc.T := div_le_div_of_nonneg_left hep.le h_lt_hyp_1728 val_fld_5644
  have h_le_hyp_8282 : sc.e / sc.T ≤ 1 / 100 := by
    rw [div_le_iff₀ h_lt_hyp_1728]; linarith only [he1, hT]
  obtain ⟨eA, h_step_hyp_19948⟩ : ∃ eA : ℝ, eA = max e₁ (sc.e / sc.T ^ 3) := ⟨_, rfl⟩
  have h_le_hyp_5910 : 0 < eA := h_step_hyp_19948 ▸ lt_max_of_lt_right h_le_hyp_3254
  have h_le_hyp_10732 : eA ≤ 1 := h_step_hyp_19948 ▸ max_le he₁ (by linarith)
  have h_le_hyp_8180 : e₁ ≤ eA := h_step_hyp_19948 ▸ le_max_left _ _
  have h_le_hyp_8482 : sc.e / sc.T ^ 3 ≤ eA := h_step_hyp_19948 ▸ le_max_right _ _
  have h_le_hyp_15462 : eA ≤ e₁ + sc.e / sc.T ^ 3 := h_step_hyp_19948 ▸ max_le (by linarith) (by linarith)
  have h_lt_hyp_1990 : (Fintype.card w.D : ℝ) * max ε₁ 0 ≤ 1 / 20 := by
    rcases le_total ε₁ 0 with h | h
    · rw [max_eq_right h]; norm_num
    · rw [max_eq_left h]
      have h2 := mul_le_mul_of_nonneg_left hε core_arithmetic_exists_lem_828
      have h3 : (Fintype.card w.D : ℝ) * (1 / (20 * Fintype.card w.D)) = 1 / 20 := by
        field_simp
      linarith
  have hu0 : 0 ≤ sc.e / sc.T := by positivity
  have h_lt_hyp_562 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ hu0 h_le_hyp_8282 4
  have hu2 : (sc.e / sc.T) ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hu0 h_le_hyp_8282 2
  have h_step_hyp_30140 : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * (sc.e / sc.T) ^ 4 → coreArithmeticDef_620 x sc.T ≤ 3 * (sc.e / sc.T) := by
    intro x hx0 hx
    refine AnalyticZeroFree.core_arithmetic_le_lem_862 hx0 hu0 (by linarith) hx
      (AnalyticZeroFree.core_arithmetic_le_lem_614 hx0 h_lt_hyp_1728.le ?_)
    have key : (sc.e / sc.T) ^ 4 * sc.T ^ 2 = (sc.e / sc.T) ^ 2 * sc.e ^ 2 := by
      field_simp
    have matrix_linear_eq_lem_6442 : sc.e ^ 2 ≤ 1 := pow_le_one₀ hep.le he1
    have h1 := mul_le_mul_of_nonneg_right hx (sq_nonneg sc.T)
    calc x * sc.T ^ 2 ≤ 2 * (sc.e / sc.T) ^ 4 * sc.T ^ 2 := h1
      _ = 2 * ((sc.e / sc.T) ^ 2 * sc.e ^ 2) := by rw [mul_assoc, key]
      _ ≤ 2 * ((1 / 100) ^ 2 * 1) := by gcongr
      _ ≤ 1 := by norm_num
  have h_le_hyp_15048 : 0 < sc.lo := by linarith
  obtain ⟨τ', coreArithmeticDef_782, hτ', h_step_hyp_5344, heN, hnm⟩ : ∃ τ' coreArithmeticDef_782 : ℝ, (Fintype.card w.D : ℝ) / sc.lo ≤ τ' ∧ 0 ≤ coreArithmeticDef_782 ∧
      coreArithmeticDef_782 ≤ eA + 12 * (sc.e / sc.T) ∧
      ∀ τ, w.WittSubspaceNs1054 sc.ω n (a τ) τ X ((J τ).Y X) coreArithmeticDef_782 τ' (max ε₁ 0) := by
    rcases le_or_gt ((Fintype.card w.D : ℝ) / sc.lo) τ₁ with hA | hB
    · have hnA : ∀ τ, w.WittSubspaceNs1054 sc.ω n (a τ) τ X ((J τ).Y X) eA τ₁ (max ε₁ 0) := fun τ =>
        AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.WittSubspaceNs1054.mono w ((J τ).names X hX) h_le_hyp_8180 le_rfl (le_max_left _ _)
      exact ⟨τ₁, eA, hA, h_le_hyp_5910.le, by linarith, hnA⟩
    · have h_step_hyp_31108 : 0 ≤ (Fintype.card w.D : ℝ) / sc.lo := by positivity
      have h_le_hyp_3706 := sc.prop_fld_2020
      have hx0 : 0 ≤ τ₁ + (Fintype.card w.D : ℝ) / sc.lo :=    by linarith
      have hx : τ₁ + (Fintype.card w.D : ℝ) / sc.lo ≤ 2 * (sc.e / sc.T) ^ 4 := by linarith
      have hf := h_step_hyp_30140 _ hx0 hx
      have core_arithmetic_eq_zero_lem_46 : 0 ≤ coreArithmeticDef_620 (τ₁ + (Fintype.card w.D : ℝ) / sc.lo) sc.T := by unfold coreArithmeticDef_620; positivity
      have hs : τ₁ + (Fintype.card w.D : ℝ) / sc.lo ≤ 1 / 2    := by linarith
      have h_eq_hyp_5220 : ∀ P ∈ sc.ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := by
        intro P hP
        have h_step_hyp_49020 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
        have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
        have hl := Real.log_le_log (by linarith) h_step_hyp_49020
        have h_ne_zero_hyp_608 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
        have hnn : (n : ℝ) ≤ sc.n := by exact_mod_cast hn.trans ha.2.1
        have hnl := sc.log_le_fld_60
        linarith only [mul_le_mul_of_nonneg_right hnn h_ne_zero_hyp_608,
          mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) sc.n), hnl]
      refine ⟨(Fintype.card w.D : ℝ) / sc.lo,
        eA + 4 * coreArithmeticDef_620 (τ₁ + (Fintype.card w.D : ℝ) / sc.lo) sc.T, le_rfl, by positivity,
        by linarith only [hf],
        fun τ => ?_⟩
      have hW := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.WittSubspaceNs1054.convex_measure_le_lem_586 w (hst τ) (h_mem_hyp_1824 τ).2.2 ((J τ).names X hX) (fun P hP => h_eq_hyp_4374 P hP τ) h_eq_hyp_5220 hs
      exact AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.WittSubspaceNs1054.mono w hW (by linarith) le_rfl (le_max_left _ _)
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : ℝ, M = sc.G / sc.e := ⟨_, rfl⟩
  have h_step_hyp_26470 : sc.G ≤ M := h_step_hyp_22732 ▸ le_div_self (by linarith) hep he1
  have h_le_hyp_408 : 100 ≤ M := by linarith
  have hΛ : M ^ 20 ≤ sc.ω.Λ := h_step_hyp_22732 ▸ sc.prop_fld_1558
  have h_mem_hyp_2276 : 1 ≤ sc.e * M := by
    have h3 : sc.e * (sc.G / sc.e) = sc.G := by field_simp
    rw [h_step_hyp_22732, h3]; exact val_fld_2938
  have h_le_hyp_5620 : 1 ≤ eA * M ^ 3 := by
    have h_step_hyp_29554 : sc.T / sc.e ≤ M := h_step_hyp_22732 ▸ div_le_div_of_nonneg_right h_step_hyp_47444 hep.le
    have h1 : (sc.T / sc.e) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) h_step_hyp_29554 3
    have h2 : sc.e / sc.T ^ 3 * (sc.T / sc.e) ^ 3 = 1 / sc.e ^ 2 := by
      field_simp
    have h3 : 1 ≤ 1 / sc.e ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := pow_le_one₀ (n := 2) hep.le he1
      linarith only [this]
    calc (1 : ℝ) ≤ sc.e / sc.T ^ 3 * (sc.T / sc.e) ^ 3 := by rw [h2]; exact h3
      _ ≤ sc.e / sc.T ^ 3 * M ^ 3 := mul_le_mul_of_nonneg_left h1 h_le_hyp_3254.le
      _ ≤ eA * M ^ 3 := mul_le_mul_of_nonneg_right h_le_hyp_8482 (by positivity)
  have hcM : w.artinGaloisDef_1328 ≤ M := by linarith
  obtain ⟨h_step_hyp_27026, h_step_hyp_48482⟩ := CoreArithmeticNs3094.core_arithmetic_prop_of_log_lem_12 (submoduleAbsDef_18 := sc.G) (matrixDetMatrixDef_18 := sc.G) (e₁ := eA) (e := sc.e) (G := sc.G)
    core_arithmetic_eq_lem_3242 hdc hcM val_fld_2938 h_step_hyp_26470 (by linarith) h_step_hyp_26470 h_le_hyp_5910 h_le_hyp_10732 h_le_hyp_5620 hep he1 h_mem_hyp_2276 (by linarith) h_step_hyp_26470 h_le_hyp_408 hΛ
    rfl rfl rfl
  have h_norm_lt_hyp_26 := ArtinGaloisNs2588.artin_galois_prop_lem_2242 R hc ha hq hn hX (fun τ => (J τ).Y X)
    (fun τ => ((J τ).coreArithmeticDef_824 X hX).integrable_integral_eq_of_tendsto_lem) (fun τ => AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs14.mono w ((J τ).approx X hX) hR h_step_hyp_18248 h_le_hyp_8180) hnm
    hst val_fld_2938 (by linarith) h_le_hyp_5910 h_le_hyp_10732 h_step_hyp_5344 (le_max_right _ _) h_lt_hyp_1990 hτ' rfl rfl rfl h_step_hyp_27026 h_step_hyp_48482
  have h1 : (Fintype.card w.D : ℝ) * eA ≤ (Fintype.card w.D : ℝ) * e₁ +
      (Fintype.card w.D : ℝ) * (sc.e / sc.T ^ 3) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_le_hyp_15462 core_arithmetic_exists_lem_828
  have h2 : (Fintype.card w.D : ℝ) * coreArithmeticDef_782 ≤ (Fintype.card w.D : ℝ) * eA +
      12 * ((Fintype.card w.D : ℝ) * (sc.e / sc.T)) := by
    have := mul_le_mul_of_nonneg_left heN core_arithmetic_exists_lem_828
    linarith
  have h_card_le_hyp_82 : (Fintype.card w.D : ℝ) * (sc.e / sc.T) ≤ sc.e := by
    calc (Fintype.card w.D : ℝ) * (sc.e / sc.T) ≤ sc.T * (sc.e / sc.T) :=
          mul_le_mul_of_nonneg_right h_step_hyp_60940 hu0
      _ = sc.e := by field_simp
  have h_card_le_hyp_216 : (Fintype.card w.D : ℝ) * (sc.e / sc.T ^ 3) ≤ sc.e :=
    (mul_le_mul_of_nonneg_left h_le_hyp_2394 core_arithmetic_exists_lem_828).trans h_card_le_hyp_82
  have matrix_eq_lem_224 : 0 ≤ (Fintype.card w.D : ℝ) * (1000 * coreArithmeticDef_620 (2 * τ₁) sc.T) := by
    unfold coreArithmeticDef_620; positivity
  have h_tot_deg_le_hyp_92 : 0 ≤ (Fintype.card w.D : ℝ) * e₁ := mul_nonneg core_arithmetic_exists_lem_828 he0
  have val_fld_6406 : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith only [hT]
  have h_le_hyp_7346 := mul_le_mul_of_nonneg_left val_fld_6406 hep.le
  have matrix_linear_eq_lem_5150 : (Fintype.card w.D : ℝ) * (1000 * e₁ + 1000 * coreArithmeticDef_620 (2 * τ₁) sc.T) =
      1000 * ((Fintype.card w.D : ℝ) * e₁) + (Fintype.card w.D : ℝ) * (1000 * coreArithmeticDef_620 (2 * τ₁) sc.T) := by
    ring
  rw [matrix_linear_eq_lem_5150]
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs36
