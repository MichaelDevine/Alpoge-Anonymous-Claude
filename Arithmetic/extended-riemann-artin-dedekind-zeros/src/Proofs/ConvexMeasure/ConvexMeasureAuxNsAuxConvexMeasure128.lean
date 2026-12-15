module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ConvexMeasureNs976ConvexMeasureLog
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure578
public import Proofs.ConvexMeasure.ConvexMeasureNs1508Log12
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs128CardEq632
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.CoreArithmetic.MatrixLinearNs370AbsSumMem
public import Proofs.ConvexMeasure.ConvexMeasureNs406CardEqLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureAuxNs

open ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ConvexMeasureNs406

section Aux

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private theorem convex_measure_prop_lem_128 {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} {R R' o o' : ℝ} (h : WittSubspaceNs982 y R o)
    (hy : ∀ X, y.Y X = y'.Y X) (hR : R ≤ R') (ho : o ≤ o') : WittSubspaceNs982 y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, by rw [← hy X]; exact hd.trans ho⟩

private theorem convex_measure_eq_of_log_card_lem_6 {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (st α)) (hζ : ∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) {S K : ℝ}
    (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ sc.ω.Λ) (hK0 : 0 ≤ K)
    (hRS : (Fintype.card σ : ℝ) * (sc.G + 1) ≤ S) (hBS : (Fintype.card σ : ℝ) * (sc.G + K) ≤ S)
    (hK : 10 ^ 4 * ((Fintype.card σ : ℝ) * (sc.G + 1) + 1) * Real.log S ≤ K) :
    WittSubspaceNs42 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (Fintype.card σ * (sc.G + 1))
      (Fintype.card σ * (sc.G + K)) (Fintype.card σ * ((1 / sc.T) + 1 / S)) := by
  intro X hX
  have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 fun o => X o α := AnalyticZeroFree.convex_measure_prop_of_zmod_lem_206 (X := fun α o => X o α) hX
  have hS0 : 0 < S := by linarith
  have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]
  have he0 : 0 ≤ (1 / sc.T) := by have := sc.artin_galois_le_lem_1846; positivity
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hinv : ∀ n : ℝ, 0 ≤ n → n / S ≤ n := fun n hn => div_le_self hn (by linarith)
  let N := Fintype.card σ
  let rel : w.A.M.F → ℕ → Prop := fun x n => (n = 0 → x = 0) ∧ (1 ≤ n → n ≤ N →
    w.ConvexMeasureNs14 x (n * sc.G + ((n : ℝ) - 1) / S) (n * sc.G + ((n : ℝ) - 1) * K) (n * (1 / sc.T) + ((n : ℝ) - 1) / S))
  have hbase : rel 0 0 := ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
  have core_arithmetic_exists_lem_630 : ∀ (x : w.A.M.F) (a : ℕ) (y : w.A.M.F) (b : ℕ), rel x a → rel y b → rel (box x y) (a + b) := by
    intro x a y b hx hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    refine ⟨fun hab => ?_, fun h1 hN => ?_⟩
    · rw [hx0 (by omega), hy0 (by omega), convex_measure_eq_lem_2438]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [hx0 rfl, convex_measure_eq_lem_2438]
      simpa using hy1 (by omega) (by omega)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rw [hy0 rfl, convex_measure_eq_lem_2852]
      simpa using hx1 ha (by omega)
    have hxa := hx1 ha (by omega)
    have hyb := hy1 hb (by omega)
    have polynomial_rings_lt_lem_106 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have h_le_hyp_1392 : (a : ℝ) + b ≤ N := by exact_mod_cast hN
    have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hra := hinv ((a : ℝ) - 1) (by linarith)
    have core_arithmetic_eq_lem_22782 := hinv ((b : ℝ) - 1) (by linarith)
    have h_le_hyp_14128 : 0 ≤ ((a : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have h_le_hyp_12962 : 0 ≤ ((b : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have h_eq_hyp_5188 : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S ≤ S := by nlinarith
    have hRb : (b : ℝ) * sc.G + ((b : ℝ) - 1) / S ≤ S := by nlinarith
    have h_step_hyp_42998 : (a : ℝ) * sc.G + ((a : ℝ) - 1) * K ≤ S := by nlinarith
    have h_step_hyp_18248 : (b : ℝ) * sc.G + ((b : ℝ) - 1) * K ≤ S := by nlinarith
    have hA := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508.log_prop_lem_12 (w := w) sc.ω hS h_eq_hyp_5188 hRb h_step_hyp_42998 h_step_hyp_18248 hΛ hxa hyb
    refine AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ hA (le_of_eq ?_) ?_ (le_of_eq ?_)
    · push_cast; ring
    · have hsum : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1 ≤
          (N : ℝ) * (sc.G + 1) + 1 := by nlinarith
      have h_subset_hyp_216 : 10 ^ 4 * ((a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1) *
          Real.log S ≤ K := le_trans (by gcongr) hK
      push_cast
      nlinarith
    · push_cast; ring
  have hrel := sum_mem_lem_336 (r := rel) hbase core_arithmetic_exists_lem_630 (s := Finset.univ) (u := fun α => (ζ α).Y fun o => X o α)
    (c := fun _ => 1) (fun α _ => ⟨by simp, fun _ _ => by
      have := (hζ α).approx _ (h_step_hyp_7040 α)
      simpa using this⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrel
  show w.ConvexMeasureNs14 (core_arithmetic_prop_lem_1546 Finset.univ fun α => (ζ α).Y fun o => X o α) _ _ _
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hrel.1 hN]
    have hN' : (Fintype.card σ : ℝ) = 0 := by exact_mod_cast hN
    rw [hN']
    exact ⟨0, by simpa using IsRat.mvpoly_poly_eq_lem_20 w.witt_subspace_eq_of_mvpoly_poly_lem_350, by simp⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hr := hinv ((N : ℝ) - 1) (by linarith)
    refine AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ (hrel.2 hN le_rfl) ?_ ?_ ?_
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) / S ≤ N * (sc.G + 1)
      nlinarith
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) * K ≤ N * (sc.G + K)
      nlinarith
    · show (N : ℝ) * (1 / sc.T) + ((N : ℝ) - 1) / S ≤ N * ((1 / sc.T) + 1 / S)
      have : ((N : ℝ) - 1) / S ≤ N * (1 / S) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hS0.le
      linarith


end Aux

private theorem convex_measure_le_lem_2568 {sc : CoreArithmeticNs3364} {M : ℝ} (h_le_hyp_1528 : (10 : ℝ) ^ 9 ≤ sc.T) (val_fld_4290 : 10 ^ 6 * sc.T ^ 3 ≤ sc.G)
    (h_step_hyp_47444 : sc.T ≤ sc.G) (h_det_hyp_42 : M ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_hyp_29554 : M ≤ sc.T) :
    M * (1 / sc.T + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2) ≤ 4 * ConvexMeasureNs1482.tendstoDef sc 5 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_1528
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  obtain ⟨h_step_hyp_7332, -⟩ := convex_measure_le_lem_3708 (M := M) (e := 0) h_le_hyp_1528 val_fld_4290 h_step_hyp_47444 h_step_hyp_29554 le_rfl (by positivity)
  have h_eq_hyp_154 : 1 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_7104 : M * (1 / sc.T) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    have h1 : M * (1 / sc.T) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← one_div]
      exact mul_le_mul_of_nonneg_right h_det_hyp_42 (by positivity)
    have h2 : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ) = sc.T ^ ((1 / 1000 : ℝ) + -1) :=
      (Real.rpow_add val_fld_2864 _ _).symm
    have h3 : sc.T ^ ((1 / 1000 : ℝ) + -1) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
      unfold ConvexMeasureNs1482.tendstoDef
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    linarith only [h1, h2, h3]
  have e : M * (1 / sc.T + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2) =
      M * (1 / sc.T) + (M * (0 + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2)) := by ring
  rw [e]
  linarith only [h_le_hyp_7104, h_step_hyp_7332, h_eq_hyp_154]

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_log_lem_70 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q q₁ artinGaloisDef_686 : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero q₁]
    [NeZero artinGaloisDef_686] {R₀ : ℕ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    Real.log MatrixLinearNs900 ≤ US → Real.log q₁ ≤ US → convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 + 2 ≤ R₀ →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
    ∀ ζ : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc q₁ ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), (∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x)) →
    ∀ i : Fin 3,
      WittSubspaceNs982 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))
              (R₀ / (Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) : ℝ)) (4 * ConvexMeasureNs1482.tendstoDef sc 5) ∧
        WittSubspaceNs982 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) artinGaloisDef_686 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988))
          (R₀ / (Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) : ℝ)) (4 * ConvexMeasureNs1482.tendstoDef sc 5) := by
  refine ⟨4000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q q₁ artinGaloisDef_686 _ _ _ _ R₀ hN hR h_step_hyp_25724 hl₁ hR₁ J ζ hζ
  have hE := hR.env
  have h_lt_hyp_894 : 0 < convexMeasureDef_276 β r := by
    have := hN.prop_fld_2116
    unfold convexMeasureDef_276
    omega
  set t : ℝ≥0 := Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) with h_step_hyp_29808
  obtain ⟨h_le_hyp_1528, h_le_hyp_8220, h_eq_hyp_1070, val_fld_4290⟩ := core_arithmetic_le_lem_4320 hE.polynomial_rings_exists_lem_300.1 hE.polynomial_rings_le_lem_1844 hE.prop_fld_2206
  obtain ⟨hu0, h_coeff_hyp_12, h_step_hyp_4510, h_step_hyp_24928⟩ := convex_measure_le_lem_294 hE.polynomial_rings_exists_lem_300.1
  set u : ℝ := sc.T ^ (1 / 1000 : ℝ) with hu
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_1528
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := val_fld_5822.trans h_step_hyp_47444
  have h_ne_zero_hyp_1506 : (0 : ℝ) < sc.G := lt_of_lt_of_le one_pos val_fld_2938
  have h_le_hyp_8352 : sc.T ≤ sc.G ^ 2 := h_step_hyp_47444.trans (le_self_pow₀ val_fld_2938 (by norm_num))
  set M : ℝ := (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) with h_step_hyp_22732
  have h_det_hyp_42 : M ≤ u := hE.prop_fld_500
  have h_step_hyp_29554 : M ≤ sc.T := h_det_hyp_42.trans h_step_hyp_4510
  have h_le_hyp_13140 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h_log_le_hyp_576 : Real.log MatrixLinearNs900 ≤ u := h_step_hyp_25724.trans hR.prop_fld_1702
  have h_log_hyp_104 : ∀ {L : ℝ}, L ≤ u → M * L ≤ u * u := fun hL =>
    (mul_le_mul_of_nonneg_left hL h_le_hyp_13140).trans (mul_le_mul_of_nonneg_right h_det_hyp_42 hu0)
  have h_le_hyp_11408 : u * u ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul h_step_hyp_4510 h_step_hyp_4510 hu0 val_fld_2864.le
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ n : ℕ, Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (n : ℝ)) = M * Real.log n := by
    intro n
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hβ := hN.val_fld_5168
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have h_le_hyp_7846 : (r : ℝ) ≤ convexMeasureDef_68 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ convexMeasureDef_68 β r := Nat.le_ceil _
    have h2 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := mul_le_mul_of_nonneg_left hN.prop_fld_1198 hr0
      linarith only [this, hr0]
    linarith only [h1, h2]
  have h_le_hyp_11928 : (20 : ℝ) ≤ Θ := by
    have h1 := hR.prop_fld_358
    have h2 : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith only [hN.prop_fld_1198]
    linarith only [h1, h2]
  have prop_fld_1586 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith only [h_le_hyp_11928]) (by norm_num)) hE.prop_fld_1010
  have h_le_hyp_13792 : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by simp [convexMeasureDef_276]
  have h_le_hyp_4874 : (convexMeasureDef_68 β r : ℝ) + 2 * r ≤ sc.T := by
    have h_eq_hyp_702 : (convexMeasureDef_68 β r : ℝ) ≤ Θ := hR.val_fld_5334
    have h3 := mul_le_mul_of_nonneg_right h_le_hyp_11928 (by linarith only [h_le_hyp_11928] : (0 : ℝ) ≤ Θ)
    have e : Θ * Θ = Θ ^ 2 := by ring
    linarith only [h_eq_hyp_702, h3, e, prop_fld_1586, h_le_hyp_7846, h_le_hyp_11928]
  have h_le_hyp_10326 : (1 : ℝ) ≤ convexMeasureDef_276 β r := by rw [h_le_hyp_13792]; linarith only [h_le_hyp_7846, hr1]
  have h_le_hyp_1860 : (convexMeasureDef_276 β r : ℝ) ≤ sc.T := by rw [h_le_hyp_13792]; exact h_le_hyp_4874
  have h_step_hyp_53030 : 0 < convexMeasureDef_756 h * convexMeasureDef_276 β r := by
    unfold convexMeasureDef_756; have := hN.h_pos; positivity
  have ht : 0 < t := by rw [h_step_hyp_29808]; exact Real.toNNReal_pos.mpr h_step_hyp_53030
  have h_norm_le_hyp_128 : (t : ℝ) = convexMeasureDef_756 h * convexMeasureDef_276 β r := Real.coe_toNNReal _ h_step_hyp_53030.le
  have h_mem_hyp_1858 : sc.T ≤ (t : ℝ) := by
    rw [h_norm_le_hyp_128]
    refine h_eq_hyp_1070.trans ?_
    unfold convexMeasureDef_756
    have := hN.h_pos
    nlinarith only [h_le_hyp_10326, this]
  have h_eq_hyp_154 : 1 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_eq_hyp_2992 : sc.G ^ 2 ≤ R₀ / (t : ℝ) := by
    rw [le_div_iff₀ (by rw [h_norm_le_hyp_128]; exact h_step_hyp_53030), h_norm_le_hyp_128]
    have e : sc.G ^ 2 * (convexMeasureDef_756 h * convexMeasureDef_276 β r) = convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 := by ring
    linarith only [e, hR₁]
  have htT : (1 / t : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := (one_div_le_one_div_of_le val_fld_2864 h_mem_hyp_1858).trans h_eq_hyp_154
  have h_log_le_hyp_990 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506).trans (by linarith only)
  have h_step_hyp_24114 : sc.T / (1 / sc.G ^ 2) = sc.T * sc.G ^ 2 := by field_simp
  have h_eq_hyp_4060 : Real.log (sc.T / (1 / sc.G ^ 2)) ≤ 3 * sc.G := by
    rw [h_step_hyp_24114]
    have h2 : sc.T * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_step_hyp_47444 (sq_nonneg sc.G)
      have e : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
      linarith only [this, e]
    calc Real.log (sc.T * sc.G ^ 2) ≤ Real.log (sc.G ^ 3) := Real.log_le_log (by positivity) h2
      _ = 3 * Real.log sc.G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * sc.G := by linarith only [h_log_le_hyp_990]
  have h_le_hyp_4022 : 0 ≤ Real.log (sc.T / (1 / sc.G ^ 2)) := by
    apply Real.log_nonneg
    rw [h_step_hyp_24114]
    exact one_le_mul_of_one_le_of_one_le val_fld_5822 (one_le_pow₀ val_fld_2938)
  obtain ⟨h_step_hyp_10806, h_step_hyp_34886, h_step_hyp_60792, h_step_hyp_30594, h_step_hyp_35142⟩ := convex_measure_le_lem_3692 (T := sc.T) (G := sc.G) (M := M) (ρ := (convexMeasureDef_276 β r : ℝ))
    (L := Real.log (sc.T / (1 / sc.G ^ 2))) h_le_hyp_1528 val_fld_4290 h_step_hyp_47444 h_le_hyp_13140 h_step_hyp_29554 h_le_hyp_10326 h_le_hyp_1860 h_le_hyp_4022 h_eq_hyp_4060
  set K : ℝ := 10 ^ 4 * (M * (sc.G + 1) + 1) * Real.log (sc.G ^ 3) with hK
  obtain ⟨hK0, h_ne_hyp_154, h_step_hyp_18094⟩ := log_le_lem_306 (T := sc.T) (G := sc.G) (M := M) (ρ := (convexMeasureDef_276 β r : ℝ))
    h_le_hyp_1528 val_fld_4290 h_step_hyp_47444 h_le_hyp_13140 h_step_hyp_29554 h_le_hyp_10326 h_le_hyp_1860 hK
  have matrix_linear_eq_lem_6442 : sc.e ≤ (sc.T ^ 2)⁻¹ :=
    hE.tot_deg_le_lem_36.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num)))
  obtain ⟨h_step_hyp_7332, h_step_hyp_5874⟩ := convex_measure_le_lem_3708 (M := M) h_le_hyp_1528 val_fld_4290 h_step_hyp_47444 h_step_hyp_29554 sc.polynomial_rings_lt_lem_40.le matrix_linear_eq_lem_6442
  have hr : PolynomialRingsNs52.ConvexMeasureStruct30 (sc.G ^ 20) (sc.G ^ 2) (1 / sc.G ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_, le_rfl, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith only [le_self_pow₀ val_fld_2938 (show 20 ≠ 0 by norm_num), h_le_hyp_1528, h_step_hyp_47444]
    · linarith only [le_self_pow₀ val_fld_2938 (show 2 ≠ 0 by norm_num), h_le_hyp_1528, h_step_hyp_47444]
    · exact pow_le_pow_right₀ val_fld_2938 (by norm_num)
    · rw [← pow_mul]; exact pow_le_pow_right₀ val_fld_2938 (by norm_num)
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ val_fld_2938
    · rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ val_fld_2938 (by norm_num)) hE.prop_fld_1654
  have hpi := card_eq_of_log_lem_2 (w := w) (sc := sc) J (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ val_fld_2938 (show 3 ≠ 0 by norm_num), h_le_hyp_1528, h_step_hyp_47444])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ val_fld_2938 (by norm_num)) hE.prop_fld_1654) hK0 h_step_hyp_34886 h_ne_hyp_154 le_rfl
  have h_eq_hyp_2038 := convex_measure_eq_of_log_card_lem_6 (w := w) (sc := sc) ζ hζ (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ val_fld_2938 (show 3 ≠ 0 by norm_num), h_le_hyp_1528, h_step_hyp_47444])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ val_fld_2938 (by norm_num)) hE.prop_fld_1654) hK0 h_step_hyp_34886 h_ne_hyp_154 le_rfl
  have h_le_hyp_5278 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := Real.rpow_nonneg val_fld_2864.le _
  have h_eq_hyp_7854 := convex_measure_le_lem_2568 h_le_hyp_1528 val_fld_4290 h_step_hyp_47444 h_det_hyp_42 h_step_hyp_29554
  intro i
  refine ⟨?_, ?_⟩
  · have hH : Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (MatrixLinearNs900 : ℝ)) ≤ sc.T ^ 2 := by
      rw [mvpoly_poly_tot_deg_le_lem_206]; exact (h_log_hyp_104 h_log_le_hyp_576).trans h_le_hyp_11408
    have hl := ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs976.convex_measure_prop_of_log_prod_lem_6 hr (some (primeDef_168 i)) Q (Y := ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)
      (σ := sc.T) hN.prop_fld_2116 val_fld_5822 h_le_hyp_8352 hH (h_le_hyp_1860.trans h_le_hyp_8352) h_step_hyp_10806 h_step_hyp_60792 h_step_hyp_18094 hpi
    exact convex_measure_prop_lem_128 (ArtinDedekindLSeries.CoreArithmeticNs2200.convex_measure_prop_lem_578 hl) (fun _ => rfl) (h_step_hyp_30594.trans h_eq_hyp_2992)
      (by linarith only [h_step_hyp_7332, h_eq_hyp_154, h_le_hyp_5278])
  · have hH : Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (q₁ : ℝ)) ≤ sc.T ^ 2 := by
      rw [mvpoly_poly_tot_deg_le_lem_206]; exact (h_log_hyp_104 (hl₁.trans hR.prop_fld_1702)).trans h_le_hyp_11408
    have hl := ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs976.convex_measure_prop_of_log_prod_lem_6 hr (some (primeDef_168 i)) artinGaloisDef_686 (Y := ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)
      (σ := sc.T) hN.prop_fld_2116 val_fld_5822 h_le_hyp_8352 hH (h_le_hyp_1860.trans h_le_hyp_8352) h_step_hyp_10806 h_step_hyp_60792 h_step_hyp_18094 h_eq_hyp_2038
    exact convex_measure_prop_lem_128 (ArtinDedekindLSeries.CoreArithmeticNs2200.convex_measure_prop_lem_578 hl) (fun _ => rfl) (h_step_hyp_30594.trans h_eq_hyp_2992) h_eq_hyp_7854

end ArtinDedekindLSeries.ConvexMeasureAuxNs
