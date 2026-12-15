module
public import Proofs.ArtinGalois.ArtinGaloisNs724ArtinGaloisStruct606
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGalois2224
public import Proofs.CoreArithmetic.ConvexMeasureIncNsCoreArithmeticLe
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ConvexMeasure.ConvexMeasureNs288DisjointLe12
public import Proofs.CoreArithmetic.ArtinGaloisNs1176AbsLe1490
public import Proofs.ArtinGalois.ArtinGaloisNs1192ArtinGaloisNe
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart5
public import Proofs.CombinatoricsGraph.ArtinGaloisNs2200ComplexAnalyticLt
public import Proofs.CoreArithmetic.FieldZmodEq1158
public import Proofs.CoreArithmetic.AnalyticZeroFreeArtinGaloisLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1146

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs724.ArtinGaloisNs1360
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_2542 {w : Quantitative.CombinatoricsGraphNs232 L} {G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328} {c c' : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {p₀ : CoreArithmeticNs226 L}
    {convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)} (hc : c ≤ c') (h : ArtinGaloisStruct632 w G c' sc g p₀ convexMeasureDef_462) : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462 := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  obtain ⟨⟨⟨⟨he, h_mem_hyp_2884⟩, hW⟩, h_mem_hyp_660⟩, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100⟩ := h
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hW.2.2.1
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  refine ⟨⟨⟨⟨le_trans he ?_, h_mem_hyp_2884⟩, ArtinGaloisNs1314.convex_measure_prop_lem_1146 hW hT hc⟩, AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs2642.convex_measure_prop_lem_1146 w h_mem_hyp_660 hT hc⟩,
    h2, h3, h4, h5, le_trans (pow_le_pow_right₀ hT hc) core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, ?_, h_step_hyp_48100⟩
  · exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hT) _) (pow_le_pow_right₀ hT hc)
  · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_3552 hc) (pow_nonneg sc.artin_galois_le_lem_2418 _)) h_eq_hyp_32

theorem artin_galois_le_lem_3138 {h : ConvexMeasureReductionNs L} {cp : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L} (S : ConvexMeasureIncNs h cp p) {y y' : h.W.M.F}
    (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hy' : y'.integrable_integral_eq_of_tendsto_lem = 0) {t₀ : ℝ≥0} (ht : 0 < t₀) {w : ℝ}
    (hw : dist (S.nu_2 (t₀ • y)) (S.nu_2 (t₀ • y')) ≤ w) :
    dist (S.zmodZmodDef y) (S.zmodZmodDef y') ^ 2 ≤ (norm_integral_eq_of_measurable_lem y + norm_integral_eq_of_measurable_lem y') * (w + 2) / t₀ := by
  have h1 := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_le_lem_6470 S.res hy hy' ht hw
  have h2 := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_le_lem_6470 S.res hy' hy ht (w := w) (by rw [dist_comm]; exact hw)
  have h3 : dist (S.zmodZmodDef y) (S.zmodZmodDef y') = dist (S.zmodZmodDef y') (S.zmodZmodDef y) := dist_comm _ _
  have e : (norm_integral_eq_of_measurable_lem y + norm_integral_eq_of_measurable_lem y') * (w + 2) / (t₀ : ℝ) =
      (2 * norm_integral_eq_of_measurable_lem y * (w + 2) / t₀ + 2 * norm_integral_eq_of_measurable_lem y' * (w + 2) / t₀) / 2 := by ring
  change dist (S.zmodZmodDef y) (S.zmodZmodDef y') ^ 2 ≤ norm_integral_eq_of_measurable_lem y' ^ 2 - norm_integral_eq_of_measurable_lem y ^ 2 + 2 * norm_integral_eq_of_measurable_lem y * (w + 2) / t₀ at h1
  change dist (S.zmodZmodDef y') (S.zmodZmodDef y) ^ 2 ≤ norm_integral_eq_of_measurable_lem y ^ 2 - norm_integral_eq_of_measurable_lem y' ^ 2 + 2 * norm_integral_eq_of_measurable_lem y' * (w + 2) / t₀ at h2
  rw [e]; rw [← h3] at h2; linarith

theorem artin_galois_eq_lem_3108 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [MulAction convexMeasureDef_312 X] [IsIsometricSMul convexMeasureDef_312 X] (g : convexMeasureDef_312)
    (a b : X) (ha : norm_integral_eq_of_measurable_lem (g⁻¹ • a) = norm_integral_eq_of_measurable_lem a) (hb : norm_integral_eq_of_measurable_lem (g • b) = norm_integral_eq_of_measurable_lem b) : tensorLiouvilleDef_126 (g⁻¹ • a) b = tensorLiouvilleDef_126 a (g • b) := by
  have hd : dist (g⁻¹ • a) b = dist a (g • b) := by
    rw [← dist_smul g (g⁻¹ • a) b, smul_inv_smul]
  unfold tensorLiouvilleDef_126; rw [ha, hb, hd]

theorem artin_galois_le_lem_1650 (k : ℕ) {Z T n e β x x' w : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hT : Z ^ (2 * k + 20) ≤ T) (core_arithmetic_le_lem_1142 : 0 ≤ n)
    (hn : n ≤ Z ^ 3) (he0 : 0 ≤ e) (he : e ≤ 1 / T) (hβ : T ≤ β) (hx0 : 0 ≤ x) (hx : x ≤ Z ^ 4) (h_ne_zero_hyp_2016 : 0 ≤ x')
    (hx' : x' ≤ Z ^ 4) (hw0 : 0 ≤ w) (hw : w ≤ 2 * n * β / T + 20 * n * e * β) :
    (x + x') * (w + 2) / β ≤ ((Z ^ (k + 5))⁻¹) ^ 2 := by
  have val_fld_588 : (1 : ℝ) ≤ Z := by linarith
  have h_diff_hyp : (0 : ℝ) < Z := by linarith
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_ne_zero_hyp_1696 : 0 < β := lt_of_lt_of_le val_fld_2864 hβ
  have h_le_hyp_14548 : (1 : ℝ) ≤ Z ^ 3 := one_le_pow₀ val_fld_588
  have hq : (w + 2) / β ≤ 24 * Z ^ 3 / T := by
    rw [div_le_div_iff₀ h_ne_zero_hyp_1696 val_fld_2864]
    have h1 : w * T ≤ 2 * n * β + 20 * n * e * β * T := by
      calc w * T ≤ (2 * n * β / T + 20 * n * e * β) * T := mul_le_mul_of_nonneg_right hw val_fld_2864.le
        _ = 2 * n * β + 20 * n * e * β * T := by rw [add_mul, div_mul_cancel₀ _ val_fld_2864.ne']
    have h2 : e * T ≤ 1 := (le_div_iff₀ val_fld_2864).1 he
    have h3 : n * β * (e * T) ≤ n * β * 1 := mul_le_mul_of_nonneg_left h2 (mul_nonneg core_arithmetic_le_lem_1142 h_ne_zero_hyp_1696.le)
    have h5 : n * β ≤ Z ^ 3 * β := mul_le_mul_of_nonneg_right hn h_ne_zero_hyp_1696.le
    have core_arithmetic_eq_lem_23628 : β ≤ Z ^ 3 * β := le_mul_of_one_le_left h_ne_zero_hyp_1696.le h_le_hyp_14548
    nlinarith
  have h_le_hyp_4810 : (48 : ℝ) ≤ Z ^ 3 := by
    have : (100 : ℝ) ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ (by norm_num) IsConvexMeasureExistsPred82 3
    norm_num at this; linarith
  calc (x + x') * (w + 2) / β = (x + x') * ((w + 2) / β) := mul_div_assoc _ _ _
    _ ≤ (2 * Z ^ 4) * (24 * Z ^ 3 / T) :=
        mul_le_mul (by linarith) hq (div_nonneg (by linarith) h_ne_zero_hyp_1696.le) (by positivity)
    _ = 48 * Z ^ 7 / T := by ring
    _ ≤ ((Z ^ (k + 5))⁻¹) ^ 2 := by
        rw [div_le_iff₀ val_fld_2864, inv_pow, ← pow_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc 48 * Z ^ 7 * Z ^ ((k + 5) * 2) = 48 * Z ^ (2 * k + 17) := by ring
          _ ≤ Z ^ 3 * Z ^ (2 * k + 17) := mul_le_mul_of_nonneg_right h_le_hyp_4810 (by positivity)
          _ = Z ^ (2 * k + 20) := by ring
          _ ≤ T := hT

theorem artin_galois_le_lem_2242 (k : ℕ) {Z δ a b : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hδ : δ = (Z ^ (k + 5))⁻¹) (ha0 : 0 ≤ a) (ha : a ≤ Z)
    (polynomial_rings_eq_lem_496 : 0 ≤ b) (hb : b ≤ Z ^ 4) : (2 * δ) * (a + 2 * b + 2 * δ) ≤ (Z ^ k)⁻¹ / 3 := by
  have val_fld_588 : (1 : ℝ) ≤ Z := by linarith
  have h_diff_hyp : (0 : ℝ) < Z := by linarith
  rw [hδ, pow_add, mul_inv]
  set u := (Z ^ k)⁻¹ with hu
  set v := (Z ^ 5)⁻¹ with core_arithmetic_eq_lem_15176
  have hu0 : 0 < u := by positivity
  have abs_sum_le_lem_246 : 0 < v := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_588)
  have hv1 : v ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_588)
  have h_le_hyp_9132 : u * v ≤ 1 := mul_le_one₀ hu1 abs_sum_le_lem_246.le hv1
  have h_step_hyp_1252 : Z ≤ Z ^ 4 := le_self_pow₀ val_fld_588 (by norm_num)
  have h2 : (2 : ℝ) ≤ Z ^ 4 := le_trans (by linarith) h_step_hyp_1252
  have hs : a + 2 * b + 2 * (u * v) ≤ 4 * Z ^ 4 := by linarith
  have h_le_hyp_7820 : v * Z ^ 5 = 1 := inv_mul_cancel₀ (by positivity)
  have h_mem_hyp_1520 : v * Z ^ 4 * Z = 1 := by rw [← h_le_hyp_7820]; ring
  have h_le_hyp_11224 : 0 ≤ v * Z ^ 4 := by positivity
  have h_le_hyp_10552 : v * Z ^ 4 ≤ 1 / 100 := by nlinarith [mul_nonneg h_le_hyp_11224 (sub_nonneg.2 IsConvexMeasureExistsPred82)]
  calc 2 * (u * v) * (a + 2 * b + 2 * (u * v)) ≤ 2 * (u * v) * (4 * Z ^ 4) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 8 * u * (v * Z ^ 4) := by ring
    _ ≤ 8 * u * (1 / 100) := mul_le_mul_of_nonneg_left h_le_hyp_10552 (by positivity)
    _ ≤ u / 3 := by linarith

end ArtinDedekindLSeries.ArtinGaloisNs724.ArtinGaloisNs1360

namespace ArtinDedekindLSeries.ArtinGaloisNs724.ArtinGaloisNs1360
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_le_lem_1052 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ^ 2 ≤ t ^ 2) : x ≤ t := by
  nlinarith

theorem sum_le_lem_1132 {E : SchemesCurvesNs564 L} {κ : Type} (s : Finset κ) (u : κ → E.w.W.M.F) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s u) ≤ ∑ i ∈ s, norm_integral_eq_of_measurable_lem (u i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.combinatorics_graph_le_lem_520 _ _).trans (add_le_add le_rfl ih)

theorem artin_galois_le_lem_936 {E : SchemesCurvesNs564 L} (n : ℕ) (u : ℕ → E.w.W.M.F) {Z : ℝ}
    (hu : ∀ k < n, norm_integral_eq_of_measurable_lem (u k) ≤ Z) : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 (Finset.range n) u) ≤ n * Z := by
  refine (sum_le_lem_1132 _ _).trans ?_
  have := Finset.sum_le_card_nsmul (Finset.range n) (fun k => norm_integral_eq_of_measurable_lem (u k)) Z
    (fun k hk => hu k (Finset.mem_range.mp hk))
  simpa [Finset.card_range, nsmul_eq_mul] using this

theorem artin_galois_eq_lem_5060 (E : SchemesCurvesNs564 L) (g : convexMeasureDef_312) (x : E.w.W.M.F) : norm_integral_eq_of_measurable_lem (g • E.S.zmodZmodDef x) = norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef x) := by
  rw [← ArtinDedekindLSeries.ConvexMeasureIncNs.convex_measure_eq_lem_1212 (S := E.S) g x, ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544, ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544,
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs172.ArtinGaloisNs1192.artin_galois_eq_lem_3828]

end ArtinDedekindLSeries.ArtinGaloisNs724.ArtinGaloisNs1360

namespace ArtinDedekindLSeries.ArtinGaloisNs724.ArtinGaloisNs1176
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_1928 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (F : ℕ → SchemesCurvesNs564.ArtinGaloisNs950 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.CoreArithmeticNs114 m r F → ∀ h_eq_hyp_8074 : ℕ, cF ≤ h_eq_hyp_8074 → ∀ (K : ArtinGaloisStruct606 E m r F h_eq_hyp_8074) (j : Fin 2),
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (artinGaloisDef_1390 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166)) (E.core_arithmetic_le_lem_14 (E.IsSubmoduleIffPred (F r)) (K.G.M 0) (fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω))) - (E.Z ^ k)⁻¹ / 3 ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef (artinGaloisDef_1188 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166)) (K.g j • (E.core_arithmetic_le_lem_14 (E.IsSubmoduleIffPred (F r)) (K.G.M 0) (fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)))) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ArtinDedekindLSeries.ArtinGaloisNs66.artin_galois_prop_lem_2686 hH
  obtain ⟨IsCoreArithmeticLtPred24, hb⟩ := ArtinDedekindLSeries.ArtinGaloisNs66.artin_galois_le_lem_3166 (L := L) c₀
  obtain ⟨cs, hs⟩ := ArtinDedekindLSeries.ArtinGaloisNs66.artin_galois_le_lem_584 (L := L) c₀
  obtain ⟨cn, hn⟩ := SchemesCurvesNs564.artin_galois_le_lem_2974 (L := L)
  refine ⟨max cn (2 * k + 20), max IsCoreArithmeticLtPred24 cs, ?_⟩
  intro E hE m r F hm1 h_mem_hyp_2948 hmn hr1 h_lin_indep_hyp_70 hch h_eq_hyp_8074 hcF K j
  have h_le_hyp_810 := hn E (hE.mono (le_max_left _ _))
  have h_step_hyp_2238 := hE.mono (le_max_right _ _)
  have hZT : E.Z ^ (2 * k + 20) ≤ E.sc.T := h_step_hyp_2238.2.1
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) ≤ E.Z := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_mem_hyp_3552 : E.sc.T ≤ E.g.β := by
    have h1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
    exact (le_self_pow₀ val_fld_5822 (by omega)).trans E.exp_eventually_lem_18.1.2.2.2.1
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have hnr : (K.G.n : ℝ) ≤ E.Z ^ 3 := by rw [K.n_eq]; exact h_lin_indep_hyp_70
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ K.G.n := Nat.cast_nonneg _
  have h_mem_hyp_1824 : ∀ i ≤ K.G.n, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (K.C.convex_measure_ne_zero_lem_166 i) := by
    intro i hi
    rw [K.prop_fld_2302 i hi]
    have hir : i ≤ r := K.n_eq ▸ hi
    exact ArtinDedekindLSeries.ConvexMeasureNs288.convex_measure_eq_lem_7096 E ⟨F, ⟨hch.1, fun j hj => hch.2.1 j (by omega),
      fun j hj => hch.2.2 j (by omega)⟩, rfl⟩
  have hXm : ∀ i < K.G.n, (E.ℛ.matrix_linear_exists_lem_470 (K.C.convex_measure_ne_zero_lem_166 (K.G.n - i)) (K.G.CoreArithmeticNs3984 i) (K.G.X i)).integrable_integral_eq_of_tendsto_lem = 0 ∧
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (K.C.convex_measure_ne_zero_lem_166 (K.G.n - i)) (K.G.CoreArithmeticNs3984 i) (K.G.X i)) ≤ E.Z := by
    intro i hi
    have hu := AnalyticZeroFree.Field.CoreArithmeticNs3528.ArtinGaloisNs2200.CombinatoricsGraphNs512.core_arithmetic_lt_lem_724 K.G hi
    have ht := K.core_arithmetic_prop_of_prime_lem_8 (K.G.n - i) (Nat.sub_le _ _)
    have ha := (K.adm i hi).1
    refine ⟨ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem (E.ℛ.coreArithmeticDef_824 _ ht ha hu), ArtinGaloisNs1360.norm_le_lem_1052 (convex_measure_eq_zero_lem_728 _) h_diff_hyp ?_⟩
    exact h_le_hyp_810 m _ _ _ ⟨hm1, hmn, h_mem_hyp_2948, h_mem_hyp_1824 _ (Nat.sub_le _ _), ha⟩ hu
  have val_fld_3706 : ∀ i < K.G.n, (E.ℛ.matrix_linear_exists_lem_470 (K.C.convex_measure_ne_zero_lem_166 (K.G.n - i)) (K.G.M i)
      (fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M i) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 i ω))).integrable_integral_eq_of_tendsto_lem = 0 ∧
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (K.C.convex_measure_ne_zero_lem_166 (K.G.n - i)) (K.G.M i) (fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M i) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 i ω))) ≤ E.Z := by
    intro i hi
    have hu := K.G.core_arithmetic_le_lem_5482 hi.le
    have ht := K.core_arithmetic_prop_of_prime_lem_8 (K.G.n - i) (Nat.sub_le _ _)
    have ha := (K.adm i hi).2
    refine ⟨ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem (E.ℛ.coreArithmeticDef_824 _ ht ha hu), ArtinGaloisNs1360.norm_le_lem_1052 (convex_measure_eq_zero_lem_728 _) h_diff_hyp ?_⟩
    exact h_le_hyp_810 m _ _ _ ⟨hm1, hmn, h_mem_hyp_2948, h_mem_hyp_1824 _ (Nat.sub_le _ _), ha⟩ hu
  set X := artinGaloisDef_1188 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166 with h_step_hyp_53260
  set CoreArithmeticNs1276 := artinGaloisDef_1390 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166 with h_step_hyp_21066
  set sumDef_200 := E.core_arithmetic_le_lem_14 (E.IsSubmoduleIffPred (F r)) (K.G.M 0) (fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) with hy0
  have h_step_hyp_61424 : X.integrable_integral_eq_of_tendsto_lem = 0 := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.convex_measure_eq_zero_lem_772 E.w _ _ fun i hi => (hXm i (Finset.mem_range.mp hi)).1
  have hB0 : CoreArithmeticNs1276.integrable_integral_eq_of_tendsto_lem = 0 := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.convex_measure_eq_zero_lem_772 E.w _ _ fun i hi => (val_fld_3706 i (Finset.mem_range.mp hi)).1
  have h_le_hyp_13642 : norm_integral_eq_of_measurable_lem X ≤ E.Z ^ 4 := by
    refine (ArtinGaloisNs1360.artin_galois_le_lem_936 (E := E) _ _ fun i hi => (hXm i hi).2).trans ?_
    calc (K.G.n : ℝ) * E.Z ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_right hnr h_diff_hyp
      _ = E.Z ^ 4 := by ring
  have h_le_hyp_1628 : norm_integral_eq_of_measurable_lem CoreArithmeticNs1276 ≤ E.Z ^ 4 := by
    refine (ArtinGaloisNs1360.artin_galois_le_lem_936 (E := E) _ _ fun i hi => (val_fld_3706 i hi).2).trans ?_
    calc (K.G.n : ℝ) * E.Z ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_right hnr h_diff_hyp
      _ = E.Z ^ 4 := by ring
  have h_norm_hyp_134 : norm_integral_eq_of_measurable_lem sumDef_200 ≤ E.Z := by
    have hr0 : 0 < K.G.n := by rw [K.n_eq]; omega
    have hu := K.G.core_arithmetic_le_lem_5482 (Nat.zero_le K.G.n)
    have ha := (K.adm 0 hr0).2
    rw [hy0, SchemesCurvesNs564.core_arithmetic_le_lem_14, ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544]
    refine ArtinGaloisNs1360.norm_le_lem_1052 (convex_measure_eq_zero_lem_728 _) h_diff_hyp ?_
    exact h_le_hyp_810 m _ _ _ ⟨hm1, hmn, h_mem_hyp_2948, ArtinDedekindLSeries.ConvexMeasureNs288.convex_measure_eq_lem_7096 E ⟨F, hch, rfl⟩, ha⟩ hu
  have hfb := ArtinGaloisNs1360.artin_galois_prop_lem_2542 (le_trans (le_max_left _ _) hcF) K.convex_measure_eq_zero_lem_160
  have matrix_eq_lem_1888 := ArtinGaloisNs1360.artin_galois_prop_lem_2542 (le_trans (le_max_right _ _) hcF) K.convex_measure_eq_zero_lem_160
  have h_eq_hyp_6070 := hb E.w E.cp E.p E.S E.sc E.g K.convexMeasureDef_462 K.G m K.C E.matrixDef_284 E.B E.ℛ hm1 hmn (hc₀ E.w E.cp E.p E.S) hfb
    K.core_arithmetic_prop_of_prime_lem_8 K.adm
  have h_coeff_eq_hyp_48 := hs E.w E.cp E.p E.S E.sc E.g K.convexMeasureDef_462 K.G m K.C E.matrixDef_284 E.B E.ℛ hm1 hmn (hc₀ E.w E.cp E.p E.S) matrix_eq_lem_1888
    K.core_arithmetic_prop_of_prime_lem_8 K.adm (K.G.CoreArithmeticNs286 j.1) (Or.inr ⟨j.1, by rw [K.core_arithmetic_eq_lem_19488]; exact j.2, rfl⟩) (K.g j) (K.mv j)
  have matrix_linear_exists_lem_1318 : 0 < E.g.β.toNNReal := Real.toNNReal_pos.2 h_ne_zero_hyp_1696
  have hc0 : ((E.g.β.toNNReal : ℝ≥0) : ℝ) = E.g.β := Real.coe_toNNReal _ h_ne_zero_hyp_1696.le
  have he0 : 0 ≤ E.sc.e := E.sc.polynomial_rings_lt_lem_40.le
  have he1 : E.sc.e ≤ 1 / E.sc.T := E.sc.tot_deg_le_lem_36
  have core_arithmetic_exists_lem_718 : 0 ≤ 2 * (K.G.n : ℝ) * E.g.β / E.sc.T + 20 * K.G.n * E.sc.e * E.g.β := by positivity
  set δ : ℝ := (E.Z ^ (k + 5))⁻¹ with hδ
  have prop_fld_1244 : 0 ≤ δ := by positivity
  have core_arithmetic_eq_lem_3242 : dist (E.S.zmodZmodDef X) (E.S.zmodZmodDef CoreArithmeticNs1276) ≤ δ := by
    have h := ArtinGaloisNs1360.artin_galois_le_lem_3138 E.S h_step_hyp_61424 hB0 matrix_linear_exists_lem_1318 (w := K.G.n * E.g.β / E.sc.T) (by rw [dist_comm]; exact h_eq_hyp_6070)
    rw [hc0] at h
    refine ArtinGaloisNs1360.norm_le_lem_1052 dist_nonneg prop_fld_1244 (h.trans ?_)
    refine ArtinGaloisNs1360.artin_galois_le_lem_1650 k IsConvexMeasureExistsPred82 hZT core_arithmetic_le_lem_1142 hnr he0 he1 h_mem_hyp_3552 (convex_measure_eq_zero_lem_728 _) h_le_hyp_13642 (convex_measure_eq_zero_lem_728 _) h_le_hyp_1628 (by positivity) ?_
    have : 0 ≤ 20 * (K.G.n : ℝ) * E.sc.e * E.g.β := by positivity
    have : (K.G.n : ℝ) * E.g.β / E.sc.T ≤ 2 * K.G.n * E.g.β / E.sc.T := by
      apply div_le_div_of_nonneg_right _ (by linarith); nlinarith
    linarith
  have has_deriv_eq_lem_62 : dist (E.S.zmodZmodDef (K.g j • X)) (E.S.zmodZmodDef X) ≤ δ := by
    have hm' : (K.g j • X).integrable_integral_eq_of_tendsto_lem = 0 := (E.w.W.convex_measure_eq_lem_6816 (K.g j) X).trans h_step_hyp_61424
    have h := ArtinGaloisNs1360.artin_galois_le_lem_3138 E.S hm' h_step_hyp_61424 matrix_linear_exists_lem_1318 h_coeff_eq_hyp_48
    rw [hc0, AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs172.ArtinGaloisNs1192.artin_galois_eq_lem_3828] at h
    refine ArtinGaloisNs1360.norm_le_lem_1052 dist_nonneg prop_fld_1244 (h.trans ?_)
    exact ArtinGaloisNs1360.artin_galois_le_lem_1650 k IsConvexMeasureExistsPred82 hZT core_arithmetic_le_lem_1142 hnr he0 he1 h_mem_hyp_3552 (convex_measure_eq_zero_lem_728 _) h_le_hyp_13642 (convex_measure_eq_zero_lem_728 _) h_le_hyp_13642 core_arithmetic_exists_lem_718 le_rfl
  have hΦ : dist (E.S.zmodZmodDef CoreArithmeticNs1276) ((K.g j)⁻¹ • E.S.zmodZmodDef X) ≤ 2 * δ := by
    have e1 : dist (E.S.zmodZmodDef X) ((K.g j)⁻¹ • E.S.zmodZmodDef X) = dist (E.S.zmodZmodDef (K.g j • X)) (E.S.zmodZmodDef X) := by
      rw [← dist_smul (K.g j) (E.S.zmodZmodDef X) ((K.g j)⁻¹ • E.S.zmodZmodDef X), smul_inv_smul,
        ArtinDedekindLSeries.ConvexMeasureIncNs.convex_measure_eq_lem_1212 (S := E.S)]
    calc dist (E.S.zmodZmodDef CoreArithmeticNs1276) ((K.g j)⁻¹ • E.S.zmodZmodDef X)
        ≤ dist (E.S.zmodZmodDef CoreArithmeticNs1276) (E.S.zmodZmodDef X) + dist (E.S.zmodZmodDef X) ((K.g j)⁻¹ • E.S.zmodZmodDef X) := dist_triangle _ _ _
      _ ≤ δ + δ := by rw [e1, dist_comm]; exact add_le_add core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62
      _ = 2 * δ := by ring
  have hip := core_arithmetic_le_lem_3330 (Φ := (K.g j)⁻¹ • E.S.zmodZmodDef X) (Φ' := E.S.zmodZmodDef CoreArithmeticNs1276) (y := sumDef_200) (y' := sumDef_200) (δ₂ := 0)
    (G := tensorLiouvilleDef_126 (E.S.zmodZmodDef CoreArithmeticNs1276) sumDef_200) (ε := 0) hΦ (by simp) (by simp)
  have heq : tensorLiouvilleDef_126 ((K.g j)⁻¹ • E.S.zmodZmodDef X) sumDef_200 = tensorLiouvilleDef_126 (E.S.zmodZmodDef X) (K.g j • sumDef_200) :=
    ArtinGaloisNs1360.artin_galois_eq_lem_3108 (K.g j) _ _ (ArtinGaloisNs1360.artin_galois_eq_lem_5060 E _ _) (ArtinGaloisNs1360.artin_galois_eq_lem_5060 E _ _)
  have h_sum_hyp_8 := ArtinGaloisNs1360.artin_galois_le_lem_2242 k (a := norm_integral_eq_of_measurable_lem sumDef_200) (b := norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef CoreArithmeticNs1276)) IsConvexMeasureExistsPred82 hδ (convex_measure_eq_zero_lem_728 sumDef_200) h_norm_hyp_134 (convex_measure_eq_zero_lem_728 _)
    (by rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544]; exact h_le_hyp_1628)
  rw [heq] at hip
  linarith [hip, h_sum_hyp_8]

end ArtinDedekindLSeries.ArtinGaloisNs724.ArtinGaloisNs1176

end
