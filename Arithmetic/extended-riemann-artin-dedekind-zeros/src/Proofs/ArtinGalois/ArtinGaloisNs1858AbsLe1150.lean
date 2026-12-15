module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs2096ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisLePart5
public import Proofs.ArtinGalois.ArtinGaloisNs2576ArtinGaloisEq
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1858

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem abs_le_lem_1150 {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L} (S : ConvexMeasureIncNs h c p) (y y' : h.W.M.F) {n : S.X}
    (hn : S.convex_measure_eq_lem_7024 n = 0) : |S.b y n - S.b y' n| ≤ dist y y' * dist n Chain2.o := by
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (h.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact h.W.mass
  have key := (S.norm_iff_lem.abs_eq_zero_lem_218 y y').2.2.2.2 n Chain2.o hn S.norm_iff_lem.convex_measure_eq_zero_lem_570
  rw [S.norm_iff_lem.convex_measure_eq_zero_lem_268, S.norm_iff_lem.convex_measure_eq_zero_lem_268, sub_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (PlacedTensorLiouville.FilteredRingGrading.abs_le_lem_1176 h_sum_hyp_258 y y') dist_nonneg)

theorem artin_galois_le_lem_1468 {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L} (S : ConvexMeasureIncNs h c p) (y : h.W.M.F) :
    dist (S.nu_2 y) Chain2.o ≤ norm_integral_eq_of_measurable_lem y := by
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (h.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact h.W.mass
  exact le_trans (le_of_eq (S.norm_iff_lem.abs_eq_zero_lem_38 y)) (PlacedTensorLiouville.FilteredRingGrading.matrix_linear_le_lem_668 h_sum_hyp_258 y)

theorem log_le_lem_766 {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ^ (120 : ℕ) ≤ x ^ (4 * (a + 30)) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)

theorem log_le_lem_622 {x : ℝ} (hx : 16 ≤ x) :
    ⌈x⌉₊ ≤ ⌈x * Real.log x ^ 2⌉₊ ∧ ((⌈x * Real.log x ^ 2⌉₊ : ℕ) : ℝ) ≤ 2 * x ^ 3 := by
  have hx0 : 0 < x := by linarith
  have val_fld_1682 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ x)
    rwa [Real.log_exp] at h
  have h_step_hyp_15620 : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hsq : 1 ≤ Real.log x ^ 2 := by nlinarith
  have h_sqrt_le_hyp_24 : Real.log x ^ 2 ≤ x ^ 2 := by nlinarith
  refine ⟨Nat.ceil_mono (by nlinarith), ?_⟩
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ x * Real.log x ^ 2)
  have hx3 : x * Real.log x ^ 2 ≤ x ^ 3 := by nlinarith
  have h1 : 1 ≤ x ^ 3 := one_le_pow₀ (by linarith)
  linarith

theorem artin_galois_le_of_sqrt_lem {x I d r s : ℝ} (hx : 16 ≤ x) (hI : 0 ≤ I) (hr0 : 0 ≤ r) (hs : 0 ≤ s)
    (has_deriv_eq_lem_62 : d ^ 2 ≤ I * x ^ (-25 : ℝ)) (hr : r ≤ s * Real.sqrt I * x ^ 2) :
    d * r ≤ I * s * x ^ (-8 : ℝ) / 8 := by
  have hx0 : 0 < x := by linarith
  have hu : x ^ (-25 : ℝ) = (x ^ (-(25 : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h0 : 0 ≤ Real.sqrt I * x ^ (-(25 : ℝ) / 2) := by positivity
  have h_le_hyp_7622 : d ≤ Real.sqrt I * x ^ (-(25 : ℝ) / 2) := by
    have h2 : d ^ 2 ≤ (Real.sqrt I * x ^ (-(25 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hI, ← hu]; exact has_deriv_eq_lem_62
    nlinarith
  have h_eq_hyp_322 : x ^ (-(25 : ℝ) / 2) * x ^ 2 ≤ x ^ (-8 : ℝ) / 8 := by
    have h2 : x ^ 2 = x ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    have IsSumExistsPred28 : 16 ≤ x ^ ((5 : ℝ) / 2) := by
      calc (16 : ℝ) ≤ x := hx
        _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ ((5 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h_eq_hyp_8202 : x ^ (-(25 : ℝ) / 2) * x ^ (2 : ℝ) = x ^ (-8 : ℝ) * (x ^ ((5 : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]; norm_num
    have hinv : (x ^ ((5 : ℝ) / 2))⁻¹ ≤ 1 / 8 := by
      rw [inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by norm_num) IsSumExistsPred28).trans (by norm_num)
    have h_dvd_hyp_98 : 0 ≤ x ^ (-8 : ℝ) := by positivity
    rw [h2, h_eq_hyp_8202]
    nlinarith
  have h_step_hyp_59778 : Real.sqrt I * Real.sqrt I = I := Real.mul_self_sqrt hI
  calc d * r ≤ (Real.sqrt I * x ^ (-(25 : ℝ) / 2)) * (s * Real.sqrt I * x ^ 2) :=
        mul_le_mul h_le_hyp_7622 hr hr0 h0
    _ = (Real.sqrt I * Real.sqrt I) * s * (x ^ (-(25 : ℝ) / 2) * x ^ 2) := by ring
    _ = (I * s) * (x ^ (-(25 : ℝ) / 2) * x ^ 2) := by rw [h_step_hyp_59778]
    _ ≤ (I * s) * (x ^ (-8 : ℝ) / 8) := mul_le_mul_of_nonneg_left h_eq_hyp_322 (by positivity)
    _ = I * s * x ^ (-8 : ℝ) / 8 := by ring

theorem artin_galois_le_lem_2482 {x Z q₀ P I mvpolyPolyMvpolyDef_106 h β : ℝ} (hx : 16 ≤ x) (IsConvexMeasureExistsPred82 : x ^ (120 : ℕ) ≤ Z) (hq₀ : 1 ≤ q₀)
    (hP : P ≤ q₀ ^ 2) (hP0 : 0 < P) (hI : 1 ≤ I) (matrix_linear_iff_lem_194 : 1 ≤ mvpolyPolyMvpolyDef_106) (hh : 0 < h) (hβ : β = h * x / q₀ ^ 3) :
    β * Z * (Z ^ 2)⁻¹ ≤ I * (mvpolyPolyMvpolyDef_106 * (h * x) / P) * x ^ (-8 : ℝ) / 8 := by
  have hx0 : 0 < x := by linarith
  have h_le_hyp_6580 : 0 < x ^ 8 := by positivity
  have h_le_hyp_9442 : 8 * x ^ 8 ≤ Z := by
    have hsplit : x ^ (120 : ℕ) = x ^ 8 * x ^ 112 := by rw [← pow_add]
    have h_le_hyp_12144 : 8 ≤ x ^ 112 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ x) (by norm_num))
    nlinarith
  have h_diff_hyp : 0 < Z := by linarith
  have polynomial_rings_eq_lem_1442 : 0 < q₀ := by linarith
  have hneg : x ^ (-8 : ℝ) = (x ^ 8)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hq3 : q₀ ^ 2 ≤ q₀ ^ 3 := pow_le_pow_right₀ hq₀ (by norm_num)
  have hlhs : β * Z * (Z ^ 2)⁻¹ = h * x / (q₀ ^ 3 * Z) := by rw [hβ]; field_simp
  rw [hlhs, hneg]
  have hc : P * (8 * x ^ 8) ≤ q₀ ^ 3 * Z := mul_le_mul (hP.trans hq3) h_le_hyp_9442 (by positivity) (by positivity)
  calc h * x / (q₀ ^ 3 * Z) ≤ h * x / (P * (8 * x ^ 8)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hc
    _ ≤ (I * mvpolyPolyMvpolyDef_106) * (h * x / (P * (8 * x ^ 8))) := le_mul_of_one_le_left (by positivity) (by nlinarith)
    _ = I * (mvpolyPolyMvpolyDef_106 * (h * x) / P) * (x ^ 8)⁻¹ / 8 := by field_simp

theorem sqrt_le_lem_188 {x Z T q₀ P I mvpolyPolyMvpolyDef_106 h a : ℝ} (hx : 16 ≤ x) (ha : 0 ≤ a)
    (IsConvexMeasureExistsPred82 : q₀ ^ 3 * x ^ (4 * (a + 30)) ≤ Z) (hT : Z ≤ T) (hq₀ : 1 ≤ q₀) (hP : 1 ≤ P) (hI1 : 1 ≤ I)
    (hI : I ≤ x ^ a) (h_le_hyp_9482 : 0 ≤ mvpolyPolyMvpolyDef_106) (matrix_linear_iff_lem_194 : mvpolyPolyMvpolyDef_106 ≤ 2 * x ^ 3) (hh : 0 < h) :
    mvpolyPolyMvpolyDef_106 * (h * x) / P * Real.sqrt I * x ^ 2 ≤ h * x / q₀ ^ 3 * Z * T := by
  have hx0 : 0 < x := by linarith
  have polynomial_rings_eq_lem_1442 : 0 < q₀ := by linarith
  have hq3 : 0 < q₀ ^ 3 := by positivity
  have hhx : 0 < h * x := by positivity
  have h_step_hyp_59778 : Real.sqrt I ≤ I := by
    nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ I), Real.sqrt_nonneg I]
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
  have h_eq_hyp_6070 : x ^ (4 * (a + 30)) = x ^ a * x ^ (3 * a + 120) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have h120 : x ^ (120 : ℕ) ≤ x ^ (3 * a + 120) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h5 : 2 * x ^ 5 ≤ x ^ (120 : ℕ) := by
    have hsplit : x ^ (120 : ℕ) = x ^ 5 * x ^ 115 := by rw [← pow_add]
    have h_le_hyp_2494 : 2 ≤ x ^ 115 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ x) (by norm_num))
    have : 0 < x ^ 5 := by positivity
    nlinarith
  have val_fld_588 : x ^ (4 * (a + 30)) ≤ Z / q₀ ^ 3 := by rw [le_div_iff₀ hq3]; linarith
  have val_fld_5822 : 1 ≤ T := by
    have : 1 ≤ q₀ ^ 3 * x ^ (4 * (a + 30)) := by
      have h1 : 1 ≤ q₀ ^ 3 := one_le_pow₀ hq₀
      have h2 : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow (by linarith) (by linarith)
      nlinarith
    linarith
  have hs0 : 0 ≤ Real.sqrt I := Real.sqrt_nonneg I
  have h_le_hyp_6086 : 0 ≤ Z := (mul_nonneg hq3.le (Real.rpow_nonneg hx0.le _)).trans IsConvexMeasureExistsPred82
  calc mvpolyPolyMvpolyDef_106 * (h * x) / P * Real.sqrt I * x ^ 2 ≤ mvpolyPolyMvpolyDef_106 * (h * x) * I * x ^ 2 := by
        have : mvpolyPolyMvpolyDef_106 * (h * x) / P ≤ mvpolyPolyMvpolyDef_106 * (h * x) := div_le_self (by positivity) hP
        gcongr
    _ ≤ 2 * x ^ 3 * (h * x) * x ^ a * x ^ 2 := by gcongr
    _ = (h * x) * (x ^ a * (2 * x ^ 5)) := by ring
    _ ≤ (h * x) * (x ^ a * x ^ (3 * a + 120)) := by gcongr; linarith
    _ = (h * x) * x ^ (4 * (a + 30)) := by rw [h_eq_hyp_6070]
    _ ≤ (h * x) * (Z / q₀ ^ 3) := by gcongr
    _ ≤ (h * x) * (Z / q₀ ^ 3) * T :=
        le_mul_of_one_le_right (mul_nonneg hhx.le (div_nonneg h_le_hyp_6086 hq3.le)) val_fld_5822
    _ = h * x / q₀ ^ 3 * Z * T := by ring

theorem artin_galois_le_lem_276 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ p ∈ R.card_le_of_mvpoly_poly_lem_20, ∀ v : Fin ArtinGaloisNs846.I → SchemesCurvesNs564.ConvexMeasureNs1294 L, (∀ b, (R.L' p).IsArtinGaloisExistsPred552 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.card_le_lem_296 p.1) (v b)) →
    ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
      haveI := ArtinGaloisNs846.val_fld_724
      ∑ k, (R.prop_fld_288 p.1).b (R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k))
          ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 v X artinGaloisDef_1172)) - ArtinGaloisNs846.I * ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) / 4 ≤
        (R.prop_fld_288 p.1).b (R.IsZmodZmodExistsPred8 X) ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 v X artinGaloisDef_1172)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cS, hS⟩ := ArtinDedekindLSeries.ArtinGaloisNs736.sum_eq_zero_of_card_lem (L := L) 1 2
  obtain ⟨cF, hF⟩ := ArtinDedekindLSeries.ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  obtain ⟨cont_deriv_norm_eq_lem_4, hD⟩ := ArtinDedekindLSeries.ArtinGaloisNs2096.artin_galois_prop_lem_2096 (L := L) β₀ A a K₀ Q cH
  obtain ⟨mvpoly_poly_eq_lem_1628, hP⟩ := ArtinDedekindLSeries.ArtinGaloisNs1578.artin_galois_prop_lem_1472 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max cS cF) (max (max cont_deriv_norm_eq_lem_4 mvpoly_poly_eq_lem_1628) 1), fun h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  have h_mem_hyp_3486 : cS ≤ h_le_hyp_6298 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_le_hyp_5986
  have h_exists_hyp_392 : cF ≤ h_le_hyp_6298 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_le_hyp_5986
  have prop_fld_2140 : cont_deriv_norm_eq_lem_4 ≤ h_le_hyp_6298 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) h_le_hyp_5986
  have h_eq_hyp_4406 : mvpoly_poly_eq_lem_1628 ≤ h_le_hyp_6298 :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) h_le_hyp_5986
  have h_step_hyp_4076 : 1 ≤ h_le_hyp_6298 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h_le_hyp_5986
  obtain ⟨polynomial_rings_eq_lem_7034, hxF⟩ := hF h_le_hyp_6298 h_exists_hyp_392 convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨wittDef_66, hxD⟩ := hD h_le_hyp_6298 prop_fld_2140 convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨polynomialRingsDef_206, hxP⟩ := hP h_le_hyp_6298 h_eq_hyp_4406 convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max (max polynomial_rings_eq_lem_7034 wittDef_66) (max polynomialRingsDef_206 16), ?_⟩
  intro ArtinGaloisNs846 R hx p hp v core_arithmetic_eq_lem_15176 X artinGaloisDef_1172 h_ideal_le_hyp_2
  have := ArtinGaloisNs846.val_fld_724
  have h_le_hyp_2488 : polynomial_rings_eq_lem_7034 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_step_hyp_41392 : wittDef_66 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_val_lt_hyp_32 : polynomialRingsDef_206 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_step_hyp_55622 : 16 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  obtain ⟨matrix_linear_exists_of_mvpoly_poly_lem_80, -, -, -, h_step_hyp_14174, -, -, -, -, -, hcard, -⟩ := hxF ArtinGaloisNs846 R h_le_hyp_2488
  have hp' := hp
  simp only [ArtinGaloisNs1672.card_le_of_mvpoly_poly_lem_20, Finset.mem_filter, Finset.mem_attach, true_and] at hp'
  have h_eq_hyp_1520 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by
    rcases (R.mem_supp p.1).1 p.2 with h | h
    · exact_mod_cast h.2
    · exfalso; have := R.prop_fld_1034; omega
  have h5 : 5 ≤ (p.1.1.P : ℕ) := (R.L' p).core_arithmetic_le_lem_6742
  have hP1 : (1 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (p.1.1.P : ℕ))
  have h_le_hyp_8398 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.one_lt.le
  have hI1 : (1 : ℝ) ≤ ArtinGaloisNs846.I := by exact_mod_cast R.I_pos
  have h_diff_hyp : (0 : ℝ) < R.Z := by linarith [R.prop_fld_1142]
  have hh : 0 < ArtinGaloisNs846.h := lt_of_lt_of_le (pow_pos h_diff_hyp _) R.prop_fld_1728
  have h_step_hyp_17890 : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_step_hyp_58618 : (R.q₀ : ℝ) ^ 3 * ArtinGaloisNs846.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h1 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      pow_le_pow_right₀ h_le_hyp_8398 (by omega)
    have h2 : 0 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := by positivity
    exact (mul_le_mul_of_nonneg_right h1 h2).trans R.card_le_fld_14
  have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ h_le_hyp_8398
  have h_step_hyp_59316 : ArtinGaloisNs846.x ^ (120 : ℕ) ≤ R.Z := by
    have h1 := log_le_lem_766 (by linarith : (1 : ℝ) ≤ ArtinGaloisNs846.x) R.prop_fld_306
    exact h1.trans ((le_mul_of_one_le_left (by positivity) hq3).trans h_step_hyp_58618)
  obtain ⟨h_le_hyp_3932, h_step_hyp_42396⟩ := log_le_lem_622 h_step_hyp_55622
  have h_le_hyp_7760 : ⌈ArtinGaloisNs846.x⌉₊ ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := h_le_hyp_3932
  have h_le_hyp_12888 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ 2 * ArtinGaloisNs846.x ^ 3 := h_step_hyp_42396
  have h_le_hyp_3894 : 1 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := lt_of_lt_of_le (Nat.ceil_pos.2 hx0) h_le_hyp_7760
  have h3 : 2 * ArtinGaloisNs846.x ^ 3 ≤ ArtinGaloisNs846.x ^ (120 : ℕ) := by
    have hsplit : ArtinGaloisNs846.x ^ (120 : ℕ) = ArtinGaloisNs846.x ^ 3 * ArtinGaloisNs846.x ^ 117 := by rw [← pow_add]
    have h_le_hyp_12110 : 2 ≤ ArtinGaloisNs846.x ^ 117 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ ArtinGaloisNs846.x) (by norm_num))
    have : 0 < ArtinGaloisNs846.x ^ 3 := by positivity
    nlinarith
  have h_le_hyp_2668 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ R.Z := (h_le_hyp_12888.trans h3).trans h_step_hyp_59316
  have h_step_hyp_23190 : ∀ k, (R.L' p).ArtinGaloisNs1154 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q := by
    intro k
    unfold SchemesCurvesNs564.ArtinGaloisNs1154
    refine ⟨h_le_hyp_3894, ?_, h_le_hyp_2668, ?_, h_step_hyp_14174⟩
    · have : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ (R.sc'.n : ℝ) := h_le_hyp_2668.trans R.prop_fld_2272
      exact_mod_cast this
    · refine ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1624.convex_measure_le_lem_3034 _ (fun τ j => ?_)
      have h := ArtinDedekindLSeries.SchemesCurvesNs564.convex_measure_eq_lem_1926 (matrix_linear_exists_of_mvpoly_poly_lem_80 p (R.absDef_362 k)) ⟨k, rfl⟩ τ j
      have hn : ArtinGaloisNs846.sc.n ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by rw [ArtinGaloisNs846.prime_val_lt_lem_2.n_eq]; exact h_le_hyp_7760
      exact h.trans hn
  have h_eq_hyp_6196 := h_ideal_le_hyp_2
  unfold ArtinGaloisNs1672.IsArtinGaloisEqPred2044 at h_eq_hyp_6196
  have h_eq_hyp_6794 : (R.L' p).IsArtinGaloisPropPred54 (q := fun _ => ArtinGaloisNs846.q) X := by
    unfold SchemesCurvesNs564.IsArtinGaloisPropPred54
    first
      | exact PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_eq_hyp_6196
      | exact PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_6298 h_eq_hyp_6196
      | exact PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.computable_eq_lem_10 h_eq_hyp_6196
  have h_step_hyp_2238 : (R.L' p).ConvexMeasureSitesNs2 cS := SchemesCurvesNs564.ConvexMeasureSitesNs2.mono h_mem_hyp_3486 (R.prop_fld_1178 p.1 p.2)
  have h_card_eq_hyp_66 : (Fintype.card R.ArtinGaloisNs1844 : ℝ) ≤ (R.L' p).Z ^ 1 := by rw [pow_one]; exact hcard
  have hvol : (R.prop_fld_288 p.1).convex_measure_eq_lem_7024 ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 v X artinGaloisDef_1172)) = 0 :=
    ((R.prop_fld_288 p.1).norm_iff_lem.abs_eq_zero_lem_218 (R.convexMeasureDef_140 p.1 p.2 v X artinGaloisDef_1172) 0).2.1
  have hr : dist ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 v X artinGaloisDef_1172)) Chain2.o ≤
      ArtinGaloisNs846.card_le_lem_296 p.1 * Real.sqrt ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 2 :=
    (artin_galois_le_lem_1468 _ _).trans (hxP ArtinGaloisNs846 R h_val_lt_hyp_32 p hp v core_arithmetic_eq_lem_15176 X artinGaloisDef_1172 h_ideal_le_hyp_2)
  have h_lt_hyp_2036 : 0 < R.β := by
    rw [R.β_eq]; exact div_pos (mul_pos hh hx0) (pow_pos (by linarith) 3)
  have h_sum_mem_hyp_72 : ((R.L' p).A : ℝ) = R.β * R.Z := by
    unfold SchemesCurvesNs564.A
    have hg : (R.L' p).g.β = R.β := R.prop_fld_414 p.1 p.2
    rw [hg]
    exact Real.coe_toNNReal _ (mul_pos h_lt_hyp_2036 h_diff_hyp).le
  have h_le_hyp_10418 : R.Z ≤ R.sc'.T := by
    have h_le_hyp_11994 : h_le_hyp_6298 ≤ (R.L' p).matrixDef_284 ∧ R.Z ^ h_le_hyp_6298 ≤ R.sc'.T ∧ _ := R.prop_fld_1178 p.1 p.2
    exact (le_self_pow₀ (by linarith [R.prop_fld_1142]) (by omega)).trans h_le_hyp_11994.2.1
  have h_eq_hyp_4822 : ArtinGaloisNs846.card_le_lem_296 p.1 = ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * (ArtinGaloisNs846.h * ArtinGaloisNs846.x) / ((p.1.1.P : ℕ) : ℝ) := rfl
  have hT : dist ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 v X artinGaloisDef_1172)) Chain2.o ≤
      ((R.L' p).A : ℝ) * (R.L' p).sc.T := by
    rw [h_sum_mem_hyp_72]
    refine hr.trans ?_
    rw [h_eq_hyp_4822, R.β_eq]
    exact sqrt_le_lem_188 h_step_hyp_55622 R.prop_fld_306 h_step_hyp_58618 h_le_hyp_10418 h_le_hyp_8398 hP1 hI1 ArtinGaloisNs846.matrix_linear_mem_lem_1192 (Nat.cast_nonneg _) h_le_hyp_12888 hh
  have h1 : ∑ k, (R.prop_fld_288 p.1).b (R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k))
        ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 v X artinGaloisDef_1172)) - ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤
      (R.prop_fld_288 p.1).b (core_arithmetic_prop_lem_1546 Finset.univ fun k =>
          R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k))
        ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 v X artinGaloisDef_1172)) :=
    hS (R.L' p) h_step_hyp_2238 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (fun k => (R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) (fun _ => ArtinGaloisNs846.q) X
      h_card_eq_hyp_66 h_step_hyp_23190 h_eq_hyp_6794 _ hvol hT
  have h2 := abs_le_lem_1150 (R.prop_fld_288 p.1) (R.IsZmodZmodExistsPred8 X) (core_arithmetic_prop_lem_1546 Finset.univ fun k =>
      R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k)) hvol
  have h2' := (abs_le.1 h2).1
  have has_deriv_eq_lem_62 := hxD ArtinGaloisNs846 R h_step_hyp_41392 p X artinGaloisDef_1172 h_ideal_le_hyp_2
  have h_le_hyp_3858 : 0 ≤ ArtinGaloisNs846.card_le_lem_296 p.1 := by
    rw [h_eq_hyp_4822]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_pos hh hx0).le) (Nat.cast_nonneg _)
  have mvpoly_poly_tot_deg_le_lem_206 := artin_galois_le_of_sqrt_lem h_step_hyp_55622 (by linarith) dist_nonneg h_le_hyp_3858 has_deriv_eq_lem_62 hr
  have hbase : ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) / 8 := by
    rw [h_sum_mem_hyp_72]
    exact artin_galois_le_lem_2482 h_step_hyp_55622 h_step_hyp_59316 h_le_hyp_8398 h_eq_hyp_1520 (by linarith) hI1 (by exact_mod_cast h_le_hyp_3894) hh R.β_eq
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs1858

end
