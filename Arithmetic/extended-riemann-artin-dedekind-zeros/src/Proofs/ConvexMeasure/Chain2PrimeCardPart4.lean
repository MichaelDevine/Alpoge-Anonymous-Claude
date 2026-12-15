module
public import Proofs.ConvexMeasure.Chain2ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart50
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Chain2
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ} (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem primeCardDef {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, CoreArithmeticNs6 d n C₀ j a c → CoreArithmeticNs128 d n C₀ j a' C' := by
  obtain ⟨r, b, hloc⟩ := zmod_eventually_lem_8 n h₀ (a' + 1)
  refine ⟨b + a' + 3 + r, fun c => ?_⟩
  obtain ⟨C₁, h_step_hyp_35970⟩ := zmod_eventually_lem_10 (n := n) hA h₀ r 3 c (by norm_num)
  refine ⟨C₁, fun h => ?_⟩
  filter_upwards [convex_measure_lt_lem_328, h, h_step_hyp_35970, core_arithmetic_eq_of_prime_lem_4 (n := n) hA h₀ 4, hloc, zmod_lt_lem_32 n h₀, convex_measure_le_lem_1438 n h₀,
    convex_measure_eventually_lem_138 (b + a' + 3), convex_measure_eventually_lem_138 (b + 1), convex_measure_le_lem_2824 3 (a' + 1), convex_measure_le_lem_3066 1 C₁]
    with s hs h h_step_hyp_35970 hcop hloc hper small one one' convexMeasureDef_126 matrix_eq_zero_lem_168 𝒮
  set q := s.matrix_linear_le_lem_4 n C₀ (ex n j + 1)
  set q' := s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)
  set e := s.coreArithmeticDef_1504 (b + a' + 3)
  have hl := hs.tendsto_eventually_lem_46
  obtain ⟨l, y, hy, convexMeasureDef_102⟩ := h 𝒮
  obtain ⟨yo, hyo⟩ := convex_measure_eq_lem_6072 convexMeasureDef_102
  obtain ⟨l', hl'⟩ := convex_measure_exists_lem_464 q' (val_iff_lem_8 q l)
  obtain ⟨B, hBX, val_fld_1154⟩ := polynomial_rings_exists_lem_66 (s.convex_measure_le_lem_1610 n C₀ _) (s.convex_measure_le_lem_1610 n C₀ _) hl'
  have hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_50 q l) (artinGaloisDef_50 q' l')) :=
    hBX ▸ val_fld_1154 ▸ B.deriv_norm_eventually_lem (s.convex_measure_le_lem_1610 n C₀ _) (s.convex_measure_le_lem_1610 n C₀ _)
  obtain ⟨hX, hX', hi⟩ := convex_measure_iff_lem_102.1 hu
  have hW : MatrixLinearNs1134 (mvpolyPolyDef_12 (artinGaloisDef_50 q l) (core_arithmetic_iff_lem_206 (artinGaloisDef_50 q' l'))) :=
    zmod_eq_lem_600 hX (hi.mono (fun _ _ e => e) fun _ _ e => by simp only [core_arithmetic_iff_lem_206, e])
  obtain ⟨w, hw, sum_ne_zero_of_abs_lem⟩ := h_step_hyp_35970 𝒮 (artinGaloisDef_50 q' l') (mvpolyPolyDef_12 (artinGaloisDef_50 q l) (core_arithmetic_iff_lem_206 (artinGaloisDef_50 q' l'))) y
    (fun p => yo p (artinGaloisDef_50 q l)) hX'.1 hW (small _ (combinatorics_graph_le_lem_722 n j)) hy
  have hcop := hcop 𝒮 w _ _ (fun p => absDef_484 (artinGaloisDef_50 q' l') (s.rho r • yo p (artinGaloisDef_50 q l) ⊞₂
    s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W (mvpolyPolyDef_12 (artinGaloisDef_50 q l) (core_arithmetic_iff_lem_206 (artinGaloisDef_50 q' l')))))
    hw le_rfl (by linarith [hs.log_eventually_lem_26])
  refine ⟨l', w, hw, ((hyo.core_arithmetic_eq_lem_264 sum_ne_zero_of_abs_lem).core_arithmetic_eq_lem_264 hcop).mono ?_ fun p hp => ?_⟩
  · linarith [hs.convex_measure_le_lem_3740 (show a' + 1 ≤ b + a' + 3 + r by omega), hs.convex_measure_le_lem_452 a', hs.convex_measure_lt_lem_126 (a' + 1),
      hs.convex_measure_le_lem_3056 (show 1 ≤ 4 by omega)]
  obtain ⟨⟨⟨h_coeff_eq_hyp_48, h_step_hyp_14604, matrix_exists_lem_224⟩, abs_lt_lem_58⟩, hpr⟩ := hp
  have tr : s.t ^ r * dist (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (yo p (artinGaloisDef_50 q l))) ≤ e * s.lam := by
    refine (mul_le_mul_of_nonneg_left matrix_exists_lem_224 (pow_nonneg hs.convex_measure_le_lem_750.le r)).trans_eq ?_
    rw [← mul_assoc, hs.convex_measure_le_lem_1402]
  have matrix_linear_eq_lem_13958 := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_3740 (show b ≤ b + a' + 3 + r by omega)) hl.le
  have ea' := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_3740 (show b + 1 ≤ b + a' + 3 + r by omega)) hl.le
  have artin_galois_le_lem_2990 := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_452 b) hl.le
  have eb' := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_2836 (show b < b + a' + 3 by omega)) hl.le
  have mvpoly_poly_eq_lem_1066 := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_2836 (show a' + 1 < b + a' + 3 by omega)) hl.le
  have core_arithmetic_exists_lem_920 := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_452 a') hl.le
  have matrix_linear_lt_lem_352 := hs.convex_measure_le_lem_3678 4
  obtain ⟨yh, mid, hd⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) (artinGaloisDef_50 q l) (artinGaloisDef_50 q' l')
    (h_coeff_eq_hyp_48.mono matrix_linear_eq_lem_13958)
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ h_coeff_eq_hyp_48 h_step_hyp_14604).mono (by linarith)) hu (by linarith)
  refine ⟨yh, mid.mono (by linarith), fun E hE => ?_⟩
  have := dist_triangle (A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4 (absDef_484 (artinGaloisDef_50 q' l') (s.rho r • yo p (artinGaloisDef_50 q l) ⊞₂
    s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W (mvpolyPolyDef_12 (artinGaloisDef_50 q l) (core_arithmetic_iff_lem_206 (artinGaloisDef_50 q' l')))))) ((𝒮 p).convexMeasureDef_4 (yh E))
  rw [(𝒮 p).prime_iff_lem_38] at this
  linarith [hd E hE]

theorem card_prod_ne_zero_lem {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, CoreArithmeticNs128 d n C₀ j a c → ConvexMeasureNs1472 d n C₀ j a c → WittSubspaceNs66 d n C₀ j a' C' := by
  obtain ⟨b, h4⟩ := convex_measure_le_lem_3466 n h₀ (a' + 1)
  refine ⟨b + a' + 3, fun c => ?_⟩
  obtain ⟨C₁, prod_prop_lem⟩ := convex_measure_le_lem_2242 hA h₀ 5
  obtain ⟨C₂, h_step_hyp_38392⟩ := convex_measure_exists_lem_534 (n := n) hA h₀ 5 (c + C₁ + 2) (by norm_num)
  refine ⟨C₂, fun h3 polynomial_rings_eq_lem_5442 => ?_⟩
  filter_upwards [convex_measure_lt_lem_328, h3, polynomial_rings_eq_lem_5442, prod_prop_lem, h_step_hyp_38392, h4, convex_measure_le_lem_1438 n h₀,
    zmod_prop_lem_40 n h₀, convex_measure_le_lem_174 n h₀,
    convex_measure_le_lem_814 n (C₀ := C₀) (by omega), convex_measure_eventually_lem_138 (b + a' + 3), convex_measure_le_lem_2824 2 (a' + 1), convex_measure_le_lem_3066 1 (c + 1)]
    with s hs h3 polynomial_rings_eq_lem_5442 prod_prop_lem h_step_hyp_38392 h4 small hat h_eq_hyp_5914 hb one convexMeasureDef_126 matrix_eq_zero_lem_168 𝒮
  set q' := s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)
  set a := b + a' + 3
  have hl := hs.tendsto_eventually_lem_46
  obtain ⟨l, y, hy, convexMeasureDef_102⟩ := h3 𝒮
  obtain ⟨l₂, hl₂⟩ := convex_measure_exists_lem_464 (s.matrix_linear_le_lem_4 n C₀ 1) (val_iff_lem_8 q' l)
  obtain ⟨B, rfl, rfl⟩ := polynomial_rings_exists_lem_66 (s.convex_measure_le_lem_1610 n C₀ _) (s.convex_measure_le_lem_1610 n C₀ 1) hl₂
  obtain ⟨G, hG, h_has_deriv_hyp_10⟩ := polynomial_rings_eq_lem_5442 𝒮 (core_arithmetic_iff_lem_206 B.Y) (h_eq_hyp_5914 1 B.val_fld_2586 le_rfl) fun ω =>
    (abs_zmod_le_lem_14 B.Y ω).trans (by exact_mod_cast convex_measure_eventually_lem_94 hb (convex_measure_le_lem_2222 n j))
  have h_eq_hyp_7112 := hG.smul hA s.idealNormIdealDiscrDef_2
  rw [hs.idealNormIdealDiscrDef_2] at h_eq_hyp_7112
  have h₁ : s.lam * (100 * s.t) ≤ s.lam * s.t ^ 2 := mul_le_mul_of_nonneg_left hs.convex_measure_le_lem_3398 hl.le
  have h₂ : 100 * s.lam ≤ s.lam * s.lam := mul_le_mul_of_nonneg_right hs.matrix_linear_mem_of_mvpoly_poly_lem_134 hl.le
  have hc : s.lam ^ c ≤ s.lam ^ (c + 1) := hs.artin_galois_le_of_nat_deg_lem c.le_succ
  obtain ⟨hasDerivDef_8, hzt, -, h_step_hyp_1490⟩ := prod_prop_lem y (s.idealNormIdealDiscrDef_2 • G) _ _ _ _ hy h_eq_hyp_7112 (hs.artin_galois_le_of_nat_deg_lem (by norm_num))
    (by linarith [hs.convex_measure_le_lem_4136, hs.artin_galois_le_of_nat_deg_lem (show 2 ≤ 5 by norm_num)]) (by linarith [hs.convex_measure_le_lem_2644])
    (by rw [← pow_succ']; linarith [hs.convex_measure_le_lem_2644])
  have hQ : ConvexMeasureNs2124 (s.coreArithmeticDef_1504 a) fun p => ∃ z : {z : (𝒮 p).W.M.F // ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z},
      (∃ yh : (towerBound → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F,
        (∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.X) → dist (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (yh E)) ≤ s.coreArithmeticDef_1504 a * s.lam) ∧
        ∀ E₁ E₂, ConvexMeasureNs1482 s E₁ (core_arithmetic_iff_lem_206 B.X) → ConvexMeasureNs1482 s E₂ (core_arithmetic_iff_lem_206 B.Y) →
          dist z.1 (yh E₁ ⊞₂ s.idealNormIdealDiscrDef_2 • (𝒮 p).T.G j E₂) ≤ 4 * (s.coreArithmeticDef_1504 a * s.lam) + 1) ∧
      (s.coreArithmeticDef_1504 a * s.lam ≤ s.coreArithmeticDef_1504 b * s.lam → norm_integral_eq_of_measurable_lem (absDef_564 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z.1)) ≤ s.coreArithmeticDef_1504 b * s.lam →
        norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z.1))) ≤ s.coreArithmeticDef_1504 b * s.lam →
        ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.MatrixLinearNs2568) → dist (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z.1)) ((𝒮 p).T.q j E) ≤
          s.coreArithmeticDef_1504 (a' + 1) * s.lam) :=
    convexMeasureDef_102.mono le_rfl fun p ⟨yh, mid, sum_ne_zero_of_abs_lem⟩ => by
      obtain ⟨z, abelianHeightsDef_16, nz, fin⟩ := h4 p (𝒮 p).W (𝒮 p).T j hj B _ yh mid
      exact ⟨⟨z, abelianHeightsDef_16⟩, ⟨yh, sum_ne_zero_of_abs_lem, nz⟩, fin⟩
  have : ∀ p : PolynomialRingsNs922 C₀ s.J, Nonempty {z : (𝒮 p).W.M.F // ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z} :=
    fun _ => ⟨⟨0, zmod_eventually_lem_12 _⟩⟩
  obtain ⟨coeff_exists_lem_24, h_coeff_ne_hyp⟩ := convex_measure_eq_lem_6072 hQ
  have ht : s.lam ^ c + s.lam * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    rw [← pow_succ']
    linarith [hs.convex_measure_le_lem_766 (show c < c + C₁ + 2 by omega),
      hs.convex_measure_le_lem_766 (show c + 1 < c + C₁ + 2 by omega),
      hs.convex_measure_le_lem_766 (show C₁ < c + C₁ + 2 by omega), hs.convex_measure_le_lem_26 (c + C₁ + 2)]
  have hR : 4 * (s.lam ^ 4 + s.lam * (s.t + 1) + 1) ≤ s.lam ^ 5 := by
    linarith [hs.convex_measure_le_lem_766 (show 4 < 5 by omega), hs.artin_galois_le_of_nat_deg_lem (show 2 ≤ 4 by omega), hs.convex_measure_le_lem_26 4,
      hs.convex_measure_le_lem_4136, h₁, h₂]
  obtain ⟨w, hw, -, -, h_step_hyp_15890⟩ := h_step_hyp_38392 𝒮 B hasDerivDef_8 _ (fun p => (coeff_exists_lem_24 p).1)
    (s.convex_measure_le_lem_1610 n C₀ _) (s.convex_measure_le_lem_1610 n C₀ 1)
    (small _ (combinatorics_graph_le_lem_722 n (j + 1))) (small 1 (by omega)) (hzt.mono le_rfl ht) hR fun p => (coeff_exists_lem_24 p).2
  refine ⟨B.val_fld_4726, w, hw, (((h_coeff_ne_hyp.core_arithmetic_eq_lem_264 h_has_deriv_hyp_10).core_arithmetic_eq_lem_264 h_step_hyp_1490).core_arithmetic_eq_lem_264 h_step_hyp_15890).mono ?_ fun p hp E hE => ?_⟩
  · linarith [hs.convex_measure_le_lem_2836 (show a' + 1 < a by omega), hs.convex_measure_le_lem_452 a',
      hs.convex_measure_lt_lem_126 a, hs.convex_measure_le_lem_3056 (show 1 ≤ 5 by omega)]
  obtain ⟨⟨⟨⟨⟨yh, h_eq_hyp_7082, nz⟩, fin⟩, h_eq_hyp_2620⟩, h_norm_lt_hyp_2⟩, w₁, w₂, w₃⟩ := hp
  obtain ⟨E₁, h_step_hyp_23638⟩ := hat (ex n (j + 1) + 1) B.val_fld_4726 (by omega) p
  obtain ⟨E₂, h_step_hyp_29610⟩ := hat 1 B.val_fld_2586 le_rfl p
  rw [MatrixLinearNs110.convex_measure_eq_lem_6320] at h_norm_lt_hyp_2
  have d₁ := convex_measure_eq_lem_7224 (A.primeDef_126 p.1 y) (s.idealNormIdealDiscrDef_2 • A.primeDef_126 p.1 G) ((𝒮 p).convexMeasureDef_4 (yh E₁))
    (s.idealNormIdealDiscrDef_2 • (𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E₂))
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, hs.idealNormIdealDiscrDef_2] at d₁
  have d₂ := nz E₁ E₂ h_step_hyp_23638 h_step_hyp_29610
  rw [← (𝒮 p).prime_iff_lem_38, ConvexMeasureIncNs.convex_measure_eq_lem_510, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, dist_comm] at d₂
  have d₃ := dist_triangle4 (A.primeDef_126 p.1 hasDerivDef_8) (A.primeDef_126 p.1 y ⊞₂ s.idealNormIdealDiscrDef_2 • A.primeDef_126 p.1 G)
    ((𝒮 p).convexMeasureDef_4 (yh E₁) ⊞₂ s.idealNormIdealDiscrDef_2 • (𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E₂)) ((𝒮 p).convexMeasureDef_4 (coeff_exists_lem_24 p).1)
  have hD := mul_le_mul_of_nonneg_left (h_eq_hyp_2620 E₂ h_step_hyp_29610) hl.le
  have matrix_linear_eq_lem_13958 := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_2836 (show b < a by omega)) hl.le
  have ea' := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_2836 (show a' + 1 < a by omega)) hl.le
  have e₀ : 3 * dist (A.primeDef_126 p.1 hasDerivDef_8) ((𝒮 p).convexMeasureDef_4 (coeff_exists_lem_24 p).1) + 20 ≤ 44 * (s.coreArithmeticDef_1504 a * s.lam) := by
    linarith [h_eq_hyp_7082 E₁ h_step_hyp_23638, hs.convex_measure_le_lem_3678 5]
  have matrixMatrixDef_222 := fin (mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_3740 (show b ≤ a by omega)) hl.le)
    (w₂.trans (by linarith))
    (w₃.trans (by linarith)) _ (hE.convex_measure_eq_lem_1760 (abs_zmod_le_lem_4 (convex_measure_eq_lem_2088 (s.convex_measure_le_lem_1610 n C₀ _) B.val_fld_4726).1) (B.g 6))
  rw [← ((𝒮 p).T.prop_fld_360 j hj).eqv (B.g 6) E hE.1, ← (𝒮 p).prime_iff_lem_38, ConvexMeasureIncNs.convex_measure_eq_lem_6066] at matrixMatrixDef_222
  rw [← _root_.dist_smul (B.g 6)]
  linarith [dist_triangle (B.g 6 • A.primeDef_126 p.1 w)
    ((𝒮 p).convexMeasureDef_4 (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B (coeff_exists_lem_24 p).1)))
    (B.g 6 • (𝒮 p).convexMeasureDef_4 ((𝒮 p).T.q j E)), mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_452 a') hl.le]

theorem zmod_exists_lem_60 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, WittSubspaceNs66 d n C₀ j a c → ConvexMeasureNs1472 d n C₀ (j + 1) a' C' := by
  obtain ⟨r, hloc⟩ := zmod_eventually_lem_6 n h₀ (a' + 1)
  refine ⟨a' + 2 + r, fun c => ?_⟩
  obtain ⟨C₁, h_step_hyp_35970⟩ := zmod_eventually_lem_10 (n := n) hA h₀ r 5 c (by norm_num)
  refine ⟨C₁, fun h => ?_⟩
  filter_upwards [convex_measure_lt_lem_328, h, h_step_hyp_35970, hloc, convex_measure_exists_lem_458 (n := n) hA h₀ 1, prime_le_lem n, convex_measure_le_lem_1438 n h₀,
    convex_measure_le_lem_2824 6 (a' + 1)] with s hs h h_step_hyp_35970 hloc h_step_hyp_26082 hG small convexMeasureDef_126 𝒮 V h_eq_hyp_5914 hV
  set q' := s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)
  have hl := hs.tendsto_eventually_lem_46
  have hj' : j + 1 ≤ n := hj
  obtain ⟨l, y, hy, hlift⟩ := h 𝒮
  obtain ⟨I, hI⟩ := h_eq_hyp_5914.1
  obtain ⟨g, l', hl', hg⟩ := convex_measure_exists_lem_20 q' l I
  have hX := convex_measure_eq_lem_2088 (s.convex_measure_le_lem_1610 n C₀ (ex n (j + 1) + 1)) l'
  have hi : Indep (artinGaloisDef_50 q' l') V :=
    convex_measure_prop_of_disjoint_lem_2 (zmod_le_lem_72 q' l') hI (Finset.disjoint_singleton_left.2 hl')
  have hlift' := hlift.g (fun p => ((𝒮 p).T.prop_fld_360 j hj).eqv)
    (abs_zmod_le_lem_4 (convex_measure_eq_lem_2088 (s.convex_measure_le_lem_1610 n C₀ _) l).1) g
  have hV' : convex_measure_eq_lem_1760 g (core_arithmetic_iff_lem_206 (artinGaloisDef_50 q' l)) = core_arithmetic_iff_lem_206 (artinGaloisDef_50 q' l') := by rw [← hg]; rfl
  rw [hV'] at hlift'
  choose E₀ h_step_hyp_40588 hd using fun p : PolynomialRingsNs922 C₀ s.J =>
    hloc p (𝒮 p).W (𝒮 p).T j hj (artinGaloisDef_50 q' l') V hX hi h_eq_hyp_5914 hV
  obtain ⟨w, hw, sum_ne_zero_of_abs_lem⟩ := h_step_hyp_35970 𝒮 V (mvpolyPolyDef_12 (artinGaloisDef_50 q' l') V) (g • y)
    (fun p => (𝒮 p).T.q j (E₀ p)) h_eq_hyp_5914.1
    (zmod_eq_lem_600 hX hi) (small _ (combinatorics_graph_le_lem_722 n (j + 1))) (hy.g hA g)
  set k := (s.lam⁻¹).toNNReal
  have hk : (k : ℝ) = s.lam⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hl.le)
  have artin_galois_exists_lem_838 : k * s.idealNormIdealDiscrDef_2 = 1 := NNReal.eq
    (by rw [NNReal.coe_mul, hk, hs.idealNormIdealDiscrDef_2, NNReal.coe_one, inv_mul_cancel₀ hl.ne'])
  have lift : ConvexMeasureNs256 𝒮 (s.coreArithmeticDef_1504 (a' + 2 + r) + 2 * s.convexMeasureDef_126 1)
      (s.coreArithmeticDef_1504 (a' + 2) + 3 * s.convexMeasureDef_126 1 + s.coreArithmeticDef_1504 (a' + 1)) (k • w)
      (fun p => (𝒮 p).T.G (j + 1)) V := (hlift'.core_arithmetic_eq_lem_264 sum_ne_zero_of_abs_lem).mono le_rfl fun p ⟨h₁, h₂⟩ E hE => by
    have e₁ : (𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G (j + 1) E) = k • (𝒮 p).convexMeasureDef_4 (s.idealNormIdealDiscrDef_2 • (𝒮 p).T.G (j + 1) E) := by
      rw [ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, smul_smul, artin_galois_exists_lem_838, one_smul]
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, e₁, CoreArithmeticNs3666.convex_measure_eq_zero_lem, hk, inv_mul_le_iff₀ hl]
    have tr : s.t ^ r * dist (A.primeDef_126 p.1 (g • y)) ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.q j (E₀ p))) ≤
        s.coreArithmeticDef_1504 (a' + 2) * s.lam := by
      refine (mul_le_mul_of_nonneg_left (h₁ _ (h_step_hyp_40588 p)) (pow_nonneg hs.convex_measure_le_lem_750.le r)).trans_eq ?_
      rw [← mul_assoc, hs.convex_measure_le_lem_1402]
    have h₃ := hd p E hE
    rw [← (𝒮 p).prime_iff_lem_38] at h₃
    linarith [dist_triangle (A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4 (absDef_484 V (s.rho r • (𝒮 p).T.q j (E₀ p) ⊞₂
      s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W (mvpolyPolyDef_12 (artinGaloisDef_50 q' l') V))))
      ((𝒮 p).convexMeasureDef_4 (s.idealNormIdealDiscrDef_2 • (𝒮 p).T.G (j + 1) E)), hs.convex_measure_eq_lem_3304]
  have e₂ := hs.convex_measure_le_lem_3740 (show a' + 1 ≤ a' + 2 by omega)
  have e₃ := hs.convex_measure_le_lem_3740 (show a' + 1 ≤ a' + 2 + r by omega)
  have e₄ := hs.convex_measure_le_lem_4186 (show 0 < a' + 1 by omega)
  have e₅ := hs.convex_measure_le_lem_452 a'
  have t₁ := hs.convex_measure_le_lem_2670 1
  obtain ⟨y', hy', hl'⟩ := h_step_hyp_26082 𝒮 _ _ _ _ (k • w) _ V
    (fun p E hE => ⟨((𝒮 p).T.prop_fld_1926 (j + 1) hj' E hE).2,
    hG (𝒮 p).T (j + 1) hj' E hE, (((𝒮 p).T.convex_measure_le_lem_3974 (j + 1) hj').coreArithmeticDef_824 E hE).integrable_integral_eq_of_tendsto_lem⟩) h_eq_hyp_5914 (by linarith)
    (by linarith) (hw.smul hA k) lift
  refine ⟨y', hy'.mono le_rfl ?_, hl'.mono (by linarith) (by linarith)⟩
  rw [hk]
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hs.matrix_linear_le_lem_14)

end PlacedTensorLiouville.MatrixLinearNs370.Chain2
