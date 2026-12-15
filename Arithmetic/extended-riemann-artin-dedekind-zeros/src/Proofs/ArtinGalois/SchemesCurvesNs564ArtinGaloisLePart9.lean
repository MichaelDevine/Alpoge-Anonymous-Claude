module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart110
public import Proofs.ArtinGalois.SchemesCurvesNs564Star
public import Proofs.ArtinGalois.SchemesCurvesNs564IdealNormIdeal
public import Proofs.CoreArithmetic.CoreArithmeticNs2344AbsLe872
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisStruct138
public import Proofs.ArtinGalois.SchemesCurvesNs564MvpolyPoly18
public import Proofs.ArtinGalois.ArtinGaloisNs2056PrimeExists
public import Proofs.ArtinGalois.ArtinGaloisNs2056ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2056CardLe798
public import Proofs.ArtinGalois.ArtinGaloisNs2056SumMem732
public import Proofs.ArtinGalois.ArtinGaloisNs2056CoreArithmeticEq
public import Proofs.ArtinGalois.SchemesCurvesNs564SumMem1200
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_1028 {K Z T : ℝ} {k n₀ M k₀ : ℕ} (hK : K ≤ n₀) (hK1 : 1 ≤ K) (IsConvexMeasureExistsPred82 : 2 ≤ Z)
    (hk₀ : k₀ = 8 * (k + n₀ + M * n₀) + 1) (hT : Z ^ k₀ ≤ T) :
    K * (Z ^ M) ^ K * ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (Z ^ k)⁻¹ := by
  set B := k + n₀ + M * n₀ with hB
  have h_diff_hyp : 0 < Z := by linarith
  have val_fld_588 : 1 ≤ Z := by linarith
  have matrix_linear_eq_lem_8390 : 0 < Z ^ k₀ := pow_pos h_diff_hyp _
  have hs : (Z ^ k₀)⁻¹ + T⁻¹ ≤ ((Z ^ B) ^ 8)⁻¹ := by
    have h1 : T⁻¹ ≤ (Z ^ k₀)⁻¹ := inv_anti₀ matrix_linear_eq_lem_8390 hT
    have h2 : 2 * (Z ^ B) ^ 8 ≤ Z ^ k₀ := by
      rw [hk₀, ← pow_mul, pow_succ, mul_comm B 8]
      exact by nlinarith [pow_pos h_diff_hyp (8 * B)]
    have h3 : 0 < (Z ^ B) ^ 8 := by positivity
    calc (Z ^ k₀)⁻¹ + T⁻¹ ≤ 2 * (Z ^ k₀)⁻¹ := by linarith
      _ ≤ ((Z ^ B) ^ 8)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ matrix_linear_eq_lem_8390, inv_mul_eq_div, le_div_iff₀ h3]; linarith
  have hs0 : 0 ≤ (Z ^ k₀)⁻¹ + T⁻¹ := by
    have : 0 < T := lt_of_lt_of_le matrix_linear_eq_lem_8390 hT
    positivity
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (Z ^ B)⁻¹ := by
    calc ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (((Z ^ B)⁻¹) ^ 8) ^ ((1 : ℝ) / 8) := by
          rw [inv_pow]; exact Real.rpow_le_rpow hs0 hs (by norm_num)
      _ = (Z ^ B)⁻¹ := by
          rw [show ((1 : ℝ) / 8) = ((8 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  have h_ne_hyp_420 : K ≤ Z ^ n₀ := by
    have h1 : (n₀ : ℝ) ≤ 2 ^ n₀ := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (2 : ℝ) ^ n₀ ≤ Z ^ n₀ := pow_le_pow_left₀ (by norm_num) IsConvexMeasureExistsPred82 _
    linarith
  have h_mem_hyp_158 : (Z ^ M) ^ K ≤ Z ^ (M * n₀) := by
    calc (Z ^ M) ^ K ≤ (Z ^ M) ^ (n₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ val_fld_588) hK
      _ = Z ^ (M * n₀) := by rw [Real.rpow_natCast, ← pow_mul]
  have hK0 : 0 ≤ K := by linarith
  have h_le_hyp_218 : 0 ≤ (Z ^ M) ^ K := Real.rpow_nonneg (by positivity) _
  calc K * (Z ^ M) ^ K * ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8)
      ≤ Z ^ n₀ * Z ^ (M * n₀) * (Z ^ B)⁻¹ := by
        apply mul_le_mul (mul_le_mul h_ne_hyp_420 h_mem_hyp_158 h_le_hyp_218 (by positivity)) witt_subspace_prop_of_mvpoly_poly_lem_138 (Real.rpow_nonneg hs0 _) (by positivity)
    _ = (Z ^ k)⁻¹ := by
        rw [hB, pow_add, pow_add]
        field_simp

set_option maxHeartbeats 800000 in
open Classical in
theorem card_le_lem_126 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → ArtinGaloisNs950 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.CoreArithmeticNs114 m r₁ F → E.CoreArithmeticNs114 m r₂ F' → E.IsArtinGaloisNeZeroPred16 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.SchemesCurvesNs40 m (r₁ + r₂) Q →
      E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, ConvexMeasureNs1540 E.w E.sc m (q z)) → E.IsArtinGaloisPropPred54 X → j₁ < E.CoreArithmeticNs2718 → j₂ < E.CoreArithmeticNs2718 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
      E.artinGaloisDef_130 F F' t q X ≤
        E.artinGaloisDef_130 F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨K, hK1, hK⟩ := ArtinGaloisNs66.abelian_heights_eq_lem_24 (L := L)
  obtain ⟨matrixDef_284, hR⟩ := card_ne_lem_26 hH κ
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := inj_card_exists_lem (L := L)
  obtain ⟨artinGaloisDef_1328, hL⟩ := ArtinGaloisNs2056.prime_exists_lem hH κ
  obtain ⟨matrixDef_390, hM⟩ := ArtinGaloisNs2056.core_arithmetic_exists_lem_1016 hH κ
  obtain ⟨cS, hS⟩ := ArtinGaloisNs2056.card_le_lem_798 hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  obtain ⟨mvpoly_poly_eq_lem_1628, hP⟩ := ArtinGaloisNs2056.card_le_lem_682 hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  obtain ⟨cN, hN⟩ := ArtinGaloisNs2056.core_arithmetic_eq_lem_8050 hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  refine ⟨matrixDef_284 + mvpoly_poly_coeff_le_lem_92 + artinGaloisDef_1328 + matrixDef_390 + cS + mvpoly_poly_eq_lem_1628 + cN + (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1) + 10 * (2 * κ + 8),
    fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_mem_hyp_2948 hmn hr hF hF' h_mem_hyp_672 hxy htx h_step_hyp_46168 hle hQ hS1
    hS2 val_fld_1558 h_ideal_hyp_46 hqz h_step_hyp_14174 matrix_eq_zero_lem_168 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30
  set n₀ := ⌈K⌉₊ with hn₀
  set M := 2 * κ + 8 with hM'
  set k₀ := 8 * (k + n₀ + M * n₀) + 1 with hk₀
  have h_step_hyp_2238 : ∀ c' : ℕ, c' ≤ matrixDef_284 + mvpoly_poly_coeff_le_lem_92 + artinGaloisDef_1328 + matrixDef_390 + cS + mvpoly_poly_eq_lem_1628 + cN + k₀ + 10 * M → E.ConvexMeasureSitesNs2 c' := fun _ h => hE.mono h
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZ2
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  obtain ⟨C, _, _, c₀, v₁, ul, combinatorics_graph_mem_of_abs_lem_2, h_step_hyp_49774, h_step_hyp_40406, h_step_hyp_23234, hinj, h_inj_hyp_128, hneg, h_eventually_hyp_108, h_step_hyp_7268⟩ :=
    hC E (h_step_hyp_2238 mvpoly_poly_coeff_le_lem_92 (by omega)) τ τ' det_exists_lem_30
  have hi : i + 1 ≤ r₁ := by have h := (hle x).1; rw [htx] at h; exact h
  have hj : j + 1 ≤ r₂ := by have h := (hle x).2; rw [htx] at h; exact h
  have hbF : ∀ n, n ≤ r₁ → ∀ σ j', F n σ j' ≤ m := fun n hn σ j' => hF.2.2 n hn σ j'
  have h_mem_hyp_2494 : ∀ n, n ≤ r₂ → ∀ σ j', F' n σ j' ≤ m := fun n hn σ j' => hF'.2.2 n hn σ j'
  have h_eq_hyp_5914 : ∀ (f : ArtinGaloisNs950 L) (z : ι), (∀ σ j', f σ j' ≤ m) → E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred f) (q z) :=
    fun f z hf => E.artin_galois_prop_lem_2568 f hf hm1 hmn h_mem_hyp_2948 (h_step_hyp_14174 z)
  have h_step_hyp_43136 : E.SchemesCurvesNs40 m 0 Q := by
    obtain ⟨h1, h2, h3⟩ := hS1
    refine ⟨h1, le_trans ?_ h2, h3⟩
    have : 0 < E.P := E.p.1.P.prop.pos
    simp only [pow_zero, one_mul]
    exact Nat.le_mul_of_pos_left _ (pow_pos this _)
  obtain ⟨D, hDX, h_step_hyp_3816, h_step_hyp_25774, h_step_hyp_41866, h_step_hyp_50410, h_step_hyp_32778, h_le_hyp_12514, h_le_hyp_1440, h_step_hyp_25100, h_step_hyp_20990, hDF, h_step_hyp_31360, h_step_hyp_33958, h_step_hyp_9468, h_step_hyp_24680, h_step_hyp_25976⟩ :=
    hR E (h_step_hyp_2238 matrixDef_284 (by omega)) m i F (fun z => E.IsSubmoduleIffPred (F (t z).1)) x y Q q X τ j₁ C c₀ ul ∅ hcard hm1 h_mem_hyp_2948 hmn hxy
      hj₁ hFi (hbF (i + 1) hi) (by simp only [htx]) (by simp only [h_step_hyp_46168]) hQ h_ideal_hyp_46 hqz h_step_hyp_43136
      (fun z => h_eq_hyp_5914 _ z (hbF _ (hle z).1)) (by simp only [h_step_hyp_46168]; exact h_eq_hyp_5914 _ x (hbF i (by omega)))
      (by simp only [htx]; exact h_eq_hyp_5914 _ y (hbF (i + 1) hi)) matrix_eq_zero_lem_168 (by simp) combinatorics_graph_mem_of_abs_lem_2 h_step_hyp_40406 h_step_hyp_23234 hinj hneg h_step_hyp_7268
  obtain ⟨G, hGX, h_step_hyp_59642, h_step_hyp_50240, h_step_hyp_23808, h_step_hyp_5438, h_step_hyp_11264, h_step_hyp_52654, h_step_hyp_54808, h_step_hyp_17732, h_step_hyp_12488, h_le_hyp_14450, h_step_hyp_9384, h_step_hyp_21036, h_step_hyp_48060, h_step_hyp_13216, h_step_hyp_32400⟩ :=
    hR E (h_step_hyp_2238 matrixDef_284 (by omega)) m j F' (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y Q q X τ' j₂ C c₀ ul ∅ hcard hm1 h_mem_hyp_2948 hmn
      hxy hj₂ h_le_hyp_7938 (h_mem_hyp_2494 (j + 1) hj) (by simp only [htx]) (by simp only [h_step_hyp_46168]) hQ h_ideal_hyp_46 hqz h_step_hyp_43136
      (fun z => h_eq_hyp_5914 _ z (h_mem_hyp_2494 _ (hle z).2)) (by simp only [h_step_hyp_46168]; exact h_eq_hyp_5914 _ x (h_mem_hyp_2494 j (by omega)))
      (by simp only [htx]; exact h_eq_hyp_5914 _ y (h_mem_hyp_2494 (j + 1) hj)) matrix_eq_zero_lem_168 (by simp) combinatorics_graph_mem_of_abs_lem_2 h_step_hyp_40406 h_step_hyp_23234 h_inj_hyp_128 h_eventually_hyp_108 h_step_hyp_7268
  obtain ⟨b, b', coreArithmeticDef_2740, h_mem_hyp_874, h_eventually_hyp_104, hPb, h_le_hyp_7020, h_step_hyp_28624, h_le_hyp_2090, hβ, h_lt_hyp_1032, h_le_hyp_3008, h_le_hyp_6070⟩ :=
    hL E (h_step_hyp_2238 artinGaloisDef_1328 (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_mem_hyp_2948 hmn hr hF hF' h_mem_hyp_672 hxy htx h_step_hyp_46168
      hle hQ hS1 hS2 val_fld_1558 h_ideal_hyp_46 hqz h_step_hyp_14174 matrix_eq_zero_lem_168 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30
  obtain ⟨h_ne_zero_hyp_1144, h_cont_hyp_126⟩ :=
    hM E (h_step_hyp_2238 matrixDef_390 (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_mem_hyp_2948 hmn hr hF hF' h_mem_hyp_672 hxy htx h_step_hyp_46168
      hle hQ hS1 hS2 val_fld_1558 h_ideal_hyp_46 hqz h_step_hyp_14174 matrix_eq_zero_lem_168 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30
  have hst :=
    hS E (h_step_hyp_2238 cS (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_mem_hyp_2948 hmn hr hF hF' h_mem_hyp_672 hxy htx h_step_hyp_46168
      hle hQ hS1 hS2 val_fld_1558 h_ideal_hyp_46 hqz h_step_hyp_14174 matrix_eq_zero_lem_168 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30
  obtain ⟨prop_fld_2348, coreArithmeticDef_1150, mvpolyPolyIdealDef_20, h_step_hyp_21742, polynomial_rings_eq_lem_6492, h_step_hyp_10454, h_card_subset_hyp_2, h_card_subset_hyp, h_step_hyp_37722, h_step_hyp_39328, h_step_hyp_33242, h_step_hyp_11408, h_step_hyp_25984, h_step_hyp_27766, h_step_hyp_19212, h_step_hyp_31868⟩ :=
    hP E (h_step_hyp_2238 mvpoly_poly_eq_lem_1628 (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_mem_hyp_2948 hmn hr hF hF' h_mem_hyp_672 hxy htx h_step_hyp_46168
      hle hQ hS1 hS2 val_fld_1558 h_ideal_hyp_46 hqz h_step_hyp_14174 matrix_eq_zero_lem_168 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30
  obtain ⟨h_step_hyp_30832, hny, h_eq_hyp_2426, h_step_hyp_47290, h_step_hyp_20690, h_step_hyp_5722, h_step_hyp_25012, h_step_hyp_33850, h_le_hyp_4530, h_eq_hyp_7292, h_eq_hyp_744, h_abs_sum_hyp_2⟩ :=
    hN E (h_step_hyp_2238 cN (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_mem_hyp_2948 hmn hr hF hF' h_mem_hyp_672 hxy htx h_step_hyp_46168
      hle hQ hS1 hS2 val_fld_1558 h_ideal_hyp_46 hqz h_step_hyp_14174 matrix_eq_zero_lem_168 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30
  have hx0 : (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => ul c₀ * E.w.artinGaloisDef_1058 1 (X y) o)) = X := by
    rw [combinatorics_graph_mem_of_abs_lem_2, h_ne_zero_hyp_1144, Function.update_eq_self]
  have h_le_hyp_7458 : (1 : ℝ) ≤ E.Z ^ M := one_le_pow₀ val_fld_588
  have h_le_hyp_11548 : E.Z ^ 5 ≤ E.Z ^ M := pow_le_pow_right₀ val_fld_588 (by omega)
  have h_le_hyp_14548 : E.Z ^ 3 ≤ E.Z ^ M := pow_le_pow_right₀ val_fld_588 (by omega)
  have h_le_hyp_11114 : E.Z ^ 2 ≤ E.Z ^ M := pow_le_pow_right₀ val_fld_588 (by omega)
  have h_prod_le_hyp_14 : E.Z ≤ E.Z ^ M := by simpa using pow_le_pow_right₀ val_fld_588 (show 1 ≤ M by omega)
  have h_mem_hyp_2734 : E.Z ^ k₀ ≤ E.sc.T := (h_step_hyp_2238 k₀ (by omega)).2.1
  have h_ne_zero_hyp_2010 : E.Z ^ (10 * M) ≤ E.sc.T := (h_step_hyp_2238 (10 * M) (by omega)).2.1
  let Q' : ArtinGaloisNs66.ArtinGaloisNs2042 E.w (CoreArithmeticNs3364.depth E.sc m) E.g E.matrixDef_284 (ArtinGaloisStruct138 x y) (∀ z : ArtinGaloisStruct138 x y, convexMeasureDef_696 E.w.D (q z.1))
      (convexMeasureDef_696 E.w.D (q y)) (q x) (IsArtinGaloisEqPred1138 q x y) C E.S :=
    { D := D
      E := G
      X_eq := hGX.trans hDX.symm
      witt_subspace_eq_lem_2884 := h_step_hyp_59642.trans h_step_hyp_3816.symm
      val_fld_5640 := h_step_hyp_50240.trans h_step_hyp_25774.symm
      val_fld_4746 := h_step_hyp_12488.trans h_step_hyp_20990.symm
      val_fld_5774 := h_step_hyp_17732.trans h_step_hyp_25100.symm
      val_fld_2194 := h_step_hyp_50410
      val_fld_1142 := h_step_hyp_5438
      b := b
      b' := b'
      node := by rw [h_step_hyp_32778, h_step_hyp_11264]; exact coreArithmeticDef_2740
      wide := by rw [h_le_hyp_12514, h_le_hyp_1440, h_step_hyp_52654, h_step_hyp_54808, ← h_step_hyp_40406]; exact h_mem_hyp_874
      IsMatrixLePred24 := by rw [h_le_hyp_12514, h_le_hyp_1440, h_step_hyp_52654, h_step_hyp_54808]; exact h_eventually_hyp_104
      xs := fun v => E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q
        (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => ul v * E.w.artinGaloisDef_1058 1 (X y) o))
      prop_fld_620 := fun v => by rw [h_step_hyp_20990]; exact h_step_hyp_24680 (ul v) (h_step_hyp_7268 v)
      us := fun v => E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q
        (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => ul v * E.w.artinGaloisDef_1058 1 (X y) o))
      prop_fld_1694 := fun v => by rw [h_step_hyp_20990]; exact h_step_hyp_13216 (ul v) (h_step_hyp_7268 v)
      artin_galois_eq_lem_6740 := fun v => by rw [h_step_hyp_25100]; exact ((h_cont_hyp_126 (ul v)).1).trans ((h_cont_hyp_126 (ul c₀)).1).symm
      artin_galois_eq_lem_10364 := fun v => by rw [h_step_hyp_25100]; exact ((h_cont_hyp_126 (ul v)).2.1).trans ((h_cont_hyp_126 (ul c₀)).2.1).symm
      integral_eq_lem_164 := fun v => by rw [h_step_hyp_25100]; exact ((h_cont_hyp_126 (ul v)).2.2).trans ((h_cont_hyp_126 (ul c₀)).2.2).symm
      u' := E.artinGaloisDef_332 (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y) q X
      val_fld_6248 := h_step_hyp_32400
      v₁ := v₁
      val_fld_6330 := (E.Z ^ k₀)⁻¹
      prop_fld_2312 := by positivity
      val_fld_172 := by
        show tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 _ q _)) (E.S.CoreArithmeticNs2796 G.MatrixLinearNs2022.X) ≤ _
        rw [hGX, h_step_hyp_21036, h_step_hyp_49774]; exact hst
      prop_fld_2348 := prop_fld_2348
      coreArithmeticDef_1150 := coreArithmeticDef_1150
      val_fld_3818 := by rw [hDX]; exact mvpolyPolyIdealDef_20
      val_fld_2640 := h_step_hyp_21742
      val_fld_5578 := by rw [h_step_hyp_3816]; exact polynomial_rings_eq_lem_6492
      val_fld_68 := h_step_hyp_10454
      val_fld_1122 := by rw [hDX]; exact h_card_subset_hyp_2
      val_fld_6132 := by rw [h_step_hyp_3816]; exact h_card_subset_hyp
      val_fld_2110 := by rw [hDX, h_step_hyp_25100]; show FilteredRingGrading.WittSubspacePointsNs4 _ _ (E.artinGaloisDef_332 _ q _); rw [hx0]; exact h_step_hyp_37722
      val_fld_3876 := by rw [hDX]; exact h_step_hyp_39328
      val_fld_1112 := by rw [h_step_hyp_3816, h_step_hyp_25100]; show FilteredRingGrading.WittSubspacePointsNs4 _ _ (E.artinGaloisDef_332 _ q _); rw [hx0]; exact h_step_hyp_33242
      val_fld_1846 := by rw [h_step_hyp_3816]; exact h_step_hyp_11408
      val_fld_2914 := by rw [hDX, h_step_hyp_25100, h_step_hyp_31360]; show tensorLiouvilleDef_126 (E.artinGaloisDef_332 _ q _) _ ≤ _; rw [hx0]; exact h_step_hyp_25984
      val_fld_3462 := by rw [h_step_hyp_3816, h_step_hyp_25100, h_step_hyp_33958]; show tensorLiouvilleDef_126 (E.artinGaloisDef_332 _ q _) _ ≤ _; rw [hx0]; exact h_step_hyp_27766
      val_fld_4876 := by rw [hDX, h_step_hyp_21036]; exact h_step_hyp_19212
      val_fld_3084 := by rw [h_step_hyp_3816, h_step_hyp_9384]; exact h_step_hyp_31868
      abs_le_lem_2392 := by rw [h_step_hyp_25100]; show |norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef _) ^ 2 - norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 _ q _)) ^ 2| ≤ _; rw [hx0]; exact h_step_hyp_30832
      MvpolyPolyStruct30 := E.Z ^ M
      prop_fld_1400 := h_le_hyp_7458
      sum_le_lem_802 := ⟨by rw [h_le_hyp_1440]; nlinarith, by rw [h_step_hyp_54808]; nlinarith⟩
      val_fld_5628 := ⟨by
          rw [h_le_hyp_1440]
          have h0 : 0 ≤ E.expDef_24 j₁ * Real.exp E.artinGaloisDef_610 := by unfold SchemesCurvesNs564.expDef_24; positivity
          calc ((E.p.1.P : ℕ) : ℝ) ^ b * (E.expDef_24 j₁ * Real.exp E.artinGaloisDef_610) ≤ E.Z ^ 3 * (E.g.β * E.Z ^ 2) :=
                mul_le_mul hPb h_step_hyp_28624 h0 (by positivity)
            _ = E.g.β * E.Z ^ 5 := by ring
            _ ≤ E.g.β * E.Z ^ M := mul_le_mul_of_nonneg_left h_le_hyp_11548 hβ, by
          rw [h_step_hyp_54808]
          have h0 : 0 ≤ E.expDef_24 j₂ * Real.exp E.artinGaloisDef_610 := by unfold SchemesCurvesNs564.expDef_24; positivity
          calc ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.expDef_24 j₂ * Real.exp E.artinGaloisDef_610) ≤ E.Z ^ 3 * (E.g.β * E.Z ^ 2) :=
                mul_le_mul h_le_hyp_7020 h_le_hyp_2090 h0 (by positivity)
            _ = E.g.β * E.Z ^ 5 := by ring
            _ ≤ E.g.β * E.Z ^ M := mul_le_mul_of_nonneg_left h_le_hyp_11548 hβ⟩
      pow_le := ⟨le_trans hPb (le_trans h_le_hyp_14548 (by simpa using pow_le_pow_right₀ h_le_hyp_7458 (show 1 ≤ 3 by norm_num))),
        le_trans h_le_hyp_7020 (le_trans h_le_hyp_14548 (by simpa using pow_le_pow_right₀ h_le_hyp_7458 (show 1 ≤ 3 by norm_num)))⟩
      abs_le_lem_2132 := ⟨by rw [h_step_hyp_25100]; show norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 _ q _)) ^ 2 ≤ _; rw [hx0]; exact hny,
        by rw [h_step_hyp_25100]; show norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 _ q _)) ^ 2 ≤ _; rw [hx0]; exact h_eq_hyp_2426, h_step_hyp_47290⟩
      prop_fld_1314 := le_trans h_le_hyp_3008 h_prod_le_hyp_14
      convex_measure_le_lem_2342 := h_le_hyp_6070
      convex_measure_le_lem_568 := ⟨by
          rw [h_step_hyp_9468]; show sumDef_566 m (E.IsSubmoduleIffPred (F (t x).1)) + _ ≤ _; rw [htx]; exact h_step_hyp_25012,
        by rw [h_step_hyp_33958]; exact h_eq_hyp_7292, by rw [h_step_hyp_31360]; exact h_le_hyp_4530, by
          rw [h_step_hyp_48060]; show sumDef_566 m (E.IsSubmoduleIffPred (F' (t x).2)) + _ ≤ _; rw [htx]; exact h_step_hyp_33850,
        by rw [h_step_hyp_21036]; exact h_abs_sum_hyp_2,
        by rw [h_step_hyp_9384]; exact h_eq_hyp_744⟩
      prop_fld_2062 := by
        show E.Z ^ M ≤ E.sc.T ^ ((1 : ℝ) / 10)
        calc E.Z ^ M = ((E.Z ^ M) ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ :=
              (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
          _ ≤ E.sc.T ^ ((1 : ℝ) / 10) := by
              rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
              exact Real.rpow_le_rpow (by positivity) (by rw [← pow_mul, mul_comm]; exact h_ne_zero_hyp_2010) (by positivity)
      matrix_linear_eq_lem_3124 := ⟨by rw [hDX]; exact h_step_hyp_20690, by rw [h_step_hyp_3816]; exact h_step_hyp_5722⟩ }
  have hcmp : tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => ul c₀ * E.w.artinGaloisDef_1058 1 (X y) o)))) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => ul c₀ * E.w.artinGaloisDef_1058 1 (X y) o)))) ≤
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => ul c₀ * E.w.artinGaloisDef_1058 1 (X y) o)))) (E.S.zmodZmodDef (E.artinGaloisDef_332 (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y) q X)) +
        K * (E.Z ^ M) ^ K * ((E.Z ^ k₀)⁻¹ + E.sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
    rw [← h_step_hyp_25100]
    exact hK E.w (CoreArithmeticNs3364.depth E.sc m) E.g E.matrixDef_284 (ArtinGaloisStruct138 x y) _ _ (q x) (IsArtinGaloisEqPred1138 q x y) C E.cp E.p E.S Q'
  rw [hx0] at hcmp
  have h_sum_hyp_8 := artin_galois_le_lem_1028 (K := K) (T := E.sc.T) (k := k) (M := M) (Nat.le_ceil K) hK1 hZ2 rfl h_mem_hyp_2734
  have core_arithmetic_eq_lem_1284 : (fun z => E.IsSubmoduleIffPred (F ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).1)) =
      (fun z => E.IsSubmoduleIffPred (F (t z).1)) := by
    funext z
    by_cases hzy : z = y
    · subst hzy; simp [h_step_hyp_46168]
    · by_cases hzx : z = x
      · subst hzx; simp [Function.update_apply, hzy, htx]
      · simp [Function.update_apply, hzy, hzx]
  have polynomial_rings_eq_lem_2624 : (fun z => E.IsSubmoduleIffPred (F' ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).2)) =
      IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y := by
    funext z
    unfold IsArtinGaloisExistsPred22
    by_cases hzy : z = y
    · subst hzy; simp [Function.update_apply, Ne.symm hxy, htx]
    · by_cases hzx : z = x
      · subst hzx; simp [Function.update_apply, hzy, h_step_hyp_46168]
      · simp [Function.update_apply, hzy, hzx]
  unfold SchemesCurvesNs564.artinGaloisDef_130
  rw [core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624]
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
