module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.ArtinGaloisNs736Sqrt2
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGalois876
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGalois2038
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs736
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_3100 (E : SchemesCurvesNs564 L) {m q : ℕ} {a : ConvexMeasureNs884 L} (h : E.ArtinGaloisNs1154 m a q) :
    ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a :=
  ⟨h.1, h.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h.2.2.2.1⟩

theorem artin_galois_mem_lem_1186 (E : SchemesCurvesNs564 L) {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} {X : towerBound → convexMeasureDef_696 E.w.D q}
    (h : E.ArtinGaloisNs1154 m a q) (hX : MatrixLinearNs1134 X) : (E.ℛ.matrix_linear_exists_lem_470 a q X, E.ℛ.matrix_linear_exists_lem_470 a q X) ∈ artinGaloisDef_328 E.ℛ E.g :=
  ⟨m, q, inferInstance, a, a, X, h.1, h.2.1, h.2.2.2.1, h.2.2.2.1, h.2.2.2.2, hX, rfl⟩

theorem artin_galois_mem_lem_1310 (E : SchemesCurvesNs564 L) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y u : E.w.W.M.F) (h : (y, u) ∈ artinGaloisDef_328 E.ℛ E.g) :
    (g • y, g • u) ∈ artinGaloisDef_328 E.ℛ E.g := by
  obtain ⟨m, q, hq, a, a', X, h1, h2, ha, ha', hadm, hX, he⟩ := h
  have hy : y = E.ℛ.matrix_linear_exists_lem_470 a q X := congrArg Prod.fst he
  have hu : u = E.ℛ.matrix_linear_exists_lem_470 a' q X := congrArg Prod.snd he
  refine ⟨m, q, hq, a, a', convex_measure_eq_lem_1760 g X, h1, h2, ha, ha', hadm, hX.convex_measure_eq_lem_1760 g, ?_⟩
  rw [hy, hu, E.ℛ.eqv ⟨h1, h2, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ha⟩ hadm g X hX,
    E.ℛ.eqv ⟨h1, h2, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ha'⟩ hadm g X hX]

theorem ideal_exists_lem : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m q : ℕ) [NeZero q] (a : ConvexMeasureNs884 L) (X : towerBound → convexMeasureDef_696 E.w.D q) {Γ : Type} [Fintype Γ] (T' : towerBound → Γ)
      (z v : E.w.W.M.F), E.ArtinGaloisNs1154 m a q → MatrixLinearNs1134 (fun ω => (X ω, T' ω)) → ConvexMeasureConeNs2 T' z → ConvexMeasureConeNs2 T' v → E.CoreArithmeticNs236 z →
      E.CoreArithmeticNs236 v → tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a q X ⊞₂ z)) (E.S.zmodZmodDef v) ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef z) (E.S.zmodZmodDef v) + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 1, fun E hE m q _ a X Γ _ T' z v h_eq_hyp_5914 hU hz core_arithmetic_eq_lem_15176 hzt hvt => ?_⟩
  obtain ⟨-, h_mem_hyp_1064, h_step_hyp_3590⟩ := hE
  have hX : MatrixLinearNs1134 X := (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X T') from hU).computable_eq_lem_10
  have hfix : ConvexMeasureConeNs2 X (E.ℛ.matrix_linear_exists_lem_470 a q X) := E.ℛ.fix X (artin_galois_prop_lem_3100 E h_eq_hyp_5914) h_eq_hyp_5914.2.2.2.2 hX
  have hap : CoreArithmeticNs1634 E.w.toExt {E.ℛ.matrix_linear_exists_lem_470 a q X} {z, v} := by
    refine ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_prop_lem_2038 (T := X) (T' := T') hU ?_ ?_
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact hfix
    · intro y hy
      rcases hy with hy | hy
      · rw [hy]; exact hz
      · rw [Set.mem_singleton_iff] at hy
        rw [hy]; exact core_arithmetic_eq_lem_15176
  have h_eq_hyp_1326 := E.indep.strip _ _ (artin_galois_mem_lem_1186 E h_eq_hyp_5914 hX) z v hzt.1 hvt.1 hap _
    (inv_nonneg.2 (sq_nonneg _)) hvt.2
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_lt_hyp_1880 : 0 < E.Z ^ k := pow_pos (by linarith) k
  have h_le_hyp_11464 : (1 : ℝ) ≤ E.Z ^ k := one_le_pow₀ (by linarith)
  have val_fld_5822 : E.Z * E.Z ^ k ≤ E.sc.T := by rw [← pow_succ']; exact h_mem_hyp_1064
  have h_le_hyp_14072 : (1 : ℝ) ≤ E.sc.T := by nlinarith
  have h_lt_hyp_1728 : 0 < E.sc.T := by linarith
  have hγ : E.γ ≤ E.sc.T⁻¹ :=
    h_step_hyp_3590.trans (inv_anti₀ h_lt_hyp_1728 (le_self_pow₀ h_le_hyp_14072 (by omega)))
  have h_ne_zero_hyp_318 : E.sc.T ≠ 0 := h_lt_hyp_1728.ne'
  have h3 : 3 * E.sc.T * (E.sc.T ^ 2)⁻¹ = 3 * E.sc.T⁻¹ := by
    field_simp
  have h4 : 4 * E.sc.T⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h_eq_hyp_1048 : E.Z ^ k ≤ E.sc.T / 4 := by
      nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ E.Z by linarith) h_lt_hyp_1880.le]
    calc 4 * E.sc.T⁻¹ = (E.sc.T / 4)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ h_lt_hyp_1880 h_eq_hyp_1048
  linarith

theorem disjoint_exists_lem_14 (k κ : ℕ) {Z s γ : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hs : Z ^ (5 * k + κ + 10) ≤ s) (h_le_hyp_8336 : 0 ≤ γ)
    (hγ : γ ≤ (s ^ 2)⁻¹) :
    ∃ N : ℕ, 1 ≤ N ∧ 2 * N * (Z + Z ^ κ) ≤ s ^ 2 ∧ 2 * (N : ℝ) ≤ s ∧ 2 * N * Z ^ κ ≤ s ∧
      Z / Real.sqrt N + 4 * N * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ (Z ^ k)⁻¹ := by
  have val_fld_588 : (1 : ℝ) ≤ Z := by linarith
  have h_diff_hyp : (0 : ℝ) < Z := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Z ^ k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Z ^ κ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = A ^ 2 * Z ^ 4 := ⟨_, rfl⟩
  rw [← hA, ← hB]
  have hA1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ val_fld_588
  have hB1 : 1 ≤ B := by rw [hB]; exact one_le_pow₀ val_fld_588
  have h_ne_zero_hyp_1368 : 0 < A := by linarith
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1) (one_le_pow₀ val_fld_588)
  have h_ne_zero_hyp_1822 : A ^ 5 * B * Z ^ 10 ≤ s := by
    have e : Z ^ (5 * k + κ + 10) = A ^ 5 * B * Z ^ 10 := by rw [hA, hB]; ring
    rw [← e]; exact hs
  have h_step_hyp_11636 : 80 ≤ B * Z ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hB1 (sq_nonneg Z)]
  have hK1 : 80 * (A * M ^ 2) ≤ s :=
    calc 80 * (A * M ^ 2) = 80 * (A ^ 5 * Z ^ 8) := by rw [hM]; ring
      _ ≤ (B * Z ^ 2) * (A ^ 5 * Z ^ 8) := mul_le_mul_of_nonneg_right h_step_hyp_11636 (by positivity)
      _ = A ^ 5 * B * Z ^ 10 := by ring
      _ ≤ s := h_ne_zero_hyp_1822
  have h_le_hyp_14328 : 8 ≤ A ^ 3 * Z ^ 5 := by
    have h1 : 1 ≤ A ^ 3 := one_le_pow₀ hA1
    have h2 : Z ≤ Z ^ 5 := le_self_pow₀ val_fld_588 (by norm_num)
    nlinarith
  have h_le_hyp_7512 : 0 ≤ M * Z * B := mul_nonneg (mul_nonneg (by linarith) h_diff_hyp.le) (by linarith)
  have hK2 : 8 * (M * Z * B) ≤ s :=
    calc 8 * (M * Z * B) ≤ (A ^ 3 * Z ^ 5) * (M * Z * B) := mul_le_mul_of_nonneg_right h_le_hyp_14328 h_le_hyp_7512
      _ = A ^ 5 * B * Z ^ 10 := by rw [hM]; ring
      _ ≤ s := h_ne_zero_hyp_1822
  have h_le_hyp_5442 : 1 ≤ Z * B := one_le_mul_of_one_le_of_one_le val_fld_588 hB1
  have h_le_hyp_2158 : M ≤ M * Z * B := by nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_5442 (show 0 ≤ M by linarith)]
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨N, h_step_hyp_57466⟩ : ∃ N : ℕ, N = ⌈M⌉₊ := ⟨_, rfl⟩
  have hMN : M ≤ N := by rw [h_step_hyp_57466]; exact Nat.le_ceil M
  have hNM : (N : ℝ) ≤ 2 * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith)
    rw [← h_step_hyp_57466] at this
    linarith
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have val_fld_4070 : (0 : ℝ) < N := by linarith
  refine ⟨N, hN1, ?_, by linarith, ?_, ?_⟩
  · have h_disjoint_hyp_40 : Z + B ≤ 2 * (Z * B) := by nlinarith
    calc 2 * (N : ℝ) * (Z + B) ≤ 2 * (2 *     M) * (2 * (Z * B)) :=
          mul_le_mul (by linarith) h_disjoint_hyp_40 (by linarith) (by linarith)
      _ = 8 * (M * Z * B) := by ring
      _ ≤ s := hK2
      _ ≤ s ^ 2 := by nlinarith
  · have h1 : 2 * (N : ℝ) * B ≤ 2 * (2 * M) * B := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : M * B ≤ M * Z * B := by nlinarith [mul_le_mul_of_nonneg_left val_fld_588 (show 0 ≤ M * B by nlinarith)]
    linarith
  · have h_sqrt_le_hyp_88 : A * Z ^ 2 ≤ Real.sqrt N := by
      have h : (A * Z ^ 2) ^ 2 ≤ (N : ℝ) := by
        rw [show (A * Z ^ 2) ^ 2 = M by rw [hM]; ring]; exact hMN
      calc A * Z ^ 2 = Real.sqrt ((A * Z ^ 2) ^ 2) := (Real.sqrt_sq (mul_nonneg h_ne_zero_hyp_1368.le (sq_nonneg Z))).symm
        _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h
    have hr0 : 0 < Real.sqrt N := lt_of_lt_of_le (mul_pos h_ne_zero_hyp_1368 (by positivity)) h_sqrt_le_hyp_88
    have hinv : 0 ≤ (2 * A)⁻¹ := inv_nonneg.2 (by linarith)
    have h4 : Z / Real.sqrt N ≤ (2 * A)⁻¹ := by
      rw [div_le_iff₀ hr0]
      calc Z ≤ (2 * A)⁻¹ * (A * Z ^ 2) := by
            rw [show (2 * A)⁻¹ * (A * Z ^ 2) = Z ^ 2 / 2 by field_simp]
            nlinarith
        _ ≤ (2 * A)⁻¹ * Real.sqrt N := mul_le_mul_of_nonneg_left h_sqrt_le_hyp_88 hinv
    have matrix_linear_exists_lem_1318 : 0 < (s ^ 2)⁻¹ := by positivity
    have hg : γ + 4 * N * (s ^ 2)⁻¹ ≤ 9 * M * (s ^ 2)⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_right hNM matrix_linear_exists_lem_1318.le, mul_le_mul_of_nonneg_right hM1 matrix_linear_exists_lem_1318.le]
    have hg0 : 0 ≤ γ + 4 * N * (s ^ 2)⁻¹ := by positivity
    have h_ne_zero_hyp_1574 : (N : ℝ) * (γ + 4 * N * (s ^ 2)⁻¹) ≤ (5 * M / s) ^ 2 :=
      calc (N : ℝ) * (γ + 4 * N * (s ^ 2)⁻¹) ≤ (2 * M) * (9 * M * (s ^ 2)⁻¹) :=
            mul_le_mul hNM hg hg0 (by linarith)
        _ = 18 * (M ^ 2 * (s ^ 2)⁻¹) := by ring
        _ ≤ 25 * (M ^ 2 * (s ^ 2)⁻¹) := by nlinarith [mul_nonneg (sq_nonneg M) matrix_linear_exists_lem_1318.le]
        _ = (5 * M / s) ^ 2 := by field_simp; ring
    have hsq : Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ 5 * M / s :=
      calc Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ Real.sqrt ((5 * M / s) ^ 2) := Real.sqrt_le_sqrt h_ne_zero_hyp_1574
        _ = 5 * M / s := Real.sqrt_sq (div_nonneg (by linarith) hs0.le)
    have h_eq_hyp_5498 : 40 * M ^ 2 / s ≤ (2 * A)⁻¹ := by
      rw [div_le_iff₀ hs0]
      calc 40 * M ^ 2 = (2 * A)⁻¹ * (80 * (A * M ^ 2)) := by field_simp; ring
        _ ≤ (2 * A)⁻¹ * s := mul_le_mul_of_nonneg_left hK1 hinv
    have h5 : 4 * (N : ℝ) * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ (2 * A)⁻¹ :=
      calc 4 * (N : ℝ) * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ 4 * (2 * M) * (5 * M / s) :=
            mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by linarith)
        _ = 40 * M ^ 2 / s := by ring
        _ ≤ (2 * A)⁻¹ := h_eq_hyp_5498
    have e : (2 * A)⁻¹ + (2 * A)⁻¹ = A⁻¹ := by field_simp; ring
    linarith

theorem sqrt_eq_zero_lem : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m q : ℕ) [NeZero q] (a : ConvexMeasureNs884 L) (X : towerBound → convexMeasureDef_696 E.w.D q) {Γ : Type} [Fintype Γ] (T' : towerBound → Γ)
      (z : E.w.W.M.F) (v : E.S.R.F), E.ArtinGaloisNs1154 m a q → MatrixLinearNs1134 (fun ω => (X ω, T' ω)) → ConvexMeasureConeNs2 T' z → ConvexMeasureConeNs2 T' v →
      z.integrable_integral_eq_of_tendsto_lem = 0 → norm_integral_eq_of_measurable_lem z ≤ E.Z ^ κ → PolynomialRingsNs1660 E.w.toExt (E.Z ^ κ * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a q X ⊞₂ z)) v ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef z) v + norm_integral_eq_of_measurable_lem v * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := sqrt_prop_lem_2 (L := L)
  obtain ⟨c₂, hc₂⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.artin_galois_le_lem_2974 (L := L)
  refine ⟨max (max c₁ c₂) (10 * k + 2 * κ + 20),
    fun E hE m q _ a X Γ _ T' z v h_eq_hyp_5914 hU hz core_arithmetic_eq_lem_15176 h_step_hyp_21172 h_mem_hyp_3560 h_mem_hyp_2100 => ?_⟩
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (by omega)
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (by omega)
  obtain ⟨-, h_mem_hyp_1064, h_step_hyp_3590⟩ := hE
  have hX : MatrixLinearNs1134 X := (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X T') from hU).computable_eq_lem_10
  have core_arithmetic_prop_lem_2528 := artin_galois_prop_lem_3100 E h_eq_hyp_5914
  have hfix : ConvexMeasureConeNs2 X (E.ℛ.matrix_linear_exists_lem_470 a q X) := E.ℛ.fix X core_arithmetic_prop_lem_2528 h_eq_hyp_5914.2.2.2.2 hX
  have h_le_hyp_5110 : ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 a q X) := E.ℛ.coreArithmeticDef_824 X core_arithmetic_prop_lem_2528 h_eq_hyp_5914.2.2.2.2 hX
  have h_le_hyp_2508 := hc₁ E h_step_hyp_23638 m q a X h_eq_hyp_5914 hX
  have h_le_hyp_15308 := hc₂ E h_step_hyp_29610 m q a X h_eq_hyp_5914 hX
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have h_eq_hyp_786 : 0 ≤ norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X) := dist_nonneg
  have hny : norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X) ≤ E.Z := by nlinarith
  have hT : E.Z ^ (10 * k + 2 * κ + 20) ≤ E.sc.T := (pow_le_pow_right₀ val_fld_588 (by omega)).trans h_mem_hyp_1064
  have val_fld_5822 : 1 ≤ E.sc.T := (one_le_pow₀ val_fld_588).trans hT
  have h_lt_hyp_1728 : 0 < E.sc.T := by linarith
  have h_ne_zero_hyp_318 : E.sc.T ≠ 0 := h_lt_hyp_1728.ne'
  have hss : Real.sqrt E.sc.T ^ 2 = E.sc.T := Real.sq_sqrt h_lt_hyp_1728.le
  have hs : E.Z ^ (5 * k + κ + 10) ≤ Real.sqrt E.sc.T :=
    calc E.Z ^ (5 * k + κ + 10) = Real.sqrt ((E.Z ^ (5 * k + κ + 10)) ^ 2) :=
          (Real.sqrt_sq (pow_nonneg (by linarith) _)).symm
      _ ≤ Real.sqrt E.sc.T := Real.sqrt_le_sqrt (by
          rw [← pow_mul, show (5 * k + κ + 10) * 2 = 10 * k + 2 * κ + 20 by ring]; exact hT)
  have hγ : E.γ ≤ (Real.sqrt E.sc.T ^ 2)⁻¹ := by
    rw [hss]
    exact h_step_hyp_3590.trans (inv_anti₀ h_lt_hyp_1728 (le_self_pow₀ val_fld_5822 (by omega)))
  obtain ⟨N, hN1, h_card_lt_hyp, h_step_hyp_18246, h_step_hyp_4192, h_sum_hyp_8⟩ := disjoint_exists_lem_14 k κ IsConvexMeasureExistsPred82 hs E.val_fld_704.le hγ
  rw [hss] at h_card_lt_hyp h_sum_hyp_8
  have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨γ', hγ'⟩ : ∃ g : ℝ, g = E.γ + 4 * N * E.sc.T⁻¹ := ⟨_, rfl⟩
  rw [← hγ'] at h_sum_hyp_8
  have h_le_hyp_13506 : 0 ≤ 4 * (N : ℝ) * E.sc.T⁻¹ := mul_nonneg (by positivity) (inv_nonneg.2 h_lt_hyp_1728.le)
  have h_le_hyp_14758 : 0 ≤ γ' := by rw [hγ']; linarith [E.val_fld_704]
  have hS' : Indep E.S (artinGaloisDef_328 E.ℛ E.g) (E.g.β * E.Z).toNNReal E.sc.T γ' :=
    ArtinDedekindLSeries.Indep.mono E.S E.indep subset_rfl (by rw [hγ']; linarith)
  have ho : (E.sc.T ^ 2)⁻¹ ≤ γ' / (4 * N * E.sc.T) := by
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) val_fld_4070) h_lt_hyp_1728)]
    have e : (E.sc.T ^ 2)⁻¹ * (4 * N * E.sc.T) = 4 * N * E.sc.T⁻¹ := by field_simp <;> ring
    rw [e, hγ']
    linarith [E.val_fld_704]
  have h_le_hyp_14658 : (E.sc.T ^ 3)⁻¹ ≤ (E.sc.T ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  have hr : ∀ r : ℝ, 0 ≤ r → 2 * N * r ≤ Real.sqrt E.sc.T →
      r * Real.sqrt E.sc.T ≤ E.sc.T / (2 * N) := by
    intro r hr0 h
    rw [le_div_iff₀ (mul_pos (by norm_num) val_fld_4070)]
    have hs0 : 0 ≤ Real.sqrt E.sc.T := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h hs0]
  have h_step_hyp_29616 : PolynomialRingsNs1660 E.w.toExt (E.sc.T / (2 * N)) (γ' / (4 * N * E.sc.T)) (E.ℛ.matrix_linear_exists_lem_470 a q X) := by
    obtain ⟨y', h1, h2⟩ := h_le_hyp_2508
    refine ⟨y', h1.mono ?_, h2.trans (h_le_hyp_14658.trans ho)⟩
    have := hr 1 (by norm_num) (by linarith)
    simpa using this
  have h_step_hyp_2924 : PolynomialRingsNs1660 E.w.toExt (E.sc.T / (2 * N)) (γ' / (4 * N * E.sc.T)) z := by
    obtain ⟨z', h1, h2⟩ := h_mem_hyp_2100
    exact ⟨z', h1.mono (hr _ (pow_nonneg (by linarith) _) h_step_hyp_4192), h2.trans ho⟩
  have h_eq_hyp_5988 : 2 * (N : ℝ) * (norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X) + norm_integral_eq_of_measurable_lem z) ≤ E.sc.T := by
    have : 2 * (N : ℝ) * (norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X) + norm_integral_eq_of_measurable_lem z) ≤ 2 * N * (E.Z + E.Z ^ κ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h_eq_hyp_1326 := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_prop_lem_876 E.S hS' (artin_galois_mem_lem_1310 E) (artin_galois_mem_lem_1186 E h_eq_hyp_5914 hX) h_le_hyp_5110
    (T := X) (T' := T') hU hfix hz h_step_hyp_21172 v core_arithmetic_eq_lem_15176 N hN1 h_le_hyp_14758 h_eq_hyp_5988 h_step_hyp_29616 h_step_hyp_2924
  have abs_sum_le_lem_246 : 0 ≤ norm_integral_eq_of_measurable_lem v := dist_nonneg
  have polynomial_rings_eq_lem_3176 : norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X) / Real.sqrt N ≤ E.Z / Real.sqrt N :=
    div_le_div_of_nonneg_right hny (Real.sqrt_nonneg _)
  have h_step_hyp_30420 : norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X) / Real.sqrt N + 4 * N * Real.sqrt (N * γ') ≤ (E.Z ^ k)⁻¹ := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_30420 abs_sum_le_lem_246]

end ArtinDedekindLSeries.ArtinGaloisNs736

end

