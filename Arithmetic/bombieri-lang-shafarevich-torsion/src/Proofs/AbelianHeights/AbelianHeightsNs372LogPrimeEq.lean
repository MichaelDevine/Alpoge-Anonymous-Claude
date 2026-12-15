import Proofs.CoreArithmetic.MatrixLinearNs184CoreArithmetic3606

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AbelianHeightsNs372
open MatrixLinearNs184 MatrixLinearNs184.AbelianHeightsNs16 MatrixLinearNs184.M Polynomial NumberField Module Height Filter Topology
open scoped Classical

def IsLogPrimeEqPred (de : ℕ) : ℕ := (4 * de + 1) * (4 * de + 2)

theorem log_height_abs_ne_zero_lem (de : ℕ) : (1 : ℝ) ≤ IsLogPrimeEqPred de := by
  exact_mod_cast Nat.mul_pos (by omega : 0 < 4 * de + 1) (by omega : 0 < 4 * de + 2)

theorem submodule_le_of_witt_mvpoly_lem {de : ℕ} (hde : 1 ≤ de) (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) (v : Fin 2 → K)
    (core_arithmetic_eq_lem_15176 : v ≠ 0) : |logHeight (f.arithmeticAction v) - de * logHeight v| ≤ IsLogPrimeEqPred de * matrix_linear_le_lem_4 f := by
  have h4 := C.core_arithmetic_eq_lem_1946
  have h0 := coeff_eq_lem_802
  obtain ⟨n, rfl⟩ : ∃ n, de = n + 1 := ⟨de - 1, by omega⟩
  rw [show (IsLogPrimeEqPred (n + 1) : ℝ) = (4 * (n : ℝ) + 5) ^ 2 + 4 * n + 5 by rw [IsLogPrimeEqPred]; push_cast; ring]
  have hL := sum_le_lem_4 h4 h0 n f v core_arithmetic_eq_lem_15176
  have hU := IsAbsPropPred h0 n f v core_arithmetic_eq_lem_15176
  have h_lt_hyp_1466 : 0 ≤ logHeightMvpolyPolyDef (n + 1) ![f.F, f.G] := logHeight_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ K := by positivity
  have log_height_finrank_log_le_lem_8 : AbelianHeightsNs16.matrix_linear_le_lem_4 f = finrank ℚ K + logHeightMvpolyPolyDef (n + 1) ![f.F, f.G] := rfl
  have val_fld_1682 : Real.log (((n : ℝ) + 1) * 2) ≤ ((n : ℝ) + 1) * 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := by positivity
  rw [log_height_finrank_log_le_lem_8, abs_le]
  push_cast
  constructor
  · nlinarith [mul_nonneg core_arithmetic_exists_lem_828 core_arithmetic_le_lem_1142, mul_nonneg h_lt_hyp_1466 core_arithmetic_le_lem_1142, mul_nonneg core_arithmetic_exists_lem_828 (mul_nonneg core_arithmetic_le_lem_1142 core_arithmetic_le_lem_1142),
      mul_nonneg h_lt_hyp_1466 (mul_nonneg core_arithmetic_le_lem_1142 core_arithmetic_le_lem_1142), mul_le_mul_of_nonneg_left val_fld_1682 core_arithmetic_exists_lem_828]
  · nlinarith [mul_nonneg core_arithmetic_exists_lem_828 core_arithmetic_le_lem_1142, mul_nonneg h_lt_hyp_1466 core_arithmetic_le_lem_1142, mul_nonneg core_arithmetic_exists_lem_828 (mul_nonneg core_arithmetic_le_lem_1142 core_arithmetic_le_lem_1142),
      mul_nonneg h_lt_hyp_1466 (mul_nonneg core_arithmetic_le_lem_1142 core_arithmetic_le_lem_1142), mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 core_arithmetic_exists_lem_828]

def CoreArithmeticNs134 (de : ℕ) (C : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de)
  (v : Fin 2 → K), v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.arithmeticAction^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (core_arithmetic_eq_lem_15176 f v)) ∧
    0 ≤ core_arithmetic_eq_lem_15176 f v ∧ |core_arithmetic_eq_lem_15176 f v - logHeight v| ≤ C * matrix_linear_le_lem_4 f ∧ core_arithmetic_eq_lem_15176 f (f.arithmeticAction v) = de * core_arithmetic_eq_lem_15176 f v ∧
    (∀ c : K, c ≠ 0 → core_arithmetic_eq_lem_15176 f (c • v) = core_arithmetic_eq_lem_15176 f v) ∧ core_arithmetic_eq_lem_15176 f (mvpolyPolyMatrixDef_112 (IsAbelianHeightsExistsPred68 v)) = core_arithmetic_eq_lem_15176 f v

theorem witt_subspace_eq_of_mvpoly_poly_lem_350 {de : ℕ} (hde : 2 ≤ de) : CoreArithmeticNs134 de (IsLogPrimeEqPred de) := by
  have m0 := coeff_eq_lem_802
  have log_sum_prod_exists_lem := submodule_le_of_witt_mvpoly_lem (de := de) (by omega)
  rw [← max_eq_left (log_height_abs_ne_zero_lem de)]
  generalize (IsLogPrimeEqPred de : ℝ) = C at log_sum_prod_exists_lem
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  have CoreArithmeticNs646 : (0 : ℝ) < de := by linarith
  intro K _ _ f
  obtain ⟨-, -, -, -, -, -, -, ne, matrix_linear_le_lem_2338⟩ := m0 K de f
  have it : ∀ v, v ≠ 0 → ∀ n, f.arithmeticAction^[n] v ≠ 0 := fun v core_arithmetic_eq_lem_15176 n => by
    induction n with
    | zero => exact core_arithmetic_eq_lem_15176
    | succ n ih => rw [Function.iterate_succ_apply']; exact ne _ ih
  have s0 : 0 ≤ matrix_linear_le_lem_4 f := add_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _)
  have constantZero : 0 ≤ max C 1 * matrix_linear_le_lem_4 f := by positivity
  have step : ∀ v, v ≠ 0 → ∀ n : ℕ, dist (logHeight (f.arithmeticAction^[n] v) / (de : ℝ) ^ n)
      (logHeight (f.arithmeticAction^[n + 1] v) / (de : ℝ) ^ (n + 1)) ≤ max C 1 * matrix_linear_le_lem_4 f / 2 / 2 ^ n := fun v core_arithmetic_eq_lem_15176 n => by
    have h := (log_sum_prod_exists_lem K f _ (it v core_arithmetic_eq_lem_15176 n)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) s0)
    rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', show logHeight (f.arithmeticAction (f.arithmeticAction^[n] v)) / (de : ℝ) ^ (n + 1) -
      logHeight (f.arithmeticAction^[n] v) / (de : ℝ) ^ n = (logHeight (f.arithmeticAction (f.arithmeticAction^[n] v)) - de * logHeight (f.arithmeticAction^[n] v)) /
        (de : ℝ) ^ (n + 1) by field_simp; ring, abs_div, abs_of_pos (pow_pos CoreArithmeticNs646 _), div_div, ← pow_succ']
    exact div_le_div₀ constantZero h (by positivity) (pow_le_pow_left₀ zero_le_two D2 _)
  have lim : ∀ v, v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.arithmeticAction^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (core_arithmetic_eq_lem_15176 f v)) :=
    fun v core_arithmetic_eq_lem_15176 => (cauchySeq_of_le_geometric_two (step v core_arithmetic_eq_lem_15176)).tendsto_limUnder
  have scale : ∀ v (c : K), c ≠ 0 → core_arithmetic_eq_lem_15176 f (c • v) = core_arithmetic_eq_lem_15176 f v := fun v c hc => by
    have : ∀ n, ∃ c' : K, c' ≠ 0 ∧ f.arithmeticAction^[n] (c • v) = c' • f.arithmeticAction^[n] v := fun n => by
      induction n with
      | zero => exact ⟨c, hc, rfl⟩
      | succ n ih =>
        obtain ⟨c', h', e⟩ := ih
        exact ⟨c' ^ de, pow_ne_zero _ h', by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, matrix_linear_le_lem_2338]⟩
    unfold core_arithmetic_eq_lem_15176
    congr 1
    funext n
    obtain ⟨c', h', e⟩ := this n
    rw [e, logHeight_smul_eq_logHeight _ h']
  intro v h0
  refine ⟨lim v h0, ge_of_tendsto' (lim v h0) fun n => div_nonneg (logHeight_nonneg _) (by positivity), ?_, ?_,
    scale v, ?_⟩
  · have := dist_le_of_le_geometric_two_of_tendsto₀ (step v h0) (lim v h0)
    rwa [dist_comm, Real.dist_eq, Function.iterate_zero_apply, pow_zero, div_one] at this
  · refine tendsto_nhds_unique (lim _ (ne v h0)) ?_
    refine ((((tendsto_add_atTop_iff_nat 1).2 (lim v h0))).const_mul (de : ℝ)).congr fun n => ?_
    rw [Function.iterate_succ_apply, pow_succ]
    field_simp
  · obtain ⟨c, hc, e⟩ := ArtinGaloisNs1088.artin_galois_ne_zero_lem_280 h0
    rw [e, scale v c hc]

theorem abelian_heights_eq_lem_2442 {de : ℕ} (hde : 2 ≤ de) : ConvexMeasureNs848 de (4 * IsLogPrimeEqPred de) := by
  have t := core_arithmetic_prop_lem_3606
  have m0 := t.m0
  have val_fld_5106 := t.val_fld_5106
  have val_fld_2816 := t.val_fld_2816 m0
  have val_fld_4224 := t.val_fld_4224
  have val_fld_4850 := t.val_fld_4850 m0 t.m1 (t.abelian_heights_eq_lem_2914 m0 (t.log_sum_prod_exists_lem core_arithmetic_prop_lem_616.combinatoricsGraphDef_634 m0))
  have h3 := witt_subspace_eq_of_mvpoly_poly_lem_350 hde
  have val_fld_1626 := log_height_abs_ne_zero_lem de
  generalize (IsLogPrimeEqPred de : ℝ) = MatrixLinearNs1582 at h3 val_fld_1626
  have fac : ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) (v : Fin 2 → K), v ≠ 0 →
      0 ≤ AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f v ∧ |AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f v - logHeight v| ≤ MatrixLinearNs1582 * AbelianHeightsNs16.matrix_linear_le_lem_4 f ∧ AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f (f.arithmeticAction v) = de * AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f v :=
    fun K _ _ f v core_arithmetic_eq_lem_15176 => ⟨(h3 K f v core_arithmetic_eq_lem_15176).2.1, (h3 K f v core_arithmetic_eq_lem_15176).2.2.1, (h3 K f v core_arithmetic_eq_lem_15176).2.2.2.1⟩
  have coeff_ne_zero_of_val_lem : ∀ (K : Type) [Field K] (f : AbelianHeightsNs180 K de) (v : Fin 2 → K), v ≠ 0 → f.arithmeticAction v ≠ 0 :=
    fun K _ f => (m0 K de f).2.2.2.2.2.2.2.1
  have h_step_hyp_27962 : ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de), 0 ≤ AbelianHeightsNs16.matrix_linear_le_lem_4 f := by
    intro K _ _ f
    unfold AbelianHeightsNs16.matrix_linear_le_lem_4 logHeightMvpolyPolyDef
    have := logHeight_nonneg (mvpolyPolyDef_92 de ![f.F, f.G])
    positivity
  intro K _ _ f U hU
  have h_det_mem_hyp : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  refine ⟨fun i hi => abs_prop_of_log_height_lem val_fld_5106 val_fld_2816 hde f MatrixLinearNs1582 _ (coeff_ne_zero_of_val_lem K f) (fac K f) (by linarith) i hi, ?_⟩
  intro P i₀ i₁ J X hs₀ hs₁ hE hX L _ _ s
  obtain ⟨g, hlift⟩ := val_fld_4224 K L s de f
  obtain ⟨log_height_finrank_log_le_lem_8, -, hvs⟩ := val_fld_4850 de hde K L s f g hlift
  obtain ⟨g', hg'⟩ := val_fld_5106 L de J g
  obtain ⟨h_eq_hyp_4996, h_step_hyp_19510, hcop, htop, -, -, h_step_hyp_44702, -, -⟩ := m0 L (de ^ J) g'
  have h_finrank_le_hyp_120 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hUg : 4 * MatrixLinearNs1582 * AbelianHeightsNs16.matrix_linear_le_lem_4 g ≤ U * finrank ℚ L := by
    have h : (finrank ℚ K : ℝ) * (4 * MatrixLinearNs1582 * AbelianHeightsNs16.matrix_linear_le_lem_4 g) ≤ finrank ℚ K * (U * finrank ℚ L) := by
      calc (finrank ℚ K : ℝ) * (4 * MatrixLinearNs1582 * AbelianHeightsNs16.matrix_linear_le_lem_4 g) = 4 * MatrixLinearNs1582 * (finrank ℚ K * AbelianHeightsNs16.matrix_linear_le_lem_4 g) := by ring
        _ = 4 * MatrixLinearNs1582 * (finrank ℚ L * AbelianHeightsNs16.matrix_linear_le_lem_4 f) := by rw [log_height_finrank_log_le_lem_8]
        _ = finrank ℚ L * (4 * MatrixLinearNs1582 * AbelianHeightsNs16.matrix_linear_le_lem_4 f) := by ring
        _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hU h_finrank_le_hyp_120.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h h_det_mem_hyp
  have val_fld_2826 : 1 ≤ de ^ J := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hB₁, hB₀⟩ := abelian_heights_ne_zero_of_coprime_coeff_lem_2 (AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.F) (AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.G) (de ^ J) val_fld_2826 hcop htop
  have h_eq_hyp_9808 := fac L g
  have h_step_hyp_28920 := abelian_heights_ne_zero_lem_278 g (coeff_ne_zero_of_val_lem L g) (fun v core_arithmetic_eq_lem_15176 => (h_eq_hyp_9808 v core_arithmetic_eq_lem_15176).2.2)
  have hi₀ : 1 ≤ i₀ := by
    rcases Nat.eq_zero_or_pos i₀ with h | h
    · exfalso
      have h1 := P.hm
      have h2 := P.prop_fld_212
      rw [hs₀, h, pow_zero, one_pow] at h1
      omega
    · exact h
  have hi₁ : 1 ≤ i₁ := by
    rcases Nat.eq_zero_or_pos i₁ with h | h
    · exfalso
      have h1 := P.hs₁
      have h2 := P.prop_fld_212
      rw [hs₁, h, pow_zero] at h1
      omega
    · exact h
  have h_eq_hyp_3800 := h_step_hyp_27962 L g
  refine ⟨⟨fun x => AbelianHeightsNs16.core_arithmetic_eq_lem_15176 g ![x, 1], fun x => (h_eq_hyp_9808 _ (abelian_heights_ne_zero_lem_360 x)).1, fun x => ?_,
    AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.F, AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.G, by rw [hE]; exact h_eq_hyp_4996, by rw [hE]; exact h_step_hyp_19510, hB₁, hB₀,
    fun x hx => ?_, ?_, ?_⟩, ?_⟩
  ·
    show |AbelianHeightsNs16.core_arithmetic_eq_lem_15176 g ![x, 1] - logHeight₁ x| ≤ U * finrank ℚ L
    rw [logHeight₁_eq_logHeight]
    have h := (h_eq_hyp_9808 _ (abelian_heights_ne_zero_lem_360 x)).2.1
    nlinarith
  ·
    have hw : (![(AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.F).eval x, (AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.G).eval x] : Fin 2 → L) ≠ 0 := fun h =>
      hx (by simpa using congrFun h 1)
    have e1 : (![(AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.F).eval x / (AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.G).eval x, 1] : Fin 2 → L) =
        ((AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.G).eval x)⁻¹ • ![(AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.F).eval x, (AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.G).eval x] := by
      funext i
      fin_cases i
      · simp [div_eq_inv_mul]
      · simp [hx]
    show AbelianHeightsNs16.core_arithmetic_eq_lem_15176 g ![(AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.F).eval x / (AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.G).eval x, 1] = (P.E : ℝ) * AbelianHeightsNs16.core_arithmetic_eq_lem_15176 g ![x, 1]
    rw [e1, (h3 L g _ hw).2.2.2.2.1 _ (inv_ne_zero hx), ← h_step_hyp_44702, hg', (h_step_hyp_28920 J _ (abelian_heights_ne_zero_lem_360 x)).2, hE]
    push_cast
    ring
  ·
    show ConvexMeasureNs1754 (U * finrank ℚ L) P.s₀ {x | (P.s₀ : ℝ) * AbelianHeightsNs16.core_arithmetic_eq_lem_15176 g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₀]
    exact abs_prop_of_log_height_lem val_fld_5106 val_fld_2816 hde g MatrixLinearNs1582 _ (coeff_ne_zero_of_val_lem L g) h_eq_hyp_9808 hUg i₀ hi₀
  ·
    show ConvexMeasureNs1754 (U * finrank ℚ L) P.s₁ {x | (P.s₁ : ℝ) * AbelianHeightsNs16.core_arithmetic_eq_lem_15176 g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₁]
    exact abs_prop_of_log_height_lem val_fld_5106 val_fld_2816 hde g MatrixLinearNs1582 _ (coeff_ne_zero_of_val_lem L g) h_eq_hyp_9808 hUg i₁ hi₁
  ·
    intro x hx
    obtain ⟨hx1, hxh⟩ := hX x hx
    obtain ⟨h_eq_hyp_9068, core_arithmetic_le_of_exp_norm_lem⟩ := hvs ![x, 1] (abelian_heights_ne_zero_lem_360 x)
    have sum_eq_lem_1098 : (fun i => s ((![x, 1] : Fin 2 → K) i)) = ![s x, 1] := by
      funext i
      fin_cases i <;> simp
    rw [sum_eq_lem_1098] at h_eq_hyp_9068 core_arithmetic_le_of_exp_norm_lem
    obtain ⟨c, hc, h_exp_le_hyp_16⟩ := core_arithmetic_le_of_exp_norm_lem J
    have hB : (![(AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.F).eval (s x), (AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.G).eval (s x)] : Fin 2 → L) =
        c • fun i => s (f.arithmeticAction^[J] ![x, 1] i) := by
      rw [← h_step_hyp_44702, hg', h_exp_le_hyp_16]
    have hb1 := congrFun hB 1
    have polynomial_rings_eq_lem_496 := congrFun hB 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at polynomial_rings_eq_lem_496 hb1
    refine ⟨?_, ?_, ?_⟩
    · show (AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.G).eval (s x) ≠ 0
      rw [hb1]
      exact mul_ne_zero hc ((_root_.map_ne_zero s).mpr hx1)
    · show s (f.arithmeticAction^[J] ![x, 1] 0 / f.arithmeticAction^[J] ![x, 1] 1) =
        (AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.F).eval (s x) / (AbelianHeightsNs16.mvpolyPolyIdealDef_66 g'.G).eval (s x)
      rw [polynomial_rings_eq_lem_496, hb1, map_div₀, mul_div_mul_left _ _ hc]
    · show (P.E : ℝ) * P.s₀ * AbelianHeightsNs16.core_arithmetic_eq_lem_15176 g ![s x, 1] ≤ U * finrank ℚ L
      have h : (finrank ℚ K : ℝ) * ((P.E : ℝ) * P.s₀ * AbelianHeightsNs16.core_arithmetic_eq_lem_15176 g ![s x, 1]) ≤
          finrank ℚ K * (U * finrank ℚ L) := by
        calc _ = (P.E : ℝ) * P.s₀ * (finrank ℚ K * AbelianHeightsNs16.core_arithmetic_eq_lem_15176 g ![s x, 1]) := by ring
          _ = (P.E : ℝ) * P.s₀ * (finrank ℚ L * AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f ![x, 1]) := by rw [h_eq_hyp_9068]
          _ = finrank ℚ L * ((P.E : ℝ) * P.s₀ * AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f ![x, 1]) := by ring
          _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hxh         h_finrank_le_hyp_120.le
          _ = _ := by ring
      exact le_of_mul_le_mul_left h h_det_mem_hyp

end AbelianHeightsNs372
