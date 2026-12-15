import Proofs.AbelianHeights.AbelianHeightsNs16DefsAbelianHeightsExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.M
open Polynomial NumberField Height Module

theorem abelian_heights_ne_zero_lem_360 {E : Type} [Field E] (x : E) : (![x, 1] : Fin 2 → E) ≠ 0 := fun h => by
  simpa using congrFun h 1

theorem abelian_heights_ne_zero_lem_278 {K : Type} [Field K] [NumberField K] {de : ℕ} (f : AbelianHeightsNs180 K de)
    (coeff_ne_zero_of_val_lem : ∀ v : Fin 2 → K, v ≠ 0 → f.arithmeticAction v ≠ 0)
    (hmul : ∀ v : Fin 2 → K, v ≠ 0 → AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f (f.arithmeticAction v) = de * AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f v) :
    ∀ (i : ℕ) (v : Fin 2 → K), v ≠ 0 →
      f.arithmeticAction^[i] v ≠ 0 ∧ AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f (f.arithmeticAction^[i] v) = (de : ℝ) ^ i * AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f v := by
  intro i
  induction i with
  | zero => intro v core_arithmetic_eq_lem_15176; simp [core_arithmetic_eq_lem_15176]
  | succ i ih =>
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨h1, h2⟩ := ih v core_arithmetic_eq_lem_15176
    rw [Function.iterate_succ_apply']
    exact ⟨coeff_ne_zero_of_val_lem _ h1, by rw [hmul _ h1, h2, pow_succ]; ring⟩

theorem abs_prop_of_log_height_lem (val_fld_5106 : AbelianHeightsNs16.MatrixLinearNs228) (val_fld_2816 : AbelianHeightsNs16.MatrixLinearNs1010) {K : Type} [Field K] [NumberField K] {de : ℕ}
    (hde : 2 ≤ de) (f : AbelianHeightsNs180 K de) (MatrixLinearNs1582 V : ℝ)
    (coeff_ne_zero_of_val_lem : ∀ v : Fin 2 → K, v ≠ 0 → f.arithmeticAction v ≠ 0)
    (h3 : ∀ v : Fin 2 → K, v ≠ 0 → 0 ≤ AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f v ∧ |AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f v - logHeight v| ≤ MatrixLinearNs1582 * AbelianHeightsNs16.matrix_linear_le_lem_4 f ∧
      AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f (f.arithmeticAction v) = de * AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f v)
    (hV : 4 * MatrixLinearNs1582 * AbelianHeightsNs16.matrix_linear_le_lem_4 f ≤ V) (i : ℕ) (hi : 1 ≤ i) :
    ConvexMeasureNs1754 V (de ^ i) {x : K | ((de ^ i : ℕ) : ℝ) * AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f ![x, 1] ≤ V} := by
  obtain ⟨g, hg⟩ := val_fld_5106 K de i f
  refine val_fld_2816 K (de ^ i) g V _ (Nat.one_le_pow _ _ (by omega)) fun x hx => ?_
  obtain ⟨hn, core_arithmetic_le_of_exp_norm_lem⟩ := abelian_heights_ne_zero_lem_278 f coeff_ne_zero_of_val_lem (fun v core_arithmetic_eq_lem_15176 => (h3 v core_arithmetic_eq_lem_15176).2.2) i _ (abelian_heights_ne_zero_lem_360 x)
  obtain ⟨h0, hab, -⟩ := h3 _ (abelian_heights_ne_zero_lem_360 x)
  obtain ⟨-, hab', -⟩ := h3 _ hn
  rw [hg, logHeight₁_eq_logHeight]
  have hx' : ((de ^ i : ℕ) : ℝ) * AbelianHeightsNs16.core_arithmetic_eq_lem_15176 f ![x, 1] ≤ V := hx
  have h2 : (2 : ℝ) ≤ ((de ^ i : ℕ) : ℝ) := by
    have : 2 ≤ de ^ i := le_trans hde (Nat.le_self_pow (by omega) de)
    exact_mod_cast this
  push_cast at hx' h2
  rw [abs_le] at hab hab'
  rw [core_arithmetic_le_of_exp_norm_lem] at hab'
  nlinarith [mul_le_mul_of_nonneg_right h2 h0]

theorem abelian_heights_ne_zero_of_coprime_coeff_lem_2 {E : Type} [Field E] (A B : E[X]) (N : ℕ) (hN : 1 ≤ N) (hcop : IsCoprime A B)
    (htop : A.coeff N ≠ 0 ∨ B.coeff N ≠ 0) : B ≠ 0 ∧ ∀ c : E, A - C c * B ≠ 0 := by
  have hconst : ∀ p : E[X], IsUnit p → p.coeff N = 0 := fun p hp => by
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hp), coeff_C, if_neg (by omega)]
  refine ⟨fun h => ?_, fun c h => ?_⟩
  · subst h
    have hu : IsUnit A := isCoprime_zero_right.mp hcop
    rcases htop with h | h
    · exact h (hconst A hu)
    · exact h (by simp)
  · have hAB : A = C c * B := sub_eq_zero.mp h
    have hu : IsUnit B := by
      rw [hAB] at hcop
      obtain ⟨u, v, huv⟩ := hcop
      exact isUnit_iff_exists_inv.mpr ⟨u * C c + v, by rw [← huv]; ring⟩
    rcases htop with h' | h'
    · exact h' (by rw [hAB, coeff_C_mul, hconst B hu, mul_zero])
    · exact h' (hconst B hu)

theorem abelian_heights_prop_lem_334 (m0 : AbelianHeightsNs16.MatrixLinearNs14) (abelian_heights_eq_lem_2914 : AbelianHeightsNs16.LinearRecurrenceNs110) (val_fld_5106 : AbelianHeightsNs16.MatrixLinearNs228) (val_fld_2816 : AbelianHeightsNs16.MatrixLinearNs1010) (val_fld_4224 : AbelianHeightsNs16.AbelianHeightsStruct132) (val_fld_4850 : AbelianHeightsNs16.IsFinrankExistsPred158) :
    AbelianHeightsNs16.SchemesCurvesNs582 := by
  intro de hde
  obtain ⟨MatrixLinearNs1582, val_fld_1626, h3⟩ := abelian_heights_eq_lem_2914 de hde
  refine ⟨4 * MatrixLinearNs1582, by linarith, ?_⟩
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

end MatrixLinearNs184.M
