import Proofs.CoreArithmetic.CoreArithmeticNs4020DefsMatrixLinearNs1420
import Proofs.ConvexMeasure.ConvexMeasureNs878ProdConvexMeasure624
import Proofs.CoreArithmetic.CoreArithmeticConeNsConeCoreArithmeticEq
import Proofs.CombinatoricsGraph.ConvexMeasureNs72ShiftZmodLe72
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem IsConvexMeasureLePred coreArithmeticDef_1504 MatrixLinearNs108)

private theorem matrix_linear_eq_lem_6056 [K : ConvexMeasureSitesNs] {n a : ℕ} {s : Sc} [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] (h : MatrixLinearNs106 n a s)
    (core_arithmetic_eq_lem_23628 : coeff_abs_eq_zero_lem s ^ 6 ≤ expDef_4 n a s ^ 3 * s.lam) :
    10 ^ 6 * ((n : ℝ) + 1) ≤ coeff_abs_eq_zero_lem s ∧ 0 < expDef_4 n a s ∧ coeff_abs_eq_zero_lem s * expDef_4 n a s ≤ 1 ∧ coeff_abs_eq_zero_lem s ^ 6 ≤ expDef_4 n a s * s.lam ∧
      tau_2 n a s * coeff_abs_eq_zero_lem s = expDef_4 n a s * s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 6 ≤ s.J := by
  obtain ⟨hT, matrix_linear_ne_zero_lem_686, hbe, -⟩ := h.ok
  unfold ConvexMeasureSitesNs.T at hT
  have hm : (n : ℝ) ≤ K.m := ConvexMeasureBoxNs.AbelianHeightsNs314.le
  have hm0 : (0 : ℝ) ≤ K.m := Nat.cast_nonneg _
  have convexMeasureDef_696 : ((K.m : ℝ) + 1) ≤ ((K.m : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have ht : 10 ^ 6 * ((n : ℝ) + 1) ≤ coeff_abs_eq_zero_lem s := by nlinarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ coeff_abs_eq_zero_lem s := by nlinarith
  have matrix_linear_exists_lem_1318 : 0 < coeff_abs_eq_zero_lem s := by linarith
  have hinv : (coeff_abs_eq_zero_lem s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ core_arithmetic_eq_lem_1284
  have he0 : 0 < expDef_4 n a s := by unfold expDef_4 coreArithmeticDef_1504; positivity
  have he1 : expDef_4 n a s ≤ (coeff_abs_eq_zero_lem s)⁻¹ := by
    unfold expDef_4 coreArithmeticDef_1504
    simpa using pow_le_pow_of_le_one (by positivity) hinv (show 1 ≤ (4 * a + 4) * (n + 1) + 1 by omega)
  have hte : coeff_abs_eq_zero_lem s * expDef_4 n a s ≤ 1 := by
    calc coeff_abs_eq_zero_lem s * expDef_4 n a s ≤ coeff_abs_eq_zero_lem s * (coeff_abs_eq_zero_lem s)⁻¹ := mul_le_mul_of_nonneg_left he1 matrix_linear_exists_lem_1318.le
      _ = 1 := mul_inv_cancel₀ matrix_linear_exists_lem_1318.ne'
  have h_val_hyp_138 : expDef_4 n a s ≤ 1 := he1.trans hinv
  have val_fld_1682 : 1 ≤ s.lam := (one_le_pow₀ core_arithmetic_eq_lem_1284).trans matrix_linear_ne_zero_lem_686
  have matrix_linear_eq_lem_9940 : expDef_4 n a s ^ 3 ≤ expDef_4 n a s := by
    calc expDef_4 n a s ^ 3 = expDef_4 n a s * expDef_4 n a s ^ 2 := by ring
      _ ≤ expDef_4 n a s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ he0.le h_val_hyp_138) he0.le
      _ = expDef_4 n a s := mul_one _
  refine ⟨ht, he0, hte, core_arithmetic_eq_lem_23628.trans (mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 (by linarith)), ?_, val_fld_1682, ?_⟩
  · unfold tau_2; field_simp
  · exact (pow_le_pow_right₀ val_fld_1682 (by have := K.prop_fld_234; omega)).trans hbe

private theorem core_arithmetic_le_lem_6112 {t ε l τ ρ N : ℝ} (ht : 10 ^ 6 * (N + 1) ≤ t) (hN : 0 ≤ N) (he : 0 < ε)
    (hte : t * ε ≤ 1) (core_arithmetic_eq_lem_23628 : t ^ 6 ≤ ε * l) (hτ : τ * t = ε * l) (hρ : ρ ≤ 2) :
    2 * τ + 1 ≤ √(t * ε) * l ∧ 4 * N * (6 * τ) + 1 ≤ √(t * ε) * l ∧
      ρ * τ + 4 * N * (6 * τ) + 5 ≤ 2 * (ε * l) ∧ ρ * τ + 4 * N * (6 * τ) + 4 ≤ ε * l ∧
      ρ * (2 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * l * t ^ 2 ∧ ρ * l ^ 5 + l ^ 138 ≤ 3 * l ^ 255 ∧
      ρ * (2 * l * t ^ 2) ≤ l ^ 2 ∧ ρ * l ^ 5 ≤ l ^ 6 ∧ l⁻¹ ≤ ε ∧ 1 ≤ l := by
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by nlinarith
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have hle : ε ≤ 1 := le_trans (le_mul_of_one_le_left he.le core_arithmetic_eq_lem_1284) hte
  have matrix_linear_prop_lem_1706 : t ≤ t ^ 6 := le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)
  have h_ne_zero_hyp_608 : 0 < l := (mul_pos_iff_of_pos_left he).1 (lt_of_lt_of_le (by positivity) core_arithmetic_eq_lem_23628)
  have hlt : t ^ 6 ≤ l := core_arithmetic_eq_lem_23628.trans (by nlinarith)
  have val_fld_1682 : 1 ≤ l := core_arithmetic_eq_lem_1284.trans (matrix_linear_prop_lem_1706.trans hlt)
  have hτ1 : 1 ≤ τ := le_of_mul_le_mul_right (by rw [one_mul, hτ]; exact matrix_linear_prop_lem_1706.trans core_arithmetic_eq_lem_23628) matrix_linear_exists_lem_1318
  have hsq : t * ε ≤ √(t * ε) := (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith [mul_pos matrix_linear_exists_lem_1318 he])
  have key : t * (τ * t) ≤ √(t * ε) * l := by
    calc t * (τ * t) = t * ε * l := by rw [hτ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq h_ne_zero_hyp_608.le
  have h_le_hyp_8212 : (24 * N + 7) * τ ≤ t * τ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_le_hyp_4474 : t * τ ≤ t * (τ * t) := by nlinarith
  have h_le_hyp_15164 : ρ * τ ≤ 2 * τ := mul_le_mul_of_nonneg_right hρ (by linarith)
  have t2 : 1 ≤ t ^ 2 := one_le_pow₀ core_arithmetic_eq_lem_1284
  have h_le_hyp_10762 : 2 ≤ l * t ^ 2 := by nlinarith
  have matrix_linear_eq_zero_lem_828 : ρ * (2 * l * t ^ 2) ≤ 2 * (2 * l * t ^ 2) := mul_le_mul_of_nonneg_right hρ (by positivity)
  have h_le_hyp_11926 : 4 * t ^ 2 ≤ t ^ 6 := by
    have : 4 ≤ t ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show 2 ≤ t by linarith) 4)
    nlinarith
  have core_arithmetic_le_lem_6338 : 0 ≤ l ^ 5 := by positivity
  have h_le_hyp_140 : ρ * l ^ 5 ≤ 2 * l ^ 5 := mul_le_mul_of_nonneg_right hρ core_arithmetic_le_lem_6338
  have core_arithmetic_le_lem_4034 : 2 * l ^ 5 ≤ l ^ 6 := by
    have : 2 ≤ l := le_trans (by nlinarith) hlt
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith, ?_, ?_, by linarith, ?_, val_fld_1682⟩
  · nlinarith [pow_le_pow_right₀ val_fld_1682 (show 5 ≤ 255 by norm_num), pow_le_pow_right₀ val_fld_1682 (show 138 ≤ 255 by norm_num)]
  · nlinarith
  · rw [inv_le_iff_one_le_mul₀ h_ne_zero_hyp_608]
    nlinarith

private theorem core_arithmetic_le_lem_4308 [ConvexMeasureSitesNs] {s : Sc} (hl : 1 ≤ s.lam) (ht : 1 ≤ coeff_abs_eq_zero_lem s) :
    ((s.idealNormIdealDiscrDef_2 / zmodDef_76 (IsConvexMeasureLePred s) s.idealNormIdealDiscrDef_2 : ℝ≥0) : ℝ) ≤ 2 := by
  have hη : IsConvexMeasureLePred s ≤ 1 := by unfold IsConvexMeasureLePred; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  have h_lt_hyp_1032 : 0 ≤ IsConvexMeasureLePred s := by unfold IsConvexMeasureLePred; positivity
  have h_log_ne_zero_hyp : (s.idealNormIdealDiscrDef_2 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hlo : ((zmodDef_76 (IsConvexMeasureLePred s) s.idealNormIdealDiscrDef_2 : ℝ≥0) : ℝ) = s.lam * (1 - IsConvexMeasureLePred s / 4) := by
    rw [zmodDef_76, h_log_ne_zero_hyp, lo, Real.coe_toNNReal _ (by nlinarith)]
  rw [NNReal.coe_div, hlo, h_log_ne_zero_hyp, div_le_iff₀ (by nlinarith)]
  nlinarith

theorem core_arithmetic_prop_lem_2534 (h_step_hyp_22446 : IsCoreArithmeticLePred426) (h_step_hyp_35164 : IsLogLePred70) (h_step_hyp_52640 : IsCoreArithmeticExistsPred250)
    (h_step_hyp_31488 : CoreArithmeticNs2702) (h_step_hyp_36158 : CoreArithmeticNs1570) (h_step_hyp_38186 : CoreArithmeticNs3830) (h_step_hyp_58090 : CoreArithmeticNs516)
    (h_step_hyp_41140 : IsPrimeZmodLePred4) (h_step_hyp_14194 : IsPrimeZmodEqPred2) : IsCoreArithmeticLePred92 := by
  intro K A d C n a s _ _ _ 𝒮 T hA hadm j hj
  simp only [IsCoreArithmeticExistsPred14, pow_zero, one_mul, mul_one, Nat.sub_zero]
  obtain ⟨-, -, core_arithmetic_eq_lem_23628, -, -, -, log_height_finrank_log_le_lem_8, diff_on_diff_exists_lem_8⟩ := h_step_hyp_35164 hadm
  obtain ⟨ht, he0, hte, h_ne_zero_hyp_922, hτ, val_fld_1682, h_step_hyp_31484⟩ := matrix_linear_eq_lem_6056 hadm core_arithmetic_eq_lem_23628
  have core_arithmetic_eq_lem_1284 : 1 ≤ coeff_abs_eq_zero_lem s := by nlinarith
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ val_fld_1682).trans h_step_hyp_31484
  have hmono : Monotone fun k => (s.matrix_linear_le_lem_4 n 10 k : ℝ) := monotone_nat_of_le_succ fun k => by
    have := log_height_finrank_log_le_lem_8 k
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(Nat.cast_nonneg (s.matrix_linear_le_lem_4 n 10 k) : (0 : ℝ) ≤ _)]
  have h_ne_zero_hyp_608 : 0 ≤ s.lam := by linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h0 : 0 ≤ √(coeff_abs_eq_zero_lem s * expDef_4 n a s) * s.lam := mul_nonneg (Real.sqrt_nonneg _) h_ne_zero_hyp_608
    refine ⟨fun _ _ => 0, fun _ g _ _ => convex_measure_eq_zero_lem_972 g, ConvexMeasureNs2124.core_arithmetic_eq_lem_180 (by linarith) fun p =>
      ⟨fun E E' _ => ?_, fun E E' _ => by rw [dist_self]; exact h0, fun E _ => ?_⟩,
      fun V _ _ => ⟨0, (IsRat.mvpoly_poly_eq_lem_20 hA).mono (by positivity) (by positivity), ConvexMeasureNs2124.core_arithmetic_eq_lem_180 (by linarith) fun p E _ => ?_⟩⟩
    · simp only [(T.low p).zero, dist_self]
      exact h0
    · rw [absDef_564, CoreArithmeticNs176.convex_measure_mem_lem_500 ((closed_abs_eq_lem (X := (𝒮 p).W.M.F)).1.convex_measure_eq_of_closed_lem closed_abs_eq_lem.2) (fun g => convex_measure_eq_zero_lem_972 g)]
      exact (dist_self _).trans_le (by positivity)
    · calc dist (A.primeDef_126 p.1 0) ((𝒮 p).convexMeasureDef_4 ((fun _ => (0 : (𝒮 p).W.M.F)) (zmodZmodDef p.1 0 ∘ E)))
            = norm_integral_eq_of_measurable_lem (A.primeDef_126 p.1 (0 : A.M.F)) := by rw [ConvexMeasureIncNs.convex_measure_eq_zero_lem_332]; rfl
        _ = norm_integral_eq_of_measurable_lem (0 : A.M.F) := (convex_measure_eq_lem_1674 _ 0).2
        _ ≤ _ := (dist_self _).trans_le (by positivity)
  obtain ⟨c, I, u, uo, hst, hnI, hper⟩ := h_step_hyp_52640 T hA hadm
  let i : Fin n := ⟨n - j, by omega⟩
  have hij : n - (i : ℕ) = j := by simp only [i]; omega
  have hmem : c.name i ∈ insert (c.name n) I := Finset.mem_insert_of_mem (hst.mem i i.2)
  let x : ((k : ↥(insert (c.name n) I)) → Fin (ConvexMeasureTypeclass.size (k : CombinatoricsGraphNs16))) → ZMod (size n s i) :=
    fun f => ((f ⟨c.name i, hmem⟩ : ℕ) : ZMod (size n s i))
  have hx : x ∘ IsPrimeLePred116 (insert (c.name n) I) = c.X i := rfl
  let ρ : ℝ≥0 := s.idealNormIdealDiscrDef_2 / zmodDef_76 (IsConvexMeasureLePred s) s.idealNormIdealDiscrDef_2
  have hρ : (ρ : ℝ) ≤ 2 := core_arithmetic_le_lem_4308 val_fld_1682 core_arithmetic_eq_lem_1284
  obtain ⟨hN2, prop_fld_854, val_fld_5996, h_le_hyp_9180, val_fld_5110, h_le_hyp_6158, hR, hB, hti, -⟩ :=
    core_arithmetic_le_lem_6112 (N := n) ht (Nat.cast_nonneg _) he0 hte h_ne_zero_hyp_922 hτ hρ
  replace hti : s.convexMeasureDef_126 1 ≤ expDef_4 n a s := by show s.lam⁻¹ ^ 1 ≤ _; rwa [pow_one]
  let m : ℝ := 2 * s.matrix_linear_le_lem_4 n 10 (2 * n + 50)
  have norm_le_lem_540 : ∀ k, 2 ≤ size n s k := fun k => Nat.le_add_left 2 _
  have hsrc : ∀ p, SchemesCurvesNs10 (IsPrimeLePred116 (insert (c.name n) I)) x (ρ • uo p) j m s.J := fun p => by
    obtain ⟨hnum, -, -, hpn⟩ := h_step_hyp_22446 hadm p
    have hp1 : (1 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.1.2.one_lt.le
    refine ⟨CombinatoricsGraphNs104.convex_measure_eq_lem_7544 _, hx ▸ ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (norm_le_lem_540 i) _,
      (closed_abs_eq_lem_2 _).1.smul ρ _ ((hst.fix p).mono (CoreArithmeticConeNs.combinatorics_graph_eq_lem_6060 (Finset.subset_insert _ _))), ?_, ?_, ?_⟩
    · have := (pow_le_pow_right₀ hp1 hj).trans (hpn.trans (hmono (show 1 ≤ 2 * n + 50 by omega)))
      simp only [m]
      linarith
    · have h1 := log_height_finrank_log_le_lem_8 (2 * n + 50)
      have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - (i : ℕ) by omega)
      have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
      have h4 : (0 : ℝ) ≤ s.matrix_linear_le_lem_4 n 10 (2 * n + 50) := Nat.cast_nonneg _
      simp only [m]
      nlinarith
    · have h1 : (0 : ℝ) ≤ Real.log (size n s 0) := Real.log_nonneg (by exact_mod_cast (norm_le_lem_540 0).trans' one_le_two)
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      calc Real.log (size n s i) ≤ Real.log (size n s 0) :=
            Real.log_le_log (by have := norm_le_lem_540 i; exact_mod_cast (show 0 < size n s i by omega)) (hmono (Nat.sub_le _ _))
        _ ≤ coeff_abs_eq_zero_lem s ^ 2 := by nlinarith
        _ ≤ s.J := hnum.artinGaloisDef_934.2.2
  choose Y hY using fun p => h_step_hyp_36158 s.idealNormIdealDiscrDef_2 (hsrc p)
  have h_lt_hyp_952 : ∀ k < n, (size n s (k + 1) : ℝ) * s.J ^ 45 ≤ size n s k := fun k hk => by
    have e : 3 * n + 51 - k = 3 * n + 51 - (k + 1) + 1 := by omega
    have := log_height_finrank_log_le_lem_8 (3 * n + 51 - (k + 1))
    have h4 : (0 : ℝ) ≤ s.matrix_linear_le_lem_4 n 10 (3 * n + 51 - (k + 1)) * s.J ^ 45 := by positivity
    show (s.matrix_linear_le_lem_4 n 10 (3 * n + 51 - (k + 1)) : ℝ) * s.J ^ 45 ≤ s.matrix_linear_le_lem_4 n 10 (3 * n + 51 - k)
    rw [e]
    linarith
  have matrix_linear_iff_lem_194 : m * s.J ^ 5 ≤ size n s n := by
    have h1 := log_height_finrank_log_le_lem_8 (2 * n + 50)
    have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - n by omega)
    have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
    have h4 : (0 : ℝ) ≤ s.matrix_linear_le_lem_4 n 10 (2 * n + 50) := Nat.cast_nonneg _
    simp only [m]
    nlinarith
  have h_step_hyp_58940 : ConvexMeasureNs2124 (2 * expDef_4 n a s) fun p => dist (A.primeDef_126 p.1 (ρ • u)) ((𝒮 p).convexMeasureDef_4 (ρ • uo p)) ≤ ρ * tau_2 n a s ∧
      ConvexMeasureNs2114 (IsPrimeLePred116 (insert (c.name n) I)) x (ρ • uo p) j m s.J (4 * n * (6 * tau_2 n a s)) ∧
      CoreArithmeticNs3500 (IsPrimeLePred116 (insert (c.name n) I)) x (ρ • uo p) (fun E => s.idealNormIdealDiscrDef_2 • (T.low p).G j E) (2 * tau_2 n a s) :=
    (hst.good.core_arithmetic_eq_lem_264 hper).mono (by linarith) fun p ⟨⟨hd, hab⟩, hpp⟩ => by
      obtain ⟨hnum, coreArithmeticDef_1500, -, -⟩ := h_step_hyp_22446 hadm p
      have h_mem_hyp_1250 : (n : ℝ) ≤ s.J := by
        obtain ⟨-, h4, h2⟩ := hnum.artinGaloisDef_934
        nlinarith
      obtain ⟨hP, hL⟩ := h_step_hyp_31488 (T.low p) c hnum coreArithmeticDef_1500 h_lt_hyp_952 norm_le_lem_540 hst.mem hnI (hst.fix p) hab hpp matrix_linear_iff_lem_194 h_mem_hyp_1250 i x hx
      rw [hij] at hP hL
      refine ⟨?_, hP, hL⟩
      rw [MatrixLinearNs110.convex_measure_eq_lem_6320, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      exact mul_le_mul_of_nonneg_left hd ρ.2
  obtain ⟨h_ne_zero_hyp_398, hlift⟩ := h_step_hyp_38186 (k := 2 * n + 50) hA hadm (by omega) le_rfl hj
    (Nat.cast_le.1 (hmono (Nat.sub_le _ _))) (hst.rat.smul hA ρ) hR (hB.trans h_step_hyp_31484)
    hsrc hY (h_step_hyp_58940.mono le_rfl fun p h => ⟨h.1, h.2.1⟩)
  have hN1 : 2 * expDef_4 n a s + (2 * expDef_4 n a s + 3 * s.convexMeasureDef_126 1) ≤ 9 * expDef_4 n a s := by linarith
  have val_fld_3076 : 2 * expDef_4 n a s + 2 * s.convexMeasureDef_126 1 ≤ 9 * expDef_4 n a s := by linarith
  refine ⟨Y, fun p => (hY p).1, (h_step_hyp_58940.core_arithmetic_eq_lem_264 h_ne_zero_hyp_398).mono hN1 fun p ⟨⟨_, hP, hlo⟩, h0⟩ => ?_, fun V hV h_step_hyp_15584 => ?_⟩
  · obtain ⟨hnum, coreArithmeticDef_1500, -, -⟩ := h_step_hyp_22446 hadm p
    have low := h_step_hyp_41140 hnum hj (hsrc p) (hY p) (ConvexMeasureNs878.core_arithmetic_eq_lem_6528 ((T.low p).good j).convex_measure_eq_lem_1910 _)
      ((((T.low p).good j).abs_eq_lem_1510 coreArithmeticDef_1500).smul _) hlo
    have up := h_step_hyp_58090 hnum hj (hsrc p) (hY p) hP
    refine ⟨fun E E' h => (low E E' h).trans hN2, fun E E' h => ?_, fun E hE => (h0 E hE).trans val_fld_5996⟩
    have e := h_step_hyp_14194 (T.high p) E' (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h)
    beta_reduce
    rw [e]
    exact (up E E' h).trans prop_fld_854
  · obtain ⟨w, hw, hl⟩ := hlift V hV h_step_hyp_15584
    exact ⟨w, hw.mono val_fld_5110 h_le_hyp_6158, hl.mono val_fld_3076 h_le_hyp_9180⟩

end Arithmetic2.E.CoreArithmeticNs4020
