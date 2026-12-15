import Proofs.WittSubspace.WittSubspaceNs82MvpolyPolyFinrank

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.F
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

namespace PolynomialRingsNs1656

theorem discr_abs_le_lem_18 (F : Type) [Field F] [NumberField F] : 1 ≤ discrLogAbsDef_6 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discrLogAbsDef_6
  linarith

theorem polynomial_rings_le_lem_726 (d q r : ℕ) :
    2 * (q + 1) * (d + q + 2) ≤ wittSubspaceDef_410 d q r ∧ d + abelianHeightsDef_740 d ≤ wittSubspaceDef_410 d q r ∧
      r ^ 4 * d ≤ wittSubspaceDef_410 d q r := by
  have h1 : 1 ≤ (q + 1) ^ 2 * (d + q + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : 2 * (q + 1) * (d + q + 2) ≤ 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have e : 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 =
        100 * ((q + 1) * (d + q + 2)) * ((q + 1) ^ 2 * (d + q + 2)) := by ring
    rw [e]
    nlinarith
  have h3 : 1 ≤ (r + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos r)
  have h4 : r ^ 4 ≤ (r + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ r) 4
  have h5 : d ≤ 100 * d * (r + 1) ^ 4 := by nlinarith
  have core_arithmetic_eq_lem_23628 : r ^ 4 * d ≤ 100 * d * (r + 1) ^ 4 := by nlinarith
  unfold wittSubspaceDef_410
  exact ⟨h2.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    Nat.add_le_add_right (h5.trans (Nat.le_add_left _ _)) _,
    core_arithmetic_eq_lem_23628.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))⟩

theorem abelian_heights_le_lem_614 {C m : ℕ} {L B h : ℝ} (hm : m ≤ C) (val_fld_5610 : 1 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hC : (C : ℝ) * (L + B) ≤ h) : B + m * L ≤ h := by
  have e1 : (m : ℝ) ≤ C := by exact_mod_cast hm
  have e2 : (1 : ℝ) ≤ C := by exact_mod_cast val_fld_5610
  nlinarith

theorem log_abs_le_lem_4 {n : ℤ} (hn : n ≠ 0) : artinGaloisDef n = Real.log |(n : ℝ)| := by
  have h : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  unfold artinGaloisDef
  rw [max_eq_right h]

theorem abs_le_lem_486 (h_step_hyp_59074 : IsMvpolyPolyLePred26) {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (n : ℕ) :
    logHeightFinrankDef_2 (x ^ n) ≤ n * logHeightFinrankDef_2 x := by
  induction n with
  | zero =>
    have h := ((h_step_hyp_59074 F 1 1).2.2.2.2.2.2.2 1).1
    simp only [Int.cast_one] at h
    simp [h, artinGaloisDef]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [(h_step_hyp_59074 F (x ^ n) x).1]

theorem finrank_le_lem_264 {F : Type} [Field F] [NumberField F] {q r : ℕ} {B h : ℝ} (hB : 0 ≤ B)
    (hC : (wittSubspaceDef_410 (finrank ℚ F) q r : ℝ) * (discrLogAbsDef_6 F + B) ≤ h) :
    1 ≤ discrLogAbsDef_6 F ∧ discrLogAbsDef_6 F ≤ h ∧ 1 ≤ h ∧ B + 2 * (q + 1) * (finrank ℚ F + q + 2) * discrLogAbsDef_6 F ≤ h ∧ r * discrLogAbsDef_6 F ≤ h ∧
      (r : ℝ) ^ 4 * finrank ℚ F * discrLogAbsDef_6 F ≤ h ∧ finrank ℚ F * discrLogAbsDef_6 F + abelianHeightsDef_740 (finrank ℚ F) * discrLogAbsDef_6 F ≤ h := by
  have core_arithmetic_eq_lem_3242 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have val_fld_5668 : 1 ≤ discrLogAbsDef_6 F := discr_abs_le_lem_18 F
  obtain ⟨hK1, hK2, h_mvpoly_poly_eq_hyp_2⟩ := polynomial_rings_le_lem_726 (finrank ℚ F) q r
  have h_lt_hyp_366 : 1 ≤ wittSubspaceDef_410 (finrank ℚ F) q r := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hK1
  have key : ∀ m : ℕ, m ≤ wittSubspaceDef_410 (finrank ℚ F) q r → B + m * discrLogAbsDef_6 F ≤ h :=
    fun m hm => abelian_heights_le_lem_614 hm h_lt_hyp_366 (by linarith) hB hC
  have h1 := key 1 h_lt_hyp_366
  have h2 := key _ hK1
  have h3 := key r (le_trans (Nat.le_self_pow (by norm_num) r) (le_trans (Nat.le_mul_of_pos_right _ core_arithmetic_eq_lem_3242) h_mvpoly_poly_eq_hyp_2))
  have h4 := key _ h_mvpoly_poly_eq_hyp_2
  have h5 := key _ hK2
  push_cast at h1 h2 h4 h5
  refine ⟨val_fld_5668, by linarith, by linarith, h2, by linarith, by linarith, by linarith⟩

theorem polynomial_rings_le_of_mvpoly_poly_lem_188 (h_step_hyp_47076 : PolynomialRingsNs354) {F : Type} [Field F] [NumberField F] {q r : ℕ}
    {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} {a b : 𝓞 F} {R : WittSubspaceNs1016 F r} (hB : 0 ≤ B) (hR : R.CoreArithmeticNs3170 q G a b B)
    (hC : (wittSubspaceDef_410 (finrank ℚ F) q r : ℝ) * (discrLogAbsDef_6 F + B) ≤ AbcStatement.ht ((a : F) / b)) :
    logHeightFinrankDef_2 R.num ≤ 2 * AbcStatement.ht ((a : F) / b) ∧ logHeightFinrankDef_2 R.den ≤ 2 * AbcStatement.ht ((a : F) / b) ∧
      logHeightFinrankDef_2 (R.value_2 G) ≤ (2 * q + 1) * AbcStatement.ht ((a : F) / b) := by
  set d : ℕ := finrank ℚ F with h_abs_hyp_130
  set h : ℝ := AbcStatement.ht ((a : F) / b) with h_step_hyp_23056
  set L : ℝ := discrLogAbsDef_6 F with h_step_hyp_18942
  obtain ⟨val_fld_5668, h_step_hyp_63388, -, hk, -, -, -⟩ := finrank_le_lem_264 hB hC
  have hnum : logHeightFinrankDef_2 R.num ≤ 2 * h := by
    have h1 : logHeightFinrankDef_2 R.num ≤ h + L + Real.log ((d : ℝ) + q + 1) := hR.finrank_log_le_fld
    have h2 : Real.log ((d : ℝ) + q + 1) ≤ (d : ℝ) + q + 1 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d + q + 1)
      linarith
    have h3 : (d : ℝ) + q + 2 ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ L)
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ d + q + 1) (sub_nonneg.mpr val_fld_5668)]
  have hden : logHeightFinrankDef_2 R.den ≤ 2 * h := by
    have h1 : logHeightFinrankDef_2 R.den ≤ h + L := hR.prop_fld_634
    linarith
  refine ⟨hnum, hden, ?_⟩
  have hB' : 0 ≤ B + q * Real.log (2 * ((d : ℝ) + q + 1)) + Real.log ((q : ℝ) + 1) := by
    have l1 : 0 ≤ Real.log (2 * ((d : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
    have sqrtNormIntegralDef : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have := mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) l1
    linarith
  have h0 := h_step_hyp_47076 F q (R.sum_eq_lem_32 G) _ R.num R.den hR.IsMvpolyPolySuppLePred16 hB' hR.coeff
  have hmax : max (logHeightFinrankDef_2 R.num) (logHeightFinrankDef_2 R.den) ≤ 2 * h := max_le hnum hden
  have l1 : Real.log (2 * ((d : ℝ) + q + 1)) ≤ 2 * ((d : ℝ) + q + 1) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * ((d : ℝ) + q + 1))
    linarith
  have sqrtNormIntegralDef : Real.log ((q : ℝ) + 1) ≤ q + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (q : ℝ) + 1)
    linarith
  have e1 := mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have e2 := mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have matrix_linear_eq_lem_9940 : (q : ℝ) * (2 * ((d : ℝ) + q + 1)) + 2 * (q + 1) ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
  have matrix_linear_eq_lem_662 : (2 * (q + 1) * (d + q + 2) : ℝ) ≤ 2 * (q + 1) * (d + q + 2) * L :=
    le_mul_of_one_le_right (by positivity) val_fld_5668
  show logHeightFinrankDef_2 (coeffSumDef_4 (R.sum_eq_lem_32 G) R.num R.den) ≤ _
  linarith

end PolynomialRingsNs1656

open PolynomialRingsNs1656 in
theorem polynomial_rings_eq_lem_606 : PolynomialRingsNs1656 := by
  intro h_step_hyp_47076 h_step_hyp_59074 F _ _ q r K' G B a b R hq hr hB hR hC x
  set d : ℕ := finrank ℚ F with h_abs_hyp_130
  set h : ℝ := AbcStatement.ht ((a : F) / b) with h_step_hyp_23056
  set L : ℝ := discrLogAbsDef_6 F with h_step_hyp_18942
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have h_step_hyp_16228 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨val_fld_5668, h_step_hyp_63388, h_step_hyp_26740, -, h_finrank_lt_hyp_32, h_step_hyp_17752, h_cont_hyp_222⟩ := finrank_le_lem_264 hB hC
  obtain ⟨hnum, hden, hV⟩ := polynomial_rings_le_of_mvpoly_poly_lem_188 h_step_hyp_47076 hB hR hC
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := by linarith
  have h_eq_hyp_350 : 0 ≤ (d : ℝ) * L := by positivity
  have h_le_hyp_350 : 0 ≤ (abelianHeightsDef_740 d : ℝ) * L := by positivity
  have h_finrank_le_hyp_120 : (d : ℝ) * L ≤ h := by linarith
  have h_step_hyp_51420 : (r : ℝ) ^ 4 * L ≤ h := by
    have : (r : ℝ) ^ 4 * L ≤ (r : ℝ) ^ 4 * d * L := by
      have := mul_le_mul_of_nonneg_left hdR (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 4)
      nlinarith
    linarith
  have hV0 : 0 ≤ logHeightFinrankDef_2 (R.value_2 G) := (h_step_hyp_59074 F (R.value_2 G) 1).2.2.2.1
  have val_fld_4070 : 0 ≤ logNorm (R.value_2 G) := ((h_step_hyp_59074 F (R.value_2 G) 1).2.2.2.2.2.1 hR.schemes_curves_iff_lem_148).1
  have h_step_hyp_50254 : logNorm (R.value_2 G) ≤ d * logHeightFinrankDef_2 (R.value_2 G) := ((h_step_hyp_59074 F (R.value_2 G) 1).2.2.2.2.2.1 hR.schemes_curves_iff_lem_148).2
  have hr0 : (0 : ℝ) < r := by linarith
  have h_le_hyp_8330 : logHeightFinrankDef_2 R.beta ≤ (2 * q + 2) * h := by
    have h1 : logHeightFinrankDef_2 R.beta ≤ (logHeightFinrankDef_2 (R.value_2 G) - logNorm (R.value_2 G) / d) / r + d * L := hR.finrank_le_fld_6
    have h2 : (logHeightFinrankDef_2 (R.value_2 G) - logNorm (R.value_2 G) / d) / r ≤ logHeightFinrankDef_2 (R.value_2 G) := by
      rw [div_le_iff₀ hr0]
      have : 0 ≤ logNorm (R.value_2 G) / d := div_nonneg val_fld_4070 (by positivity)
      nlinarith
    linarith
  have h_norm_lt_hyp_26 : logHeightFinrankDef_2 (R.value_2 G * R.zeta ^ r) ≤ (2 * q + 2) * h := by
    have h1 : logHeightFinrankDef_2 (R.value_2 G * R.zeta ^ r) ≤ logNorm (R.value_2 G) / d + r * L := hR.finrank_le_fld_2
    have h2 : logNorm (R.value_2 G) / d ≤ logHeightFinrankDef_2 (R.value_2 G) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have h_ne_zero_hyp_1568 : R.beta ≠ 0 := by
    intro h0
    have e := hR.sum_ne_zero_of_abs_lem
    rw [h0, mul_zero] at e
    exact hR.val_fld_1806.1 (Int.cast_eq_zero.mp e.symm)
  have h_ne_zero_hyp_48 : logHeightFinrankDef_2 R.zeta ≤ (1 + ((d : ℝ) - 1) * (2 * q + 2)) * h := by
    have h1 := (h_step_hyp_59074 F R.zeta R.beta).2.2.2.2.1 h_ne_zero_hyp_1568
    rw [hR.sum_ne_zero_of_abs_lem, ((h_step_hyp_59074 F 0 0).2.2.2.2.2.2.2 _).1, log_abs_le_lem_4 hR.val_fld_1806.1] at h1
    have h2 : Real.log |(R.val_fld_2662 : ℝ)| ≤ d * L := hR.core_arithmetic_eq_lem_21184
    have h3 := mul_le_mul_of_nonneg_left h_le_hyp_8330 core_arithmetic_exists_lem_828
    linarith
  have hP : (∏ j, R.part j ^ ex r j) ≠ 0 := by
    intro h0
    have e := hR.split
    rw [h0, zero_mul] at e
    exact mul_ne_zero (Int.cast_ne_zero.mpr hR.val_fld_1806.2.1) hR.schemes_curves_iff_lem_148 e
  have hPs : logHeightFinrankDef_2 (∏ j, R.part j ^ ex r j) ≤ (2 * q + 2) * h := by
    have h1 : logHeightFinrankDef_2 (∏ j, R.part j ^ ex r j) ≤ logHeightFinrankDef_2 (R.value_2 G) + (r : ℝ) ^ 4 * L :=
      hR.prop_fld_2160 _ (fun _ => le_rfl)
    linarith
  have h_prod_mem_hyp_4 : logHeightFinrankDef_2 R.IsCombinatoricsGraphLtPred14 ≤ (d * (2 * q + 2)) * h := by
    have h1 := (h_step_hyp_59074 F R.IsCombinatoricsGraphLtPred14 _).2.2.2.2.1 hP
    rw [show R.IsCombinatoricsGraphLtPred14 * ∏ j, R.part j ^ ex r j = R.abelianHeightsDef_632 * R.value_2 G by
      rw [mul_comm]; exact hR.split.symm] at h1
    have h2 := (h_step_hyp_59074 F (R.abelianHeightsDef_632 : 𝓞 F) (R.value_2 G)).1
    rw [((h_step_hyp_59074 F 0 0).2.2.2.2.2.2.2 _).1, log_abs_le_lem_4 hR.val_fld_1806.2.1] at h2
    have h3 : Real.log |(R.abelianHeightsDef_632 : ℝ)| ≤ (r : ℝ) ^ 4 * d * L := hR.finrank_log_le_fld_2
    have h5 := mul_le_mul_of_nonneg_left hPs core_arithmetic_exists_lem_828
    linarith
  have core_arithmetic_le_lem_6836 : ∀ j, logHeightFinrankDef_2 (R.part j) ≤ (2 * q + 2) * h := by
    intro j
    have hk : ∀ i, (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i ≤ ex r i := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, ex]
        split_ifs with hj0
        · omega
        · exact Nat.one_le_iff_ne_zero.mpr (fun e => hj0 (Fin.ext (by simp [e])))
      · simp [hij]
    have h1 := hR.prop_fld_2160 _ hk
    have e : ∏ i, R.part i ^ (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i = R.part j := by
      simp [Pi.single_apply, pow_ite]
    rw [e] at h1
    linarith
  have hlead : logHeightFinrankDef_2 (R.num ^ K' * R.wittSubspaceDef_534) ≤ (2 * K' + (2 * q + 2)) * h := by
    have h1 := (h_step_hyp_59074 F (R.num ^ K') R.wittSubspaceDef_534).1
    have h2 := abs_le_lem_486 h_step_hyp_59074 R.num K'
    have h3 := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg K' : (0 : ℝ) ≤ K')
    have h4 : logHeightFinrankDef_2 R.wittSubspaceDef_534 ≤ logHeightFinrankDef_2 (R.value_2 G) + (r : ℝ) ^ 4 * L :=
      hR.prop_fld_2160 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have h_le_hyp_5568 : logHeightFinrankDef_2 R.wittSubspaceDef_140 ≤ (2 * d + 1) * h := by
    have h1 : logHeightFinrankDef_2 R.wittSubspaceDef_140 ≤ d * logHeightFinrankDef_2 R.den + abelianHeightsDef_740 d * L := hR.finrank_le_fld_4
    have h2 := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    linarith
  have h_le_hyp_10868 : logHeightFinrankDef_2 R.wittSubspaceDef_288 ≤ (4 * d + 3) * h := by
    have e : R.wittSubspaceDef_288 * R.den = R.val_fld_4300 + -(R.wittSubspaceDef_140 * R.num) := by
      rw [← hR.artin_galois_eq_lem_1140]
      ring
    have h1 := (h_step_hyp_59074 F R.wittSubspaceDef_288 R.den).2.2.2.2.1 hR.artin_galois_ne_zero_of_matrix_det_lem
    rw [e] at h1
    have h2 := (h_step_hyp_59074 F (R.val_fld_4300 : 𝓞 F) (-(R.wittSubspaceDef_140 * R.num))).2.1
    rw [(h_step_hyp_59074 F (R.wittSubspaceDef_140 * R.num) 0).2.2.1, ((h_step_hyp_59074 F 0 0).2.2.2.2.2.2.2 _).1,
      log_abs_le_lem_4 hR.val_fld_1806.2.2.1] at h2
    have h3 := (h_step_hyp_59074 F R.wittSubspaceDef_140 R.num).1
    have h4 : Real.log |(R.val_fld_4300 : ℝ)| ≤
        Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + abelianHeightsDef_740 d * L := hR.log_abs_le_fld
    have h5 : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ d * L := hR.ideal_norm_ideal_le_fld
    have hm0 : 0 ≤ logHeightFinrankDef_2 (R.wittSubspaceDef_140 * R.num) := (h_step_hyp_59074 F (R.wittSubspaceDef_140 * R.num) 1).2.2.2.1
    have h_log_le_hyp_998 : 0 ≤ Real.log |(R.val_fld_4300 : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs hR.val_fld_1806.2.2.1)
    have core_arithmetic_eq_lem_23628 := max_le_add_of_nonneg h_log_le_hyp_998 hm0
    have h7 := mul_le_mul_of_nonneg_left hden core_arithmetic_exists_lem_828
    linarith
  have h_diff_hyp_96 : 3 * (d : ℝ) ≤ d * q := by nlinarith
  have h_step_hyp_9328 : (q : ℝ) ≤ d * q := by nlinarith
  have hK0 : (0 : ℝ) ≤ K' := Nat.cast_nonneg K'
  have bound : ∀ y : 𝓞 F, ∀ c : ℝ, logHeightFinrankDef_2 y ≤ c * h → c ≤ 2 * K' + 9 * d * q →
      logHeightFinrankDef_2 y ≤ (2 * K' + 9 * d * q) * h :=
    fun y c hy hc => hy.trans (mul_le_mul_of_nonneg_right hc infPlaceFinPlaceDiscrDef)
  rcases x with i | j
  · fin_cases i
    · exact bound _ _ hnum (by nlinarith only [h_diff_hyp_96, h_step_hyp_9328, hK0, h_step_hyp_16228, hdR])
    · exact bound _ _ hden (by nlinarith only [h_diff_hyp_96, h_step_hyp_9328, hK0, h_step_hyp_16228, hdR])
    · exact bound _ _ h_le_hyp_8330 (by nlinarith only [h_diff_hyp_96, h_step_hyp_9328, hK0, h_step_hyp_16228, hdR])
    · exact bound _ _ h_norm_lt_hyp_26 (by nlinarith only [h_diff_hyp_96, h_step_hyp_9328, hK0, h_step_hyp_16228, hdR])
    · exact bound _ _ h_ne_zero_hyp_48 (by nlinarith only [h_diff_hyp_96, h_step_hyp_9328, hK0, h_step_hyp_16228, hdR])
    · exact bound _ _ h_prod_mem_hyp_4 (by nlinarith only [h_diff_hyp_96, h_step_hyp_9328, hK0, h_step_hyp_16228, hdR])
    · exact bound _ _ hlead (by nlinarith only [h_diff_hyp_96, h_step_hyp_9328, hK0, h_step_hyp_16228, hdR])
    · exact bound _ _ h_le_hyp_5568 (by nlinarith only [h_diff_hyp_96, h_step_hyp_9328, hK0, h_step_hyp_16228, hdR])
    · exact bound _ _ h_le_hyp_10868 (by nlinarith only [h_diff_hyp_96, h_step_hyp_9328, hK0, h_step_hyp_16228, hdR])
  · exact bound _ _ (core_arithmetic_le_lem_6836 j) (by nlinarith only [h_diff_hyp_96, h_step_hyp_9328, hK0, h_step_hyp_16228, hdR])

end Arithmetic2.WittSubspaceNs82
