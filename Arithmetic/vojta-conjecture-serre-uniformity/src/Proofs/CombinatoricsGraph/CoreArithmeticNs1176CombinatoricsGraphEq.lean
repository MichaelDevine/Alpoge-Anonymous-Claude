module

public import Proofs.CoreArithmetic.CoreArithmeticNs1176CoreArithmeticIff
public import Proofs.CoreArithmetic.ModularFormProd140
public import Proofs.CoreArithmetic.CoreArithmeticNs1176CardNatDeg
public import Proofs.PolynomialRings.ModularFormCombinatoricsGraphNs836
public import Proofs.CoreArithmetic.ModularFormCoreArithmetic28
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

open UpperHalfPlane Polynomial ModularForm Function.Periodic Metric

open scoped MatrixGroups Real Nat

noncomputable section

namespace CoreArithmeticNs1176

private lemma combinatorics_graph_eq_of_diff_on_diff_lem_2 : ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (ball 0 1) ∧ J 0 = 1 ∧
    ∀ τ : ℍ, qParam 1 τ * discrDef_10 τ = J (qParam 1 τ) := by
  obtain ⟨c, hc0, -, hc⟩ := has_sum_prop_lem
  set p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ (c n : ℂ) with hp
  have hr : 1 ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have h_finrank_lt_hyp_28 : (0 : ℝ) < r := by positivity
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = -Real.log r / (2 * π) := ⟨_, rfl⟩
    have hy0 : 0 < y := hy ▸ div_pos (neg_pos.2 (Real.log_neg h_finrank_lt_hyp_28 hr1)) (by positivity)
    let τ : ℍ := ⟨(y : ℂ) * Complex.I, by rw [Complex.mul_I_im, Complex.ofReal_re]; exact hy0⟩
    have hq : ‖qParam 1 (τ : ℂ)‖ = r := by
      have core_arithmetic_eq_of_has_deriv_lem : (τ : ℂ).im = y := by
        change ((y : ℂ) * Complex.I).im = y
        rw [Complex.mul_I_im, Complex.ofReal_re]
      rw [norm_qParam, core_arithmetic_eq_of_has_deriv_lem, hy]
      have : -2 * π * (-Real.log r / (2 * π)) / 1 = Real.log r := by
        field_simp
      rw [this, Real.exp_log h_finrank_lt_hyp_28]
    refine p.le_radius_of_tendsto (l := 0) ?_
    simpa [p, norm_mul, norm_pow, hq] using (hc τ).summable.tendsto_atTop_zero.norm
  have hsum : ∀ z, p.sum z = ∑' n, (c n : ℂ) * z ^ n := fun z ↦ by
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  refine ⟨p.sum, ?_, ?_, fun τ ↦ ?_⟩
  · have hball : ball (0 : ℂ) 1 = eball 0 1 := by
      simpa using (Metric.eball_coe (x := (0 : ℂ)) (ε := 1)).symm
    rw [hball]
    exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).differentiableOn.mono
      (eball_subset_eball hr)
  · change FormalMultilinearSeries.ofScalarsSum _ 0 = 1
    simp [hc0]
  · rw [hsum, (hc τ).tsum_eq]

private def normDef_16 (x : ℕ × ℕ × ℕ) : ℂ :=
  Complex.exp (((2 * π * x.2.1 / x.2.2 : ℝ) : ℂ) * Complex.I)

private lemma norm_eq_lem_154 (x : ℕ × ℕ × ℕ) : ‖normDef_16 x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private def IsMatrixLinearExistsPred462 (m : ℕ) (x : ℕ × ℕ × ℕ) : ℕ := max m (x.1 ^ 2)

private def mvpolyPolyDef_6 (J : ℂ → ℂ) (m : ℕ) (x : ℕ × ℕ × ℕ) (t : ℂ) : ℂ :=
  t ^ (IsMatrixLinearExistsPred462 m x - m) * J (t ^ m) -
    (normDef_16 x)⁻¹ * t ^ (IsMatrixLinearExistsPred462 m x - x.1 ^ 2) * J (normDef_16 x * t ^ (x.1 ^ 2))

private lemma matrix_linear_ne_zero_lem_580 {m : ℕ} (hm : 0 < m) (τ : ℍ) :
    qParam 1 (τ : ℂ) = qParam m τ ^ m := by
  rw [qParam, qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

private lemma combinatorics_graph_eq_lem_110 {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ coreArithmeticDef_1772 m) (τ : ℍ) :
    qParam 1 (coreArithmeticDef_1466 x τ : ℂ) = normDef_16 x * qParam m τ ^ (x.1 ^ 2) := by
  obtain ⟨matrix_det_le_of_cont_lem, hm0, -⟩ := core_arithmetic_iff_lem_312.1 hx
  have ha : (x.1 : ℂ) ≠ 0 := by
    rintro h
    exact hm0 (by rw [← matrix_det_le_of_cont_lem, Nat.cast_eq_zero.1 h, zero_mul])
  have hd : (x.2.2 : ℂ) ≠ 0 := by
    rintro h
    exact hm0 (by rw [← matrix_det_le_of_cont_lem, Nat.cast_eq_zero.1 h, mul_zero])
  rw [core_arithmetic_eq_lem_1288 hx, normDef_16, qParam, qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [← matrix_det_le_of_cont_lem]
  push_cast
  field_simp
  ring

private lemma combinatorics_graph_eq_lem_2550 {J : ℂ → ℂ} (matrix_eq_zero_lem_168 : ∀ τ : ℍ, qParam 1 τ * discrDef_10 τ = J (qParam 1 τ))
    {m : ℕ} (hm : 0 < m) {x : ℕ × ℕ × ℕ} (hx : x ∈ coreArithmeticDef_1772 m) (τ : ℍ) :
    mvpolyPolyDef_6 J m x (qParam m τ) =
      qParam m τ ^ IsMatrixLinearExistsPred462 m x * (discrDef_10 τ - discrDef_10 (coreArithmeticDef_1466 x τ)) := by
  have hw : normDef_16 x ≠ 0 := Complex.exp_ne_zero _
  have h1 : qParam m τ ^ (IsMatrixLinearExistsPred462 m x - m) * qParam m τ ^ m = qParam m τ ^ IsMatrixLinearExistsPred462 m x :=
    pow_sub_mul_pow _ (le_max_left _ _)
  have h2 : qParam m τ ^ (IsMatrixLinearExistsPred462 m x - x.1 ^ 2) * qParam m τ ^ (x.1 ^ 2) =
      qParam m τ ^ IsMatrixLinearExistsPred462 m x :=
    pow_sub_mul_pow _ (le_max_right _ _)
  rw [mvpolyPolyDef_6, ← matrix_linear_ne_zero_lem_580 hm τ, ← combinatorics_graph_eq_lem_110 hx τ, ← matrix_eq_zero_lem_168 τ,
    ← matrix_eq_zero_lem_168 (coreArithmeticDef_1466 x τ), matrix_linear_ne_zero_lem_580 hm τ, combinatorics_graph_eq_lem_110 hx τ]
  calc _ = (qParam m τ ^ (IsMatrixLinearExistsPred462 m x - m) * qParam m τ ^ m) * discrDef_10 τ -
        ((normDef_16 x)⁻¹ * normDef_16 x) *
          (qParam m τ ^ (IsMatrixLinearExistsPred462 m x - x.1 ^ 2) * qParam m τ ^ (x.1 ^ 2)) *
            discrDef_10 (coreArithmeticDef_1466 x τ) := by ring
    _ = _ := by rw [h1, h2, inv_mul_cancel₀ hw]; ring

private lemma diff_on_diff_prop_lem_30 {J : ℂ → ℂ} (matrix_eq_zero_lem_168 : DifferentiableOn ℂ J (ball 0 1))
    {m : ℕ} (hm : 0 < m) {x : ℕ × ℕ × ℕ} (hx : x ∈ coreArithmeticDef_1772 m) :
    DifferentiableOn ℂ (mvpolyPolyDef_6 J m x) (ball 0 1) := by
  obtain ⟨matrix_det_le_of_cont_lem, hm0, -⟩ := core_arithmetic_iff_lem_312.1 hx
  have ha : x.1 ^ 2 ≠ 0 := pow_ne_zero _ fun h ↦ hm0 (by rw [← matrix_det_le_of_cont_lem, h, zero_mul])
  have h1 : Set.MapsTo (fun t : ℂ ↦ t ^ m) (ball 0 1) (ball 0 1) := fun t ht ↦ by
    simp only [mem_ball, dist_zero_right, norm_pow] at ht ⊢
    exact pow_lt_one₀ (norm_nonneg _) ht hm.ne'
  have h2 : Set.MapsTo (fun t : ℂ ↦ normDef_16 x * t ^ (x.1 ^ 2)) (ball 0 1) (ball 0 1) :=
    fun t ht ↦ by
      simp only [mem_ball, dist_zero_right, norm_mul, norm_pow, norm_eq_lem_154, one_mul] at ht ⊢
      exact pow_lt_one₀ (norm_nonneg _) ht ha
  have hp : ∀ n : ℕ, DifferentiableOn ℂ (fun t : ℂ ↦ t ^ n) (ball 0 1) := fun n ↦
    (differentiable_pow n).differentiableOn
  exact ((hp _).mul (matrix_eq_zero_lem_168.comp (hp m) h1)).sub
    (((differentiableOn_const _).mul (hp _)).mul
      (matrix_eq_zero_lem_168.comp ((differentiableOn_const _).mul (hp _)) h2))

private lemma norm_eq_lem_14 {J : ℂ → ℂ} (h_lt_hyp_1466 : J 0 = 1) {m : ℕ} (hsq : ¬IsSquare m)
    {x : ℕ × ℕ × ℕ} (hx : x ∈ coreArithmeticDef_1772 m) : ‖mvpolyPolyDef_6 J m x 0‖ = 1 := by
  obtain ⟨matrix_det_le_of_cont_lem, hm0, -⟩ := core_arithmetic_iff_lem_312.1 hx
  have ha : x.1 ^ 2 ≠ 0 := pow_ne_zero _ fun h ↦ hm0 (by rw [← matrix_det_le_of_cont_lem, h, zero_mul])
  have coeff_ne_zero_of_val_lem : x.1 ^ 2 ≠ m := fun h ↦ hsq ⟨x.1, by rw [← h, sq]⟩
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
  · have he : IsMatrixLinearExistsPred462 m x = m := max_eq_left h.le
    simp [mvpolyPolyDef_6, he, h_lt_hyp_1466, zero_pow (Nat.sub_ne_zero_of_lt h), zero_pow ha, zero_pow hm0]
  · have he : IsMatrixLinearExistsPred462 m x = x.1 ^ 2 := max_eq_right h.le
    simp [mvpolyPolyDef_6, he, h_lt_hyp_1466, zero_pow (Nat.sub_ne_zero_of_lt h), zero_pow ha, zero_pow hm0,
      norm_eq_lem_154]

private lemma disjoint_sum_mem_lem (m : ℕ) : m ∣ ∑ x ∈ coreArithmeticDef_1772 m, IsMatrixLinearExistsPred462 m x := by
  have hdisj : (m.divisorsAntidiagonal : Set (ℕ × ℕ)).PairwiseDisjoint
      fun ad ↦ (Finset.range ad.2).image fun b ↦ (ad.1, b, ad.2) := by
    intro ad _ core_arithmetic_le_lem_4580 _ coeff_ne_zero_of_val_lem
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b', -, h⟩ := Finset.mem_image.1 hx'
    simp only [Prod.mk.injEq] at h
    exact coeff_ne_zero_of_val_lem (Prod.ext h.1 h.2.2).symm
  rw [coreArithmeticDef_1772, Finset.sum_biUnion hdisj]
  refine Finset.dvd_sum fun ad matrix_det_le_of_cont_lem ↦ ?_
  rw [Finset.sum_image fun b _ c _ h ↦ by simpa using h]
  simp only [IsMatrixLinearExistsPred462, Finset.sum_const, Finset.card_range, smul_eq_mul]
  obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.1 matrix_det_le_of_cont_lem
  rcases le_total m (ad.1 ^ 2) with h | h
  · rw [max_eq_right h]
    exact ⟨ad.1, by rw [← hmul]; ring⟩
  · rw [max_eq_left h]
    exact dvd_mul_left _ _

theorem norm_prod_mem_lem_12 {m : ℕ} (hm : 0 < m) (hsq : ¬IsSquare m) :
    ∃ a : ℕ, ∃ c : ℕ → ℂ, ‖c 0‖ = 1 ∧ CombinatoricsGraphNs836 1 a c
      fun τ ↦ ∏ x ∈ coreArithmeticDef_1772 m, (discrDef_10 τ - discrDef_10 (coreArithmeticDef_1466 x τ)) := by
  obtain ⟨J, h_disjoint_hyp_26, h_lt_hyp_1466, matrix_eq_zero_lem_168⟩ := combinatorics_graph_eq_of_diff_on_diff_lem_2
  have : NeZero m := ⟨hm.ne'⟩
  set f : ℍ → ℂ := fun τ ↦ ∏ x ∈ coreArithmeticDef_1772 m, (discrDef_10 τ - discrDef_10 (coreArithmeticDef_1466 x τ))
    with hf
  let G : ℂ → ℂ := fun t ↦ ∏ x ∈ coreArithmeticDef_1772 m, mvpolyPolyDef_6 J m x t
  let E := ∑ x ∈ coreArithmeticDef_1772 m, IsMatrixLinearExistsPred462 m x
  have h_eq_hyp_7670 : DifferentiableOn ℂ G (ball 0 1) :=
    DifferentiableOn.fun_finsetProd fun x hx ↦ diff_on_diff_prop_lem_30 h_disjoint_hyp_26 hm hx
  have hGf : ∀ τ : ℍ, G (qParam m τ) = qParam m τ ^ E * f τ := by
    intro τ
    simp only [G, f, E, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x hx ↦ combinatorics_graph_eq_lem_2550 matrix_eq_zero_lem_168 hm hx τ
  let e : ℕ → ℂ := fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n G 0
  have matrix_linear_eq_lem_5150 : CombinatoricsGraphNs836 m E e f := by
    intro τ
    have hT : qParam m τ ∈ ball (0 : ℂ) 1 := by
      simpa using UpperHalfPlane.norm_qParam_lt_one m τ
    rw [← hGf]
    convert Complex.hasSum_taylorSeries_on_ball h_eq_hyp_7670 hT using 1
    ext n
    simp only [e, sub_zero, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hper : ∀ τ, f (ModularGroup.T • τ) = f τ := by
    have h : ∀ σ, f σ = (prodDef_144 m σ).eval (discrDef_10 σ) := fun σ ↦ by
      simp [f, prodDef_144, Polynomial.eval_prod]
    intro τ
    rw [h, h, core_arithmetic_eq_lem_5024, matrix_mem_lem_76]
  have hE : E % m = 0 := Nat.mod_eq_zero_of_dvd (disjoint_sum_mem_lem m)
  refine ⟨E / m, fun n ↦ e (m * n + E % m), ?_, matrix_linear_eq_lem_5150.core_arithmetic_prop_lem_28 hm hper⟩
  simp only [hE, mul_zero, add_zero, e, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    iteratedDeriv_zero, G, norm_prod]
  exact Finset.prod_eq_one fun x hx ↦ norm_eq_lem_14 h_lt_hyp_1466 hsq hx

end CoreArithmeticNs1176
