import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ContStruct10

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

section h_step_hyp_18976

variable {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
  {S : Set (WittSubspaceNs134 g d e)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {g' : ℕ}

private def IsAbsExistsPred90 (X : ConvexMeasureNs2114 S Γ g') (φ : complexAnalyticDef_90 g' → ℝ) (w : d → ℂ) : Set ℝ :=
  {x | ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = x}

private def IsComplexAnalyticMemPred14 (X : ConvexMeasureNs2114 S Γ g') (φ : complexAnalyticDef_90 g' → ℝ) (w : d → ℂ) : ℝ :=
  sSup (IsAbsExistsPred90 X φ w)

omit [Fintype d] [Fintype e] in
private theorem complex_analytic_eq_lem_404 (X : ConvexMeasureNs2114 S Γ g') {φ : complexAnalyticDef_90 g' → ℝ}
    (hφ : ∀ γ : Γ, ∀ v ∈ ArtinGaloisNs2080 g', φ (complexAnalyticDef_36 (X.π γ) v) = φ v)
    {γ : IsMultiplicativeSpectrumPoint g} (hγ : γ ∈ Γ) {p : WittSubspaceNs134 g d e} (hp : p ∈ S) :
    φ (X.pr (complexAnalyticDef_36 γ p.2.1)) = φ (X.pr p.2.1) := by
  have h1 : X.pr (complexAnalyticDef_36 γ p.2.1) = complexAnalyticDef_36 (X.π ⟨γ, hγ⟩) (X.pr p.2.1) := X.zmod_eq_lem_226 ⟨γ, hγ⟩ p hp
  rw [h1]
  exact hφ _ _ (X.matrix_linear_eq_lem_6810 p hp).2

private theorem analytic_mem_of_mvpoly_poly_lem_6 (hS : AnalyticMvpolyPolyStruct h S Γ) (X : ConvexMeasureNs2114 S Γ g') {φ : complexAnalyticDef_90 g' → ℝ}
    (hφ : ∀ γ : Γ, ∀ v ∈ ArtinGaloisNs2080 g', φ (complexAnalyticDef_36 (X.π γ) v) = φ v)
    {polynomial_rings_lt_lem_158 : d → ℂ} (hw0 : MvPolynomial.eval polynomial_rings_lt_lem_158 h ≠ 0) :
    ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → TensorLiouvilleUltraNs g e), 𝓑.Finite ∧
      (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (ball polynomial_rings_lt_lem_158 r) ∧ ∀ w ∈ ball polynomial_rings_lt_lem_158 r, (w, σ w) ∈ S) ∧
      ∀ w ∈ ball polynomial_rings_lt_lem_158 r, IsAbsExistsPred90 X φ w = (fun σ => φ (X.pr (σ w).1)) '' 𝓑 := by
  obtain ⟨r, hr, 𝓑, hfin, hB, hcov⟩ := hS.loc polynomial_rings_lt_lem_158 hw0
  refine ⟨r, hr, 𝓑, hfin, hB, fun w hw => ?_⟩
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, σ, hσ, hq'⟩ := hcov (w, q) hq hw
    refine ⟨σ, hσ, ?_⟩
    have hq'' : q = IsAbsEqPred26 γ (σ w) := hq'
    rw [hq'']
    exact (complex_analytic_eq_lem_404 X hφ hγ (p := (w, σ w)) ((hB σ hσ).2 w hw)).symm
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ w, (hB σ hσ).2 w hw, rfl⟩

private theorem complex_analytic_le_of_mvpoly_poly_lem_2 (core_arithmetic_eq_lem_7086 : MatrixZmodStruct) (hS : AnalyticMvpolyPolyStruct h S Γ) (coeff_ne_zero_of_val_lem : S.Nonempty) (X : ConvexMeasureNs2114 S Γ g')
    {φ : complexAnalyticDef_90 g' → ℝ} (hφ : ∀ γ : Γ, ∀ v ∈ ArtinGaloisNs2080 g', φ (complexAnalyticDef_36 (X.π γ) v) = φ v)
    {w : d → ℂ} (hw : MvPolynomial.eval w h ≠ 0) :
    IsComplexAnalyticMemPred14 X φ w ∈ IsAbsExistsPred90 X φ w ∧ ∀ x ∈ IsAbsExistsPred90 X φ w, x ≤ IsComplexAnalyticMemPred14 X φ w := by
  obtain ⟨r, hr, 𝓑, hfin, -, zmodDef_48⟩ := analytic_mem_of_mvpoly_poly_lem_6 hS X hφ hw
  have h_eq_hyp_2454 : (IsAbsExistsPred90 X φ w).Finite := by
    rw [zmodDef_48 w (mem_ball_self hr)]
    exact hfin.image _
  obtain ⟨q, hq⟩ := core_arithmetic_eq_lem_7086 g d e h S Γ hS coeff_ne_zero_of_val_lem w hw
  have h_eq_hyp_4370 : (IsAbsExistsPred90 X φ w).Nonempty := ⟨_, q, hq, rfl⟩
  exact ⟨h_eq_hyp_4370.csSup_mem h_eq_hyp_2454, fun x hx => le_csSup h_eq_hyp_2454.bddAbove hx⟩

omit [Fintype d] in
private theorem mvpoly_poly_iff_lem_70 {w : d → ℂ} (w' : d → ℂ) (hw : MvPolynomial.eval w h ≠ 0) :
    ∃ Z : Finset ℂ, ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0 := by
  classical
  have key : ∀ (t : ℂ) (p : MvPolynomial d ℂ),
      (MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.X * Polynomial.C (w' i - w i))
        p).eval t = MvPolynomial.eval (w + t • (w' - w)) p := by
    intro t p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp_all
    | mul_X p i hp => simp_all
  obtain ⟨P, h_step_hyp_50862⟩ : ∃ P : Polynomial ℂ, P =
      MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.X * Polynomial.C (w' i - w i)) h :=
    ⟨_, rfl⟩
  have hP0 : P ≠ 0 := by
    intro hP
    have h0 : P.eval 0 = MvPolynomial.eval w h := by
      rw [h_step_hyp_50862, key, zero_smul, add_zero]
    rw [hP, Polynomial.eval_zero] at h0
    exact hw h0.symm
  refine ⟨P.roots.toFinset, fun t => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, h_step_hyp_50862, key]

private theorem diff_eq_of_matrix_lem_4 (core_arithmetic_eq_lem_7086 : MatrixZmodStruct) (hS : AnalyticMvpolyPolyStruct h S Γ) (coeff_ne_zero_of_val_lem : S.Nonempty) (X : ConvexMeasureNs2114 S Γ g')
    {φ : complexAnalyticDef_90 g' → ℝ} (h_step_hyp_57654 : AnalyticLogStruct φ) (hφ : ∀ γ : Γ, ∀ v ∈ ArtinGaloisNs2080 g', φ (complexAnalyticDef_36 (X.π γ) v) = φ v)
    (w w' : d → ℂ) {t0 : ℂ} (matrix_linear_exists_lem_1318 : MvPolynomial.eval (w + t0 • (w' - w)) h ≠ 0) :
    ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
      (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ derivDef_38 f t ∧
        f t ≤ IsComplexAnalyticMemPred14 X φ (w + t • (w' - w))) ∧
      ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = IsComplexAnalyticMemPred14 X φ (w + t • (w' - w)) := by
  set v := w' - w with core_arithmetic_eq_lem_15176
  obtain ⟨r', hr', 𝓑, hfin, hB, hV⟩ := analytic_mem_of_mvpoly_poly_lem_6 hS X hφ matrix_linear_exists_lem_1318
  have hpos : (0 : ℝ) < ‖v‖ + 1 := by positivity
  have hball : ∀ t ∈ ball t0 (r' / (‖v‖ + 1)), w + t • v ∈ ball (w + t0 • v) r' := by
    intro t ht
    rw [mem_ball, dist_eq_norm] at ht ⊢
    rw [lt_div_iff₀ hpos] at ht
    have : w + t • v - (w + t0 • v) = (t - t0) • v := by rw [sub_smul]; abel
    rw [this, norm_smul]
    nlinarith [norm_nonneg (t - t0), norm_nonneg v]
  refine ⟨r' / (‖v‖ + 1), div_pos hr' hpos,
    (fun σ t => φ (X.pr (σ (w + t • v)).1)) '' 𝓑, hfin.image _, ?_, ?_⟩
  · rintro f ⟨σ, hσ, rfl⟩ t ht
    have h_mem_hyp_3954 : (w + t • v, σ (w + t • v)) ∈ S := (hB σ hσ).2 _ (hball t ht)
    have hpr := X.matrix_linear_eq_lem_6810 _ h_mem_hyp_3954
    have h_step_hyp_45128 : AnalyticAt ℂ (fun s : ℂ => w + s • v) t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have h_step_hyp_40506 : AnalyticAt ℂ σ (w + t • v) := (hB σ hσ).1 _ (hball t ht)
    have hτ : AnalyticAt ℂ (fun s : ℂ => X.pr (σ (w + s • v)).1) t :=
      AnalyticAt.comp (g := X.pr) (f := fun s : ℂ => (σ (w + s • v)).1) hpr.1
        (AnalyticAt.comp (g := Prod.fst) (f := fun s : ℂ => σ (w + s • v)) analyticAt_fst
          (AnalyticAt.comp (g := σ) (f := fun s : ℂ => w + s • v) h_step_hyp_40506 h_step_hyp_45128))
    refine ⟨?_, h_step_hyp_57654.sub _ t hτ hpr.2, ?_⟩
    · exact AnalyticAt.comp (g := φ) (f := fun s : ℂ => X.pr (σ (w + s • v)).1) (h_step_hyp_57654.matrix_linear_eq_lem_6810 _ hpr.2)
        (hτ.restrictScalars (𝕜 := ℝ))
    · have hw : MvPolynomial.eval (w + t • v) h ≠ 0 := (hS.mem _ h_mem_hyp_3954).1
      exact (complex_analytic_le_of_mvpoly_poly_lem_2 core_arithmetic_eq_lem_7086 hS coeff_ne_zero_of_val_lem X hφ hw).2 _ ⟨_, h_mem_hyp_3954, rfl⟩
  · intro t ht
    have h0 := (complex_analytic_le_of_mvpoly_poly_lem_2 core_arithmetic_eq_lem_7086 hS coeff_ne_zero_of_val_lem X hφ matrix_linear_exists_lem_1318).1
    rw [hV _ (mem_ball_self hr')] at h0
    obtain ⟨h_step_hyp_7516, h_le_hyp_11494, -⟩ := h0
    have hw : MvPolynomial.eval (w + t • v) h ≠ 0 :=
      (hS.mem _ ((hB h_step_hyp_7516 h_le_hyp_11494).2 _ (hball t ht))).1
    have hm := (complex_analytic_le_of_mvpoly_poly_lem_2 core_arithmetic_eq_lem_7086 hS coeff_ne_zero_of_val_lem X hφ hw).1
    rw [hV _ (hball t ht)] at hm
    obtain ⟨σ, hσ, h_zmod_eq_hyp_50⟩ := hm
    exact ⟨_, ⟨σ, hσ, rfl⟩, h_zmod_eq_hyp_50⟩

private theorem log_exp_le_of_mvpoly_poly_lem (val_fld_4228 : IsMvpolyPolyAnalyticExistsPred8) (hS : AnalyticMvpolyPolyStruct h S Γ) (X : ConvexMeasureNs2114 S Γ g') {φ : complexAnalyticDef_90 g' → ℝ}
    (h_step_hyp_57654 : AnalyticLogStruct φ) (hφ : ∀ γ : Γ, ∀ v ∈ ArtinGaloisNs2080 g', φ (complexAnalyticDef_36 (X.π γ) v) = φ v) (F : ℂ → d → ℂ)
    (hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ Real.exp (-(2 * Real.pi)) →
      ∀ x ∈ IsAbsExistsPred90 X φ (F z), x ≤ C + C * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) := by
  classical
  set f : ℂ → d → ℂ := fun u => F (cexp (2 * Real.pi * I * u)) with h_step_hyp_24744
  have hnorm : ∀ u : ℂ, ‖cexp (2 * Real.pi * I * u)‖ = Real.exp (-(2 * Real.pi * u.im)) := by
    intro u
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have core_arithmetic_prop_lem_2620 : ∀ u ∈ MatrixLinearNs4, 0 < ‖cexp (2 * Real.pi * I * u)‖ ∧ ‖cexp (2 * Real.pi * I * u)‖ < 1 := by
    intro u hu
    have hu' : 0 < u.im := hu
    rw [hnorm]
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
    have := Real.pi_pos
    nlinarith
  have hopen : IsOpen MatrixLinearNs4 := isOpen_lt continuous_const Complex.continuous_im
  have hdiff : DifferentiableOn ℂ f MatrixLinearNs4 := by
    intro u hu
    obtain ⟨h0, h1⟩ := core_arithmetic_prop_lem_2620 u hu
    have matrix_linear_eq_lem_5150 : DifferentiableAt ℂ (fun u : ℂ => cexp (2 * Real.pi * I * u)) u :=
      ((differentiableAt_id.const_mul (2 * Real.pi * I)).cexp)
    exact ((hF _ h0 h1).1.comp u matrix_linear_eq_lem_5150).differentiableWithinAt
  have h_ne_zero_hyp_1272 : AnalyticOnNhd ℂ f MatrixLinearNs4 := hdiff.analyticOnNhd hopen
  have hfne : ∀ u ∈ MatrixLinearNs4, MvPolynomial.eval (f u) h ≠ 0 := fun u hu =>
    (hF _ (core_arithmetic_prop_lem_2620 u hu).1 (core_arithmetic_prop_lem_2620 u hu).2).2
  obtain ⟨C, hC⟩ := val_fld_4228 g d e h S Γ hS g' X φ h_step_hyp_57654 hφ f h_ne_zero_hyp_1272 hfne
  refine ⟨|C|, abs_nonneg C, fun z h_step_hyp_21172 matrix_linear_eq_lem_13028 x hx => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hx
  have hpi := Real.pi_pos
  have hz : z ≠ 0 := norm_pos_iff.mp h_step_hyp_21172
  have diff_on_diff_exists_lem_8 : Real.log ‖z‖ ≤ -(2 * Real.pi) := (Real.log_le_iff_le_exp h_step_hyp_21172).mpr matrix_linear_eq_lem_13028
  set u : ℂ := ⟨Complex.arg z / (2 * Real.pi), -Real.log ‖z‖ / (2 * Real.pi)⟩ with hu
  have h_step_hyp_13926 : cexp (2 * Real.pi * I * u) = z := by
    have : 2 * Real.pi * I * u = Complex.log z := by
      apply Complex.ext
      · simp [hu, Complex.mul_re, Complex.mul_im, Complex.log_re]
        field_simp
      · simp [hu, Complex.mul_re, Complex.mul_im, Complex.log_im]
        field_simp
    rw [this, Complex.exp_log hz]
  have hfu : f u = F z := by simp only [h_step_hyp_24744, h_step_hyp_13926]
  have core_arithmetic_eq_of_has_deriv_lem_2 : |u.re| ≤ 1 := by
    have ha := Complex.abs_arg_le_pi z
    simp only [hu]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_le_one (by positivity)]
    linarith
  have core_arithmetic_eq_of_has_deriv_lem : 1 ≤ u.im := by
    simp only [hu]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hb := hC u core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem q (by rw [hfu]; exact hq)
  have hl : 0 ≤ Real.log u.im := Real.log_nonneg core_arithmetic_eq_of_has_deriv_lem
  have hui : u.im = -Real.log ‖z‖ / (2 * Real.pi) := rfl
  rw [hui] at hb hl
  calc φ (X.pr q.1) ≤ C + C * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) := hb
    _ ≤ |C| + |C| * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) :=
      add_le_add (le_abs_self C) (mul_le_mul_of_nonneg_right (le_abs_self C) hl)

private theorem log_eventually_lem_12 (C k : ℝ) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∀ᶠ L in atTop, M ≤ L ∧ C + C * Real.log ((L + k) / (2 * Real.pi)) ≤ ε * L := by
  have hpi : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hc : 0 < ε / (2 * (|C| + 1)) := by positivity
  have diff_on_diff_exists_lem_8 := Real.isLittleO_log_id_atTop.bound hc
  filter_upwards [diff_on_diff_exists_lem_8, eventually_ge_atTop M, eventually_ge_atTop (2 * |C| / ε),
    eventually_ge_atTop (|k| / (2 * Real.pi - 1)), eventually_ge_atTop (2 * Real.pi + |k|)]
    with L hL hM hC schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694
  refine ⟨hM, ?_⟩
  have hk := le_abs_self k
  have hk' := neg_abs_le k
  have h_lt_hyp_998 : 0 < L := by linarith [abs_nonneg k]
  have hy1 : 1 ≤ (L + k) / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h_le_hyp_3308 : |k| ≤ L * (2 * Real.pi - 1) := (div_le_iff₀ (by linarith)).mp schemes_curves_mem_lem_272
  have hyL : (L + k) / (2 * Real.pi) ≤ L := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h_ne_zero_hyp_608 : 0 ≤ Real.log ((L + k) / (2 * Real.pi)) := Real.log_nonneg hy1
  have h_step_hyp_45838 : Real.log ((L + k) / (2 * Real.pi)) ≤ Real.log L := Real.log_le_log (by linarith) hyL
  have hL' : Real.log L ≤ ε / (2 * (|C| + 1)) * L := by
    have := le_abs_self (Real.log L)
    simp only [Real.norm_eq_abs, id, abs_of_pos h_lt_hyp_998] at hL
    linarith
  have hC' : 2 * |C| ≤ ε * L := by
    have := (div_le_iff₀ hε).mp hC; linarith
  have h_eq_hyp_7502 : |C| * (ε / (2 * (|C| + 1)) * L) ≤ ε * L / 2 := by
    have h1 : |C| / (|C| + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : |C| * (ε / (2 * (|C| + 1)) * L) = |C| / (|C| + 1) * (ε * L / 2) := by
      field_simp
    rw [h2]; exact mul_le_of_le_one_left (by positivity) h1
  calc C + C * Real.log ((L + k) / (2 * Real.pi))
      ≤ |C| + |C| * Real.log ((L + k) / (2 * Real.pi)) :=
        add_le_add (le_abs_self C) (mul_le_mul_of_nonneg_right (le_abs_self C) h_ne_zero_hyp_608)
    _ ≤ |C| + |C| * (ε / (2 * (|C| + 1)) * L) := by
        gcongr; exact h_step_hyp_45838.trans hL'
    _ ≤ ε * L := by linarith

private theorem log_norm_eventually_of_mvpoly_poly_lem_2 (core_arithmetic_eq_lem_7086 : MatrixZmodStruct) (val_fld_4228 : IsMvpolyPolyAnalyticExistsPred8) (hS : AnalyticMvpolyPolyStruct h S Γ) (coeff_ne_zero_of_val_lem : S.Nonempty)
    (X : ConvexMeasureNs2114 S Γ g') {φ : complexAnalyticDef_90 g' → ℝ} (h_step_hyp_57654 : AnalyticLogStruct φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ ArtinGaloisNs2080 g', φ (complexAnalyticDef_36 (X.π γ) v) = φ v) (w w' : d → ℂ) (Z : Finset ℂ)
    (IsConvexMeasureExistsPred82 : ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0) {a : ℂ} {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] a, IsComplexAnalyticMemPred14 X φ (w + t • (w' - w)) ≤ ε * -Real.log ‖t - a‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (Z.erase a).finite_toSet.isClosed.isOpen_compl a (by simp)
  have hoff : ∀ t : ℂ, t ≠ a → dist t a < r →
      MvPolynomial.eval (w + t • (w' - w)) h ≠ 0 := by
    intro t core_arithmetic_prop_lem_2528 hdist h0
    have := hball (mem_ball.mpr hdist)
    exact this (by simpa [Finset.mem_erase, core_arithmetic_prop_lem_2528] using (IsConvexMeasureExistsPred82 t).2 h0)
  set F : ℂ → d → ℂ := fun z => w + (a + (r : ℂ) * z) • (w' - w) with h_step_hyp_33128
  have hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0 := by
    intro z h_step_hyp_21172 matrix_linear_eq_lem_13028
    refine ⟨by fun_prop, hoff _ ?_ ?_⟩
    · intro he
      have : (r : ℂ) * z = 0 := by linear_combination he
      rcases mul_eq_zero.mp this with h1 | h1
      · exact hr.ne' (by exact_mod_cast h1)
      · exact h_step_hyp_21172.ne' (by simp [h1])
    · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]
      nlinarith
  obtain ⟨C, -, hC⟩ := log_exp_le_of_mvpoly_poly_lem val_fld_4228 hS X h_step_hyp_57654 hφ F hF
  have hlim : Tendsto (fun t : ℂ => -Real.log ‖t - a‖) (𝓝[≠] a) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE a))
  filter_upwards [hlim.eventually (log_eventually_lem_12 C (Real.log r) hε (2 * Real.pi - Real.log r)),
    self_mem_nhdsWithin] with t ⟨hM, hbound⟩ core_arithmetic_prop_lem_2528
  have h_ne_zero_hyp_278 : t - a ≠ 0 := sub_ne_zero.mpr core_arithmetic_prop_lem_2528
  have hn : 0 < ‖t - a‖ := norm_pos_iff.mpr h_ne_zero_hyp_278
  set z : ℂ := (t - a) / (r : ℂ) with h_step_hyp_5108
  have h_finrank_hyp : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h_step_hyp_10432 : F z = w + t • (w' - w) := by
    simp only [h_step_hyp_33128, h_step_hyp_5108]; congr 2; field_simp; ring
  have h_mem_hyp_3560 : ‖z‖ = ‖t - a‖ / r := by
    rw [h_step_hyp_5108, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have h_step_hyp_21172 : 0 < ‖z‖ := by rw [h_mem_hyp_3560]; positivity
  have h_log_norm_hyp_2 : -Real.log ‖z‖ = -Real.log ‖t - a‖ + Real.log r := by
    rw [h_mem_hyp_3560, Real.log_div hn.ne' hr.ne']; ring
  have hzs : ‖z‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [← Real.log_le_iff_le_exp h_step_hyp_21172]; linarith
  have matrix_linear_eq_lem_13028 : ‖z‖ < 1 := hzs.trans_lt (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have h_abs_eq_hyp_10 := (hF z h_step_hyp_21172 matrix_linear_eq_lem_13028).2
  rw [h_step_hyp_10432] at h_abs_eq_hyp_10
  have hmem := (complex_analytic_le_of_mvpoly_poly_lem_2 core_arithmetic_eq_lem_7086 hS coeff_ne_zero_of_val_lem X hφ h_abs_eq_hyp_10).1
  rw [← h_step_hyp_10432] at hmem
  have := hC z h_step_hyp_21172 hzs _ hmem
  rw [h_step_hyp_10432, h_log_norm_hyp_2] at this
  linarith

private theorem log_norm_eventually_of_mvpoly_poly_lem_4 (core_arithmetic_eq_lem_7086 : MatrixZmodStruct) (val_fld_4228 : IsMvpolyPolyAnalyticExistsPred8) (hS : AnalyticMvpolyPolyStruct h S Γ) (coeff_ne_zero_of_val_lem : S.Nonempty)
    (X : ConvexMeasureNs2114 S Γ g') {φ : complexAnalyticDef_90 g' → ℝ} (h_step_hyp_57654 : AnalyticLogStruct φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ ArtinGaloisNs2080 g', φ (complexAnalyticDef_36 (X.π γ) v) = φ v) (w w' : d → ℂ) (Z : Finset ℂ)
    (IsConvexMeasureExistsPred82 : ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in Bornology.cobounded ℂ, IsComplexAnalyticMemPred14 X φ (w + t • (w' - w)) ≤ ε * Real.log ‖t‖ := by
  obtain ⟨R, hR, h_step_hyp_47912⟩ := (Z.finite_toSet.isBounded).exists_pos_norm_lt
  have hoff : ∀ t : ℂ, R < ‖t‖ → MvPolynomial.eval (w + t • (w' - w)) h ≠ 0 := by
    intro t ht h0
    exact absurd (h_step_hyp_47912 t ((IsConvexMeasureExistsPred82 t).2 h0)) (not_lt.mpr ht.le)
  set F : ℂ → d → ℂ := fun z => w + ((R : ℂ) / z) • (w' - w) with h_step_hyp_33128
  have hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0 := by
    intro z h_step_hyp_21172 matrix_linear_eq_lem_13028
    have hz : z ≠ 0 := norm_pos_iff.mp h_step_hyp_21172
    refine ⟨?_, hoff _ ?_⟩
    · exact (((differentiableAt_const _).div differentiableAt_id hz).smul_const _).const_add _
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, lt_div_iff₀ h_step_hyp_21172]
      nlinarith
  obtain ⟨C, -, hC⟩ := log_exp_le_of_mvpoly_poly_lem val_fld_4228 hS X h_step_hyp_57654 hφ F hF
  have hlim : Tendsto (fun t : ℂ => Real.log ‖t‖) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop
  filter_upwards [hlim.eventually (log_eventually_lem_12 C (-Real.log R) hε (2 * Real.pi + Real.log R)),
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with t ⟨hM, hbound⟩ core_arithmetic_eq_lem_1284
  have hn : 0 < ‖t‖ := by linarith
  have matrix_linear_exists_lem_1318 : t ≠ 0 := norm_pos_iff.mp hn
  set z : ℂ := (R : ℂ) / t with h_step_hyp_5108
  have h_step_hyp_58062 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have h_step_hyp_10432 : F z = w + t • (w' - w) := by
    simp only [h_step_hyp_33128, h_step_hyp_5108]; congr 2; field_simp
  have h_mem_hyp_3560 : ‖z‖ = R / ‖t‖ := by
    rw [h_step_hyp_5108, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have h_step_hyp_21172 : 0 < ‖z‖ := by rw [h_mem_hyp_3560]; positivity
  have h_log_norm_hyp_2 : -Real.log ‖z‖ = Real.log ‖t‖ + -Real.log R := by
    rw [h_mem_hyp_3560, Real.log_div hR.ne' hn.ne']; ring
  have hzs : ‖z‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [← Real.log_le_iff_le_exp h_step_hyp_21172]; linarith
  have matrix_linear_eq_lem_13028 : ‖z‖ < 1 := hzs.trans_lt (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have h_abs_eq_hyp_10 := (hF z h_step_hyp_21172 matrix_linear_eq_lem_13028).2
  rw [h_step_hyp_10432] at h_abs_eq_hyp_10
  have hmem := (complex_analytic_le_of_mvpoly_poly_lem_2 core_arithmetic_eq_lem_7086 hS coeff_ne_zero_of_val_lem X hφ h_abs_eq_hyp_10).1
  rw [← h_step_hyp_10432] at hmem
  have := hC z h_step_hyp_21172 hzs _ hmem
  rw [h_step_hyp_10432, h_log_norm_hyp_2] at this
  linarith

private theorem complex_analytic_eq_of_mvpoly_poly_lem_32 (core_arithmetic_eq_lem_7086 : MatrixZmodStruct) (linear_recurrence_eq_lem_500 : CoreArithmeticNs234) (val_fld_4228 : IsMvpolyPolyAnalyticExistsPred8) (hS : AnalyticMvpolyPolyStruct h S Γ)
    (coeff_ne_zero_of_val_lem : S.Nonempty) (X : ConvexMeasureNs2114 S Γ g') {φ : complexAnalyticDef_90 g' → ℝ} (h_step_hyp_57654 : AnalyticLogStruct φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ ArtinGaloisNs2080 g', φ (complexAnalyticDef_36 (X.π γ) v) = φ v) {w w' : d → ℂ}
    (hw : MvPolynomial.eval w h ≠ 0) (hw' : MvPolynomial.eval w' h ≠ 0) :
    IsComplexAnalyticMemPred14 X φ w = IsComplexAnalyticMemPred14 X φ w' := by
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := mvpoly_poly_iff_lem_70 w' hw
  have key := linear_recurrence_eq_lem_500 Z (fun t => IsComplexAnalyticMemPred14 X φ (w + t • (w' - w)))
    (fun t0 matrix_linear_exists_lem_1318 => diff_eq_of_matrix_lem_4 core_arithmetic_eq_lem_7086 hS coeff_ne_zero_of_val_lem X h_step_hyp_57654 hφ w w' (mt (IsConvexMeasureExistsPred82 t0).2 matrix_linear_exists_lem_1318))
    (fun _ _ _ hε => log_norm_eventually_of_mvpoly_poly_lem_2 core_arithmetic_eq_lem_7086 val_fld_4228 hS coeff_ne_zero_of_val_lem X h_step_hyp_57654 hφ w w' Z IsConvexMeasureExistsPred82 hε)
    (fun ε hε => log_norm_eventually_of_mvpoly_poly_lem_4 core_arithmetic_eq_lem_7086 val_fld_4228 hS coeff_ne_zero_of_val_lem X h_step_hyp_57654 hφ w w' Z IsConvexMeasureExistsPred82 hε)
    0 (fun h0 => hw (by simpa using (IsConvexMeasureExistsPred82 0).1 h0)) 1 (fun h1 => hw' (by simpa using (IsConvexMeasureExistsPred82 1).1 h1))
  simpa using key

end h_step_hyp_18976

theorem mvpoly_poly_exists_lem_102 : IsComplexAnalyticEqPred254 := by
  intro core_arithmetic_eq_lem_7086 linear_recurrence_eq_lem_500 val_fld_4228 g d e _ _ h S Γ hS coeff_ne_zero_of_val_lem g' X φ h_step_hyp_57654 hφ
  by_cases hex : ∃ polynomial_rings_lt_lem_158, MvPolynomial.eval polynomial_rings_lt_lem_158 h ≠ 0
  · obtain ⟨polynomial_rings_lt_lem_158, hw0⟩ := hex
    refine ⟨IsComplexAnalyticMemPred14 X φ polynomial_rings_lt_lem_158, fun w hw => ?_⟩
    obtain ⟨⟨q, hq, hqv⟩, -⟩ := complex_analytic_le_of_mvpoly_poly_lem_2 core_arithmetic_eq_lem_7086 hS coeff_ne_zero_of_val_lem X hφ hw
    exact ⟨q, hq, hqv.trans (complex_analytic_eq_of_mvpoly_poly_lem_32 core_arithmetic_eq_lem_7086 linear_recurrence_eq_lem_500 val_fld_4228 hS coeff_ne_zero_of_val_lem X h_step_hyp_57654 hφ hw hw0)⟩
  · exact ⟨0, fun w hw => absurd ⟨w, hw⟩ hex⟩

end MatrixLinearNs2372.MatrixLinearNs1428
