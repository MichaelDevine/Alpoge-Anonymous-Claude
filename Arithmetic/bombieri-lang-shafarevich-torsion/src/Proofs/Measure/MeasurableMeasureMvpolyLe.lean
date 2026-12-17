module
public import Proofs.Measure.MeasureIntegralIntermediateField

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

section matrixComplexDerivDef_17

open Complex Matrix Real

variable {g : ℕ}

private lemma prod_lem_51 :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have h_step_12352 := prod_lem_51 g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) h_step_12352 (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]

private lemma exp_lem_31 {lam C : ℝ} (aux_sym_6910 : 0 < lam) (hC : 0 ≤ C) (a : ℝ) :
    Summable fun n : ℤ => Real.exp (-lam * ((n : ℝ) + a) ^ 2 + C * |(n : ℝ) + a|) := by
  have hs := (summable_pow_mul_jacobiTheta₂_term_bound ((2 * lam * |a| + C) / (2 * π))
    (div_pos aux_sym_6910 pi_pos) 0).mul_left (Real.exp (C * |a|))
  refine hs.of_nonneg_of_le (fun n => (Real.exp_pos _).le) fun n => ?_
  rw [pow_zero, one_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(|a| * |(n : ℝ)|) ≤ a * n := by rw [← abs_mul]; exact neg_abs_le _
  have h2 := mul_le_mul_of_nonneg_left (abs_add_le (n : ℝ) a) hC
  have h3 := mul_le_mul_of_nonneg_left h1 aux_sym_6910.le
  have hpi : π ≠ 0 := pi_pos.ne'
  have h4 : -π * (lam / π * (n : ℝ) ^ 2 - 2 * ((2 * lam * |a| + C) / (2 * π)) * |(n : ℝ)|) =
      -lam * (n : ℝ) ^ 2 + (2 * lam * |a| + C) * |(n : ℝ)| := by
    field_simp
    ring
  rw [Int.cast_abs, h4]
  nlinarith [mul_nonneg aux_sym_6910.le (sq_nonneg a)]

private lemma sum_le_of_matrix_lem_28 (A : Matrix (Fin g) (Fin g) ℝ) (hA : A.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun x => by simp⟩
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have hq : Continuous fun x : Fin g → ℝ => x ⬝ᵥ A *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨y, hyS, aux_sym_2099⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn
    ((NormedSpace.sphere_nonempty).2 zero_le_one) hq.continuousOn
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyS
  have hm : 0 < y ⬝ᵥ A *ᵥ y := by simpa using hA.dotProduct_mulVec_pos hy0
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨(y ⬝ᵥ A *ᵥ y) / g, div_pos hm hg', fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set r := ‖x‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr hx
  have hxS : r⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, ← hr, hr0.ne', abs_of_pos hr0]
  have hle : y ⬝ᵥ A *ᵥ y ≤ (r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x) := aux_sym_2099 hxS
  have aux_sym_3318 : x ⬝ᵥ A *ᵥ x = r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hsum : ∑ j, x j ^ 2 ≤ g * r ^ 2 := by
    calc ∑ j, x j ^ 2 ≤ ∑ _j : Fin g, r ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x j) 2
      _ = g * r ^ 2 := by simp
  calc (y ⬝ᵥ A *ᵥ y) / g * ∑ j, x j ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) / g * (g * r ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (div_pos hm hg').le
    _ = r ^ 2 * (y ⬝ᵥ A *ᵥ y) := by field_simp
    _ ≤ r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
    _ = x ⬝ᵥ A *ᵥ x := aux_sym_3318.symm

private def complexSumDef_29 (u : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, u j • ContinuousLinearMap.proj j

private lemma eq_of_complex_lem_699 (u v : Fin g → ℂ) : complexSumDef_29 u v = u ⬝ᵥ v := by
  simp [complexSumDef_29, dotProduct]

private lemma norm_sum_le_of_complex_lem_29 (u : Fin g → ℂ) : ‖complexSumDef_29 u‖ ≤ ∑ j, ‖u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  rw [eq_of_complex_lem_699, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)

private def matrixComplexDef_115 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  cexp (π * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j))

private lemma of_complex_lem_341 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ) (z : Fin g → ℂ) :
    (π * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
      2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j)).re =
      -π * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * π * ∑ j, u j * (z j).im := by
  simp [dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma norm_exp_le_of_matrix_lem_10 (τ : Matrix (Fin g) (Fin g) ℂ) {lam R C : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (h_step_51366 : 2 * π * R ≤ C) (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖matrixComplexDef_115 τ u b z‖ ≤ ∏ j, Real.exp (-(π * lam) * u j ^ 2 + C * |u j|) := by
  rw [matrixComplexDef_115, Complex.norm_exp, of_complex_lem_341, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have h_step_12338 : ∀ j, -(u j * (z j).im) ≤ R * |u j| := fun j => by
    calc -(u j * (z j).im) ≤ |u j * (z j).im| := neg_le_abs _
      _ = |u j| * |(z j).im| := abs_mul _ _
      _ ≤ |u j| * R := mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = R * |u j| := mul_comm _ _
  have h1 : -∑ j, u j * (z j).im ≤ R * ∑ j, |u j| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => h_step_12338 j
  have h2 : (2 * π * R) * ∑ j, |u j| ≤ C * ∑ j, |u j| :=
    mul_le_mul_of_nonneg_right h_step_51366 (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left (hq u) pi_pos.le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [pi_pos]

private lemma complex_deriv_of_matrix_lem_6 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) :
    HasFDerivAt (matrixComplexDef_115 τ u b)
      (matrixComplexDef_115 τ u b z • ((2 * π * I) • complexSumDef_29 fun j => (u j : ℂ))) z := by
  have he : matrixComplexDef_115 τ u b = fun x => cexp ((π * I * ((fun j => (u j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (u j : ℂ)) + 2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => (b j : ℂ))) +
      ((2 * π * I) • complexSumDef_29 fun j => (u j : ℂ)) x) := by
    funext x
    simp only [matrixComplexDef_115, _root_.smul_apply, eq_of_complex_lem_699, smul_eq_mul,
      dotProduct, mul_add, Finset.sum_add_distrib]
    ring_nf
  rw [he]
  exact (((2 * π * I) • complexSumDef_29 fun j => (u j : ℂ)).hasFDerivAt.const_add _).cexp

private lemma complex_norm_le_of_matrix_lem_7 (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖matrixComplexDef_115 τ u b z • ((2 * π * I) • complexSumDef_29 fun j => (u j : ℂ))‖ ≤
      2 * π * ∏ j, Real.exp (-(π * lam) * u j ^ 2 + (2 * π * R + 1) * |u j|) := by
  have hT := norm_exp_le_of_matrix_lem_10 τ hq le_rfl u b z hz
  have hL : ‖complexSumDef_29 fun j => (u j : ℂ)‖ ≤ ∏ j, Real.exp |u j| := by
    refine (norm_sum_le_of_complex_lem_29 _).trans ?_
    rw [← Real.exp_sum]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp (∑ j, |u j|)]
  have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos pi_pos]
  rw [norm_smul, norm_smul, h2π]
  calc ‖matrixComplexDef_115 τ u b z‖ * (2 * π * ‖complexSumDef_29 fun j => (u j : ℂ)‖)
      ≤ (∏ j, Real.exp (-(π * lam) * u j ^ 2 + 2 * π * R * |u j|)) *
          (2 * π * ∏ j, Real.exp |u j|) := by
        gcongr
    _ = 2 * π * ∏ j, Real.exp (-(π * lam) * u j ^ 2 + (2 * π * R + 1) * |u j|) := by
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Real.exp_add]
        ring_nf

private lemma complex_deriv_lem_25 (M : ℕ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (c : aux_sym_10374 g M) : Differentiable ℂ fun z => aux_sym_3667 M τ z c := by
  obtain ⟨lam, aux_sym_6910, hq⟩ := sum_le_of_matrix_lem_28 _ hτ.2
  let shift : Fin g → ℝ := fun j => ((c.2 j : ℕ) : ℝ) / M
  let idx : (Fin g → ℤ) → Fin g → ℝ := fun n j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M
  have hθ : (fun z => aux_sym_3667 M τ z c) =
      fun z => ∑' n, matrixComplexDef_115 τ (idx n) shift z := by
    funext z
    simp only [aux_sym_3667, matrixComplexDef_115, idx, shift]
    push_cast
    rfl
  rw [hθ]
  intro z₀
  obtain ⟨R, h_step_40938⟩ : ∃ R : ℝ, R = ‖z₀‖ + 1 := ⟨_, rfl⟩
  have hR : 0 ≤ R := by rw [h_step_40938]; positivity
  have aux_sym_8200 : Summable fun n : Fin g → ℤ =>
      ∏ j, Real.exp (-(π * lam) * idx n j ^ 2 + (2 * π * R + 1) * |idx n j|) :=
    prod_lem_51 g
      (fun j k => Real.exp (-(π * lam) * ((k : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 +
        (2 * π * R + 1) * |(k : ℝ) + ((c.1 j : ℕ) : ℝ) / M|))
      (fun _ _ => (Real.exp_pos _).le)
      fun j => exp_lem_31 (mul_pos pi_pos aux_sym_6910) (by positivity) _
  have hball : ∀ x ∈ Metric.ball z₀ 1, ∀ j, |(x j).im| ≤ R := by
    intro x hx j
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc |(x j).im| ≤ ‖x j‖ := abs_im_le_norm _
      _ ≤ ‖x‖ := norm_le_pi_norm x j
      _ ≤ ‖z₀‖ + ‖x - z₀‖ := norm_le_norm_add_norm_sub' x z₀
      _ ≤ R := by rw [h_step_40938]; linarith
  have hz₀ : z₀ ∈ Metric.ball z₀ 1 := Metric.mem_ball_self one_pos
  have aux_sym_706 : Summable fun n => matrixComplexDef_115 τ (idx n) shift z₀ := by
    have hC : 2 * π * R ≤ 2 * π * R + 1 := by linarith
    have hnorm : Summable fun n => ‖matrixComplexDef_115 τ (idx n) shift z₀‖ :=
      aux_sym_8200.of_nonneg_of_le (fun n => norm_nonneg _)
        fun n => norm_exp_le_of_matrix_lem_10 τ hq hC (idx n) shift z₀ (hball z₀ hz₀)
    exact hnorm.of_norm
  exact (hasFDerivAt_tsum_of_isPreconnected (aux_sym_8200.mul_left (2 * π)) Metric.isOpen_ball
    (convex_ball z₀ 1).isPreconnected
    (fun n x _ => complex_deriv_of_matrix_lem_6 τ (idx n) shift x)
    (fun n x hx => complex_norm_le_of_matrix_lem_7 τ hq _ _ x (hball x hx)) hz₀ aux_sym_706
    hz₀).differentiableAt


end matrixComplexDerivDef_17

section h_step_41397

open MeasureTheory Filter Topology

private lemma complex_eq_lem_498 {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (Fin.cons (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 z).1
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 z).2 : Fin (n + 1) → ℂ) = z := by
  simp [MeasurableEquiv.piFinSuccAbove]

private lemma complex_deriv_lem_109 {n : ℕ} (t : ℂ) :
    Differentiable ℂ fun w : Fin n → ℂ => (Fin.cons t w : Fin (n + 1) → ℂ) := by
  rw [differentiable_pi]
  intro k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp
  · simpa using differentiable_apply k

private lemma complex_deriv_lem_187 {n : ℕ} (w : Fin n → ℂ) :
    Differentiable ℂ fun t : ℂ => (Fin.cons t w : Fin (n + 1) → ℂ) := by
  rw [differentiable_pi]
  intro k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp
  · simp

private lemma measure_eq_zero_of_complex_deriv_lem_3 {h : ℂ → ℂ} (hh : Differentiable ℂ h) {x : ℂ}
    (hx : h x ≠ 0) : volume {t | h t = 0} = 0 := by
  have h_step_49337 : h ⁻¹' {0}ᶜ ∈ codiscrete ℂ :=
    AnalyticOnNhd.preimage_zero_mem_codiscrete (fun z _ => hh.analyticAt z) hx
  have hae := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ)) MeasurableSet.univ h_step_49337
  rw [Measure.restrict_univ, mem_ae_iff] at hae
  have h_step_10179 : (h ⁻¹' {0}ᶜ)ᶜ = {t | h t = 0} := by
    ext t
    simp
  rwa [h_step_10179] at hae

private lemma measure_complex_ne_zero_lem_3 (n : ℕ) : ∀ f : (Fin n → ℂ) → ℂ,
    Differentiable ℂ f → ∀ a, f a ≠ 0 → volume {z | f z = 0} = 0 := by
  induction n with
  | zero =>
    intro f _ a ha
    have hempty : {z : Fin 0 → ℂ | f z = 0} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rwa [Subsingleton.elim z a]
    rw [hempty, measure_empty]
  | succ n ih =>
    intro f hf a ha
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 with h_step_49467
    have he : MeasurePreserving e volume
        ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
    set S : Set (ℂ × (Fin n → ℂ)) := {p | f (Fin.cons p.1 p.2) = 0} with h_step_25761
    have hpre : {z : Fin (n + 1) → ℂ | f z = 0} = e ⁻¹' S := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, e, complex_eq_lem_498]
    have hS : MeasurableSet S :=
      e.measurableSet_preimage.mp
        (hpre ▸ (isClosed_eq hf.continuous continuous_const).measurableSet)
    rw [hpre, he.measure_preimage_equiv, Measure.prod_apply_symm hS]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have h_step_30039 := ih (fun w => f (Fin.cons (a 0) w)) (hf.comp (complex_deriv_lem_109 (a 0)))
      (Fin.tail a) (by simpa only [Fin.cons_self_tail] using ha)
    have hae : ∀ᵐ s ∂(volume : Measure (Fin n → ℂ)), f (Fin.cons (a 0) s) ≠ 0 := by
      rw [ae_iff]
      simpa only [ne_eq, not_not] using h_step_30039
    filter_upwards [hae] with s hs
    exact measure_eq_zero_of_complex_deriv_lem_3 (hf.comp (complex_deriv_lem_187 s)) hs


end h_step_41397

section Realisation

open MeasureTheory MvPolynomial

variable {g M : ℕ} {L : Type} [Field L]

private lemma mvpoly_complex_eq_of_matrix_lem (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ)
    (P : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * aux_sym_3667 M τ z (σ c)) P z = mvpolyMatrixRingHomDef_3 s τ σ ε P z :=
  MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) _ _ P

private lemma iff_of_mvpoly_matrix_lem (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ)
    (P : MvPolynomial (aux_sym_10374 g M) L) :
    P ∈ mvpolyMatrixIdealDef_7 L s τ M σ ε ↔ ∀ z, mvpolyMatrixRingHomDef_3 s τ σ ε P z = 0 := by
  rw [mvpolyMatrixIdealDef_7, RingHom.mem_ker, funext_iff]
  simp only [mvpoly_complex_eq_of_matrix_lem, Pi.zero_apply]

private lemma complex_deriv_of_mvpoly_lem_11 (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ)
    (hθ : ∀ c, Differentiable ℂ fun z => aux_sym_3667 M τ z c)
    (P : MvPolynomial (aux_sym_10374 g M) L) :
    Differentiable ℂ (mvpolyMatrixRingHomDef_3 s τ σ ε P) := by
  change Differentiable ℂ fun z => eval₂ s (fun c => ε c * aux_sym_3667 M τ z (σ c)) P
  induction P using MvPolynomial.induction_on
  next a =>
    simp only [eval₂_C]
    exact differentiable_const _
  next p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  next p n hp =>
    simp only [eval₂_mul, eval₂_X]
    exact hp.mul ((differentiable_const _).mul (hθ (σ n)))

end Realisation

open MeasureTheory MvPolynomial in
theorem aux_lem_7125 : mvpolyMatrixRingHomDef_29 := by
  intro g M L _ F _ _ ρ s τ' σ ε hτ _ aux_sym_5181 a
  have hex : ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ algebraMap L F a = ρ PQ.1 / ρ PQ.2 :=
    ⟨(C a, 1), by simp, by rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]⟩
  obtain ⟨hQ, hPQ⟩ := hex.choose_spec
  have hrel : ∀ z, mvpolyMatrixRingHomDef_3 s τ' σ ε hex.choose.1 z =
      s a * mvpolyMatrixRingHomDef_3 s τ' σ ε hex.choose.2 z := by
    have hmem : hex.choose.1 - C a * hex.choose.2 ∈ mvpolyMatrixIdealDef_7 L s τ' M σ ε := by
      rw [← aux_sym_5181, RingHom.mem_ker, map_sub, map_mul, ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes, sub_eq_zero]
      exact ((eq_div_iff hQ).1 hPQ).symm
    intro z
    have h := (iff_of_mvpoly_matrix_lem s τ' σ ε _).1 hmem z
    simp only [mvpolyMatrixRingHomDef_3, eval₂_sub, eval₂_mul, eval₂_C] at h ⊢
    exact sub_eq_zero.1 h
  have h_step_30039 : ∀ᵐ z, mvpolyMatrixRingHomDef_3 s τ' σ ε hex.choose.2 z ≠ 0 := by
    have h_step_56023 : hex.choose.2 ∉ mvpolyMatrixIdealDef_7 L s τ' M σ ε := by
      rw [← aux_sym_5181, RingHom.mem_ker]
      exact hQ
    obtain ⟨z₀, hz₀⟩ := not_forall.1 (mt (iff_of_mvpoly_matrix_lem s τ' σ ε _).2 h_step_56023)
    rw [ae_iff]
    simpa only [ne_eq, not_not] using measure_complex_ne_zero_lem_3 g _
      (complex_deriv_of_mvpoly_lem_11 s σ ε (complex_deriv_lem_25 M hτ) _) z₀ hz₀
  filter_upwards [h_step_30039] with z hz
  rw [mvpolyMatrixRingHomDef_22, dite_eq_left_of_eq_true (eq_true hex), hrel z, mul_div_assoc, div_self hz,
    mul_one]

end aux_sym_5167.aux_sym_6953
