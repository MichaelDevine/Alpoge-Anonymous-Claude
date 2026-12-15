import Proofs.MatrixLinear.Log2SchemesCurves8

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic2.Hyperbolic.Log2.CoreArithmeticNs864

variable {N M : ℕ}

theorem core_arithmetic_prop_lem_3092 {S : Set (Space2 M)} {L : ℝ} {p q : Space2 M} (hpq : Chain2 S L p q) {c : ℂ}
    (hc : c ≠ 0) : Chain2 S L p (c • q) := by
  induction hpq with
  | refl p c' hc' => rw [smul_smul]; exact Chain2.refl p _ (mul_ne_zero hc hc')
  | step L p X a c' hX h_mem_hyp_1612 ha hc' hch _ =>
    rw [smul_smul]; exact Chain2.step L p X a _ hX h_mem_hyp_1612 ha (mul_ne_zero hc hc') hch

theorem core_arithmetic_prop_lem_2508 {S : Set (Space2 M)} {L L' : ℝ} {p q r : Space2 M} (h₁ : Chain2 S L p q)
    (h₂ : Chain2 S L' q r) : Chain2 S (L + L') p r := by
  induction h₂ with
  | refl q c hc => simpa using core_arithmetic_prop_lem_3092 h₁ hc
  | step L' q X a c hX h_mem_hyp_1612 ha hc _ ih =>
    rw [← add_assoc]; exact Chain2.step _ p X a c hX h_mem_hyp_1612 ha hc (ih h₁)

theorem log_norm_prop_of_diff_on_diff_lem {S : Set (Space2 M)} (X : ℂ → Space2 M) (hX : DifferentiableOn ℂ X (ball 0 1))
    (h_mem_hyp_1612 : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) {a c : ℂ} (ha : ‖a‖ < 1) (hc : c ≠ 0) :
    Chain2 S (Real.log ((1 + ‖a‖) / (1 - ‖a‖))) (X 0) (c • X a) := by
  have h0 : Chain2 S 0 (X 0) (X 0) := by simpa using Chain2.refl (S := S) (X 0) 1 one_ne_zero
  simpa using Chain2.step _ (X 0) X a c hX h_mem_hyp_1612 ha hc h0

theorem core_arithmetic_prop_of_diff_lem {n : ℕ} {C : Cone N n} {S : Set (Space2 M)}
    (h_mem_hyp_4196 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S)
    {A : Space2 N → Space2 M} (hA : Differentiable ℂ A) {U : Set (Space2 N)}
    (h_step_hyp_146 : ∀ x ∈ C.matrix_linear_nonempty_lem_12 ∩ U, A x ∈ S) {χ : Space2 n → Space2 N} {R : ℝ} (hR : 0 < R)
    (hχ : ∀ t ∈ ball (0 : Space2 n) R, DifferentiableAt ℂ χ t ∧ χ t ∈ C.matrix_linear_nonempty_lem_12 ∩ U)
    {t₁ t₂ : Space2 n} (h₁ : t₁ ∈ ball (0 : Space2 n) (R / 4)) (h₂ : t₂ ∈ ball (0 : Space2 n) (R / 4))
    {k c : ℂ} (hk : k ≠ 0) (hc : c ≠ 0) :
    Chain2 S (Real.log ((1 + 2 * ‖t₂ - t₁‖ / R) / (1 - 2 * ‖t₂ - t₁‖ / R))) (k • A (χ t₁))
      (c • A (χ t₂)) := by
  rcases eq_or_ne t₁ t₂ with rfl | coeff_ne_zero_of_val_lem
  · have h0 := Chain2.refl (S := S) (k • A (χ t₁)) (c / k) (div_ne_zero hc hk)
    rw [smul_smul, div_mul_cancel₀ c hk] at h0
    simpa using h0
  set mvpoly_poly_det_exists_lem_2 := t₂ - t₁ with h_diff_on_diff_hyp_6
  have hd : 0 < ‖mvpoly_poly_det_exists_lem_2‖ := norm_pos_iff.2 (sub_ne_zero.2 coeff_ne_zero_of_val_lem.symm)
  set u : Space2 n := ((R / (2 * ‖mvpoly_poly_det_exists_lem_2‖) : ℝ) : ℂ) • mvpoly_poly_det_exists_lem_2 with hu
  have h_eq_hyp_2426 : ‖u‖ = R / 2 := by
    rw [hu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, t₁ + z • u ∈ ball (0 : Space2 n) R := by
    intro z hz
    rw [mem_ball_zero_iff] at hz h₁ ⊢
    calc ‖t₁ + z • u‖ ≤ ‖t₁‖ + ‖z‖ * ‖u‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ < R / 4 + R / 2 := add_lt_add_of_lt_of_le h₁ (by rw [h_eq_hyp_2426]; nlinarith [norm_nonneg z])
      _ < R := by linarith
  set D : ℂ → Space2 M := fun z => k • A (χ (t₁ + z • u)) with h_step_hyp_8568
  have hD : DifferentiableOn ℂ D (ball 0 1) := fun z hz =>
    (((hA _).comp z ((hχ _ (hmem z hz)).1.comp z (by fun_prop))).const_smul k).differentiableWithinAt
  have h_mem_hyp_3828 : ∀ z ∈ ball (0 : ℂ) 1, D z ∈ S := fun z hz =>
    h_mem_hyp_4196 _ (h_step_hyp_146 _ (hχ _ (hmem z hz)).2) k hk
  set s : ℝ := 2 * ‖mvpoly_poly_det_exists_lem_2‖ / R with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := by
    rw [mem_ball_zero_iff] at h₁ h₂
    rw [hs, div_lt_one hR]
    linarith [norm_sub_le t₂ t₁]
  have hns : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]
  have hch := log_norm_prop_of_diff_on_diff_lem D hD h_mem_hyp_3828 (a := (s : ℂ)) (c := c / k) (by rwa [hns])
    (div_ne_zero hc hk)
  have artin_galois_eq_lem_9628 : (s : ℂ) • u = mvpoly_poly_det_exists_lem_2 := by
    rw [hu, smul_smul, ← Complex.ofReal_mul, show s * (R / (2 * ‖mvpoly_poly_det_exists_lem_2‖)) = 1 by
      rw [hs]; field_simp, Complex.ofReal_one, one_smul]
  have hD0 : D 0 = k • A (χ t₁) := by simp [D]
  have h_eq_hyp_8248 : (c / k) • D s = c • A (χ t₂) := by
    simp only [D]
    rw [artin_galois_eq_lem_9628, h_diff_on_diff_hyp_6, add_sub_cancel, smul_smul, div_mul_cancel₀ c hk]
  rw [hns, hD0, h_eq_hyp_8248] at hch
  exact hch

theorem core_arithmetic_exists_of_diff_lem (val_fld_4704 : IsMvpolyPolyCompactIffPred) {n : ℕ} {C : Cone N n} {S : Set (Space2 M)}
    (h_mem_hyp_4196 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {A : Space2 N → Space2 M} {d : ℕ} (hA : Differentiable ℂ A)
    (hAs : ∀ (c : ℂ) x, A (c • x) = c ^ d • A x) {U : Set (Space2 N)} (hU : IsOpen U)
    (h_step_hyp_146 : ∀ x ∈ C.matrix_linear_nonempty_lem_12 ∩ U, A x ∈ S) {x₀ : Space2 N} (hx₀ : x₀ ∈ C.matrix_linear_nonempty_lem_12) (h_mem_hyp_1422 : x₀ ∈ U) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ x in 𝓝[C.matrix_linear_nonempty_lem_12] x₀, ∀ c : ℂ, c ≠ 0 →
      (∃ L < η, Chain2 S L (A x₀) (c • A x)) ∧ ∃ L < η, Chain2 S L (A x) (c • A x₀) := by
  obtain ⟨V, hV⟩ := ((val_fld_4704 N n C).2.2 x₀ hx₀).2.1
  obtain ⟨χ, h_step_hyp_54714, h_eq_hyp_5496, hfr⟩ := ((val_fld_4704 N n C).2.2 x₀ hx₀).2.2.2.1 V hV
  have h_le_hyp_8654 : χ 0 = x₀ := by simpa [derivDef_128] using congrFun h_eq_hyp_5496 0
  have hcov := ((val_fld_4704 N n C).2.2 x₀ hx₀).2.2.2.2 χ 0 h_step_hyp_54714 h_le_hyp_8654 hfr
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in 𝓝 (0 : Space2 n), DifferentiableAt ℂ χ t ∧ χ t ∈ C.matrix_linear_nonempty_lem_12 ∩ U := by
    filter_upwards [h_step_hyp_54714.eventually_analyticAt, hfr,
      h_step_hyp_54714.continuousAt.preimage_mem_nhds (hU.mem_nhds (h_le_hyp_8654 ▸ h_mem_hyp_1422))] with t h1 h2 h3
    exact ⟨h1.differentiableAt, h2.1, h3⟩
  obtain ⟨R, hR, hRb⟩ := Metric.eventually_nhds_iff_ball.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  have hfc : ContinuousAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) 0 := by
    refine ContinuousAt.log ?_ ?_
    · exact (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (by norm_num)
    · norm_num
  obtain ⟨δ₀, hδ₀, h_step_hyp_4072⟩ := Metric.continuousAt_iff.1 hfc η hη
  set r := min (R / 4) (δ₀ * R / 4) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hlen : ∀ t₁ t₂ : Space2 n, ‖t₂ - t₁‖ < 2 * r →
      Real.log ((1 + 2 * ‖t₂ - t₁‖ / R) / (1 - 2 * ‖t₂ - t₁‖ / R)) < η := by
    intro t₁ t₂ ht
    have hs : dist (2 * ‖t₂ - t₁‖ / R) 0 < δ₀ := by
      rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity), div_lt_iff₀ hR]
      nlinarith [min_le_right (R / 4) (δ₀ * R / 4)]
    have h1 := h_step_hyp_4072 hs
    rw [Real.dist_eq] at h1
    simp only [add_zero, sub_zero, div_one, Real.log_one] at h1
    exact (le_abs_self _).trans_lt h1
  have h_mem_hyp_1826 : (0 : Space2 n) ∈ ball (0 : Space2 n) r := mem_ball_self hr0
  have hsub : ball (0 : Space2 n) r ⊆ ball 0 (R / 4) := ball_subset_ball (min_le_left _ _)
  have hd : ∀ t₁ ∈ ball (0 : Space2 n) r, ∀ t₂ ∈ ball (0 : Space2 n) r, ‖t₂ - t₁‖ < 2 * r := by
    intro t₁ h₁ t₂ h₂
    rw [mem_ball_zero_iff] at h₁ h₂
    linarith [norm_sub_le t₂ t₁]
  filter_upwards [hcov (ball 0 r) (ball_mem_nhds 0 hr0), self_mem_nhdsWithin] with x hx hxC
  obtain ⟨t, ht, c', rfl⟩ := hx
  intro c hc
  have hc' : c' ≠ 0 := by
    rintro rfl
    exact hxC.1 (zero_smul _ _)
  rw [hAs]
  refine ⟨⟨_, hlen 0 t (hd 0 h_mem_hyp_1826 t ht), ?_⟩, ⟨_, hlen t 0 (hd t ht 0 h_mem_hyp_1826), ?_⟩⟩
  · have h1 := core_arithmetic_prop_of_diff_lem h_mem_hyp_4196 hA h_step_hyp_146 hR hRb (hsub h_mem_hyp_1826) (hsub ht) one_ne_zero
      (mul_ne_zero hc (pow_ne_zero d hc'))
    rwa [one_smul, h_le_hyp_8654, ← smul_smul] at h1
  · have h1 := core_arithmetic_prop_of_diff_lem h_mem_hyp_4196 hA h_step_hyp_146 hR hRb (hsub ht) (hsub h_mem_hyp_1826) (pow_ne_zero d hc') hc
    rwa [h_le_hyp_8654] at h1

end Arithmetic2.Hyperbolic.Log2.CoreArithmeticNs864
