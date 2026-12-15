import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics Metric
namespace ProjectiveVarieties.CoreArithmeticNs3214.PolynomialRingsNs1828

section WittSubspaceNs1056
variable {A : Type} [Ring A]

theorem sum_mem_lem_404 {n : ℕ} {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (z : ∀ k, n < k → q k = 0) (a : ℕ → A)
    (j : ℕ) : (∑ k ∈ Finset.range (n + 1), a k * q k) * q j = a j * q j := by
  rw [Finset.sum_mul, Finset.sum_eq_single j]
  · rw [mul_assoc, o, if_pos rfl]
  · exact fun k _ h => by rw [mul_assoc, o, if_neg h, mul_zero]
  · exact fun h => by rw [z j (by simpa using h), mul_zero]

theorem sum_mem_lem_986 {n : ℕ} {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (z : ∀ k, n < k → q k = 0)
    (a b c : ℕ → A) : (∑ k ∈ Finset.range (n + 1), a k * q k) * ∑ k ∈ Finset.range (n + 1), q k * b k * c k =
      ∑ k ∈ Finset.range (n + 1), a k * q k * b k * c k := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, ← mul_assoc, sum_mem_lem_404 o z]

structure Or (p F : A) : Prop where
  polynomial_rings_eq_lem_4284 : p * F = 0
  mvpolyPolyMvpolyDef_246 : F * p = 0
  pp : p * p = p
  coreArithmeticDef_2528 : F * F = F

theorem matrix_linear_eq_zero_lem_1342 {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (k : ℕ) : Or (q k) (∑ j ∈ Finset.range k, q j) := by
  have a : ∀ k, q k * ∑ j ∈ Finset.range k, q j = 0 := fun k => by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j h => by rw [o, if_neg (Finset.mem_range.1 h).ne']
  have b : ∀ k, (∑ j ∈ Finset.range k, q j) * q k = 0 := fun k => by
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun j h => by rw [o, if_neg (Finset.mem_range.1 h).ne]
  have c : ∀ k, q k * q k = q k := fun k => by rw [o, if_pos rfl]
  refine ⟨a k, b k, c k, ?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, mul_add, mul_add, ih, a, b, c, add_zero, zero_add]

structure CoreArithmeticNs4008 (G P F : A) : Prop where
  GP : G * P = P
  PolynomialRingsNs1390 : P * G = G
  FG : F * G = F
  ArtinGaloisNs928 : G * F = G

theorem core_arithmetic_eq_lem_17920 {p F r P G G₁ : A} (a : Or p F) (b : Or r P) (g : CoreArithmeticNs4008 G P F) (g₁ : CoreArithmeticNs4008 G₁ (P + r) (F + p)) :
    p * G₁ = p ∧ F * G₁ = F ∧ r * G₁ = (1 - P) * G₁ ∧ p * (1 - G) * r * G₁ * p = p ∧ r * G₁ * p * (1 - G) * r = r := by
  have h1 : p * G₁ = p := by
    have := congrArg (p * ·) g₁.FG
    simpa only [← mul_assoc, mul_add, a.polynomial_rings_eq_lem_4284, a.pp, zero_add] using this
  have h2 : F * G₁ = F := by linear_combination (norm := noncomm_ring) g₁.FG - h1
  have h3 : r * G₁ = (1 - P) * G₁ := by linear_combination (norm := noncomm_ring) g₁.PolynomialRingsNs1390
  have h4 : G * G₁ = G := by rw [← g.ArtinGaloisNs928, mul_assoc, h2]
  have h5 : G * p = 0 := by rw [← g.ArtinGaloisNs928, mul_assoc, a.mvpolyPolyMvpolyDef_246, mul_zero]
  have core_arithmetic_eq_lem_23628 : G₁ * r = r := by
    have := congrArg (· * r) g₁.GP
    simpa only [mul_assoc, add_mul, b.mvpolyPolyMvpolyDef_246, b.pp, zero_add] using this
  have h7 : G₁ * P = P := by linear_combination (norm := noncomm_ring) g₁.GP - core_arithmetic_eq_lem_23628
  have h_dvd_hyp_98 : G₁ * G = G := by rw [← g.PolynomialRingsNs1390, ← mul_assoc, h7]
  have h_eq_hyp_32 : r * G = 0 := by rw [← g.PolynomialRingsNs1390, ← mul_assoc, b.polynomial_rings_eq_lem_4284, zero_mul]
  have linear_recurrence_eq_lem_486 : (1 - G) * r * G₁ = G₁ - G := by
    linear_combination (norm := noncomm_ring) (1 - G) * h3 + g.GP * G₁ - h4
  have linear_recurrence_eq_lem_500 : G₁ * p * (1 - G) = G₁ - G := by
    linear_combination (norm := noncomm_ring) g₁.ArtinGaloisNs928 * (1 - G) + G₁ * g.FG - h_dvd_hyp_98
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · linear_combination (norm := noncomm_ring) p * linear_recurrence_eq_lem_486 * p + h1 * p - p * h5 + a.pp
  · linear_combination (norm := noncomm_ring) r * linear_recurrence_eq_lem_500 * r + r * core_arithmetic_eq_lem_23628 - h_eq_hyp_32 * r + b.pp
end WittSubspaceNs1056

variable {B A : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CStarAlgebra A] {s : B} {i j : ℕ} {f g : B → A}

def CoreArithmeticNs1678 (s : B) (j : ℕ) (f : B → A) : Prop := f =O[𝓝 s] fun t => ‖t - s‖ ^ j

omit [NormedSpace ℂ B]
theorem core_arithmetic_eq_lem_24654 (c : A) : CoreArithmeticNs1678 s 0 fun _ => c := by
  simp only [CoreArithmeticNs1678, pow_zero]
  exact isBigO_const_const _ one_ne_zero _
theorem CoreArithmeticNs1678.mul (a : CoreArithmeticNs1678 s i f) (b : CoreArithmeticNs1678 s j g) : CoreArithmeticNs1678 s (i + j) fun t => f t * g t :=
  (IsBigO.mul a b).congr_right fun _ => (pow_add _ _ _).symm
theorem CoreArithmeticNs1678.core_arithmetic_eq_lem_154 (c : A) (b : CoreArithmeticNs1678 s j g) : CoreArithmeticNs1678 s j fun t => c * g t := by simpa only [zero_add] using (core_arithmetic_eq_lem_24654 c).mul b
theorem CoreArithmeticNs1678.sumDef (b : CoreArithmeticNs1678 s j g) (c : A) : CoreArithmeticNs1678 s j fun t => g t * c := b.mul (core_arithmetic_eq_lem_24654 c)
theorem CoreArithmeticNs1678.add (a : CoreArithmeticNs1678 s j f) (b : CoreArithmeticNs1678 s j g) : CoreArithmeticNs1678 s j fun t => f t + g t := IsBigO.add a b
theorem CoreArithmeticNs1678.core_arithmetic_prop_lem_12 (a : CoreArithmeticNs1678 s j f) (b : CoreArithmeticNs1678 s j g) : CoreArithmeticNs1678 s j fun t => f t - g t := IsBigO.sub a b
theorem CoreArithmeticNs1678.mvpoly_poly_eq_lem_14 (a : CoreArithmeticNs1678 s j f) : CoreArithmeticNs1678 s j fun t => -f t := IsBigO.neg_left a
theorem CoreArithmeticNs1678.star (a : CoreArithmeticNs1678 s j f) : CoreArithmeticNs1678 s j fun t => star (f t) :=
  ((IsBigO.norm_left a).congr_left fun t => (norm_star (f t)).symm).of_norm_left
theorem CoreArithmeticNs1678.ideal_prime_eq_zero_lem (a : CoreArithmeticNs1678 s (j + 1) f) : CoreArithmeticNs1678 s j f :=
  IsBigO.trans a ((isLittleO_norm_pow_norm_pow j.lt_succ_self).comp_tendsto (tendsto_sub_nhds_zero_iff.2 tendsto_id)).isBigO
theorem CoreArithmeticNs1678.ev (a : CoreArithmeticNs1678 s j f) (h : ∀ᶠ t in 𝓝 s, g t = f t) : CoreArithmeticNs1678 s j g := IsBigO.congr' a (EventuallyEq.symm h) .rfl
theorem CoreArithmeticNs1678.eq (a : CoreArithmeticNs1678 s j f) (h : ∀ t, g t = f t) : CoreArithmeticNs1678 s j g := a.ev (.of_forall h)
theorem CoreArithmeticNs1678.core_arithmetic_prop_lem_8 {S : Finset ℕ} {f : ℕ → B → A} (h : ∀ k ∈ S, CoreArithmeticNs1678 s j (f k)) : CoreArithmeticNs1678 s j fun t => ∑ k ∈ S, f k t :=
  (IsBigO.sum h).congr_left fun _ => by simp only [Finset.sum_apply]
theorem norm_eventually_lem_12 (h : f =O[𝓝 s] fun t => t - s) : CoreArithmeticNs1678 s 1 f := h.norm_right.congr_right fun _ => (pow_one _).symm
theorem CoreArithmeticNs1678.bound (a : CoreArithmeticNs1678 s j f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 s, ‖f t‖ ≤ C * ‖t - s‖ ^ j := by
  obtain ⟨c, c0, h⟩ := IsBigO.exists_nonneg a
  exact ⟨c, c0, h.bound.mono fun t h => by rwa [norm_pow, norm_norm] at h⟩

theorem convexMeasureDef_116 (σ : A) (a : CoreArithmeticNs1678 s 2 fun t => f t - g t) (b : CoreArithmeticNs1678 s 1 g) :
    CoreArithmeticNs1678 s 3 fun t => σ * star (f t) * σ * f t - σ * star (g t) * σ * g t :=
  have c : CoreArithmeticNs1678 s 1 f := (a.ideal_prime_eq_zero_lem.add b).eq fun _ => (sub_add_cancel _ _).symm
  ((((a.star.core_arithmetic_eq_lem_154 σ).sumDef σ).mul c).add (((b.star.core_arithmetic_eq_lem_154 σ).sumDef σ).mul a)).eq fun t => by rw [star_sub]; noncomm_ring

theorem term {p F σ : A} {τ G P : B → A} (o : Or p F) (sp : star p = p) (sF : star F = F) (matrixLinearDef_1370 : σ * σ = 1) (cp : σ * p = p * σ)
    (cF : σ * F = F * σ) (c1 : ∀ t, σ * τ t = -(τ t * σ)) (c2 : ∀ t, σ * star (τ t) = -(star (τ t) * σ))
    (matrix_linear_eq_lem_12938 : ∀ t, F * star (τ t) * p = star (τ t) * p)
    (e : ∀ᶠ t in 𝓝 s, p * g t = p ∧ F * g t = 0 ∧ G t * P t = P t ∧ P t * G t = G t ∧ P t * P t = P t ∧ star (P t) * σ = σ * P t)
    (h_step_hyp_46492 : CoreArithmeticNs1678 s 1 τ) (matrix_linear_mem_lem_2394 : CoreArithmeticNs1678 s 2 fun t => g t - p - τ t * p) (h_step_hyp_17594 : CoreArithmeticNs1678 s 2 fun t => G t - F - (1 - F) * τ t * F)
    (h_step_hyp_18344 : CoreArithmeticNs1678 s 1 fun t => P t - F) :
    CoreArithmeticNs1678 s 3 fun t => σ * star (g t) * σ * (1 - P t) * g t - (p + p * τ t * star (τ t) * p - p * star (τ t) * τ t * p) := by
  have matrixLinearDef_1582 : CoreArithmeticNs1678 s 1 fun t => g t - p := (matrix_linear_mem_lem_2394.ideal_prime_eq_zero_lem.add (h_step_hyp_46492.sumDef p)).eq fun _ => (sub_add_cancel _ _).symm
  have h_step_hyp_41280 : CoreArithmeticNs1678 s 1 fun t => G t - F := (h_step_hyp_17594.ideal_prime_eq_zero_lem.add ((h_step_hyp_46492.core_arithmetic_eq_lem_154 (1 - F)).sumDef F)).eq fun _ => (sub_add_cancel _ _).symm
  have artin_galois_eq_lem_252 : CoreArithmeticNs1678 s 0 g := (matrixLinearDef_1582.ideal_prime_eq_zero_lem.add (core_arithmetic_eq_lem_24654 p)).eq fun _ => (sub_add_cancel _ _).symm
  have h_step_hyp_51372 : CoreArithmeticNs1678 s 1 fun t => P t * g t := (h_step_hyp_18344.mul artin_galois_eq_lem_252).ev (e.mono fun t h => by rw [sub_mul, h.2.1, sub_zero])
  have ideal_zmod_eventually_lem : σ * F * σ = F := by rw [cF, mul_assoc, matrixLinearDef_1370, mul_one]
  have mvpolyPolyDef_950 : σ * p * σ = p := by rw [cp, mul_assoc, matrixLinearDef_1370, mul_one]
  have h_eq_hyp_5562 := (h_step_hyp_41280.star.core_arithmetic_eq_lem_154 σ).sumDef σ
  have h_step_hyp_32590 : CoreArithmeticNs1678 s 2 fun t => P t * g t - -(star (τ t) * p) :=
    ((((((h_step_hyp_17594.star.core_arithmetic_eq_lem_154 σ).sumDef σ).sumDef p).add (h_eq_hyp_5562.mul matrixLinearDef_1582)).core_arithmetic_prop_lem_12 (h_eq_hyp_5562.mul h_step_hyp_51372)).add (h_step_hyp_41280.mul h_step_hyp_51372)).ev (e.mono fun t h => by
      obtain ⟨-, h2, h3, h4, -, core_arithmetic_eq_lem_23628⟩ := h
      have core_arithmetic_le_lem_4728 : σ * (F * (star (τ t) * (1 - F))) * σ * p = -(star (τ t) * p) := by
        linear_combination (norm := noncomm_ring) σ * F * star (τ t) * (1 - F) * cp - σ * F * star (τ t) * o.mvpolyPolyMvpolyDef_246 * σ
          + σ * matrix_linear_eq_lem_12938 t * σ + c2 t * p * σ - star (τ t) * mvpolyPolyDef_950
      have core_arithmetic_le_lem_2850 : star (G t) * σ * g t = star (G t) * σ * (P t * g t) := by
        rw [← mul_assoc, mul_assoc (star (G t)) σ (P t), ← core_arithmetic_eq_lem_23628, ← mul_assoc, ← star_mul, h4]
      have core_arithmetic_le_lem_3670 : σ * F * σ * g t = 0 := by rw [ideal_zmod_eventually_lem, h2]
      have core_arithmetic_le_lem_3792 : σ * F * σ * (P t * g t) = F * (P t * g t) := by rw [ideal_zmod_eventually_lem]
      have core_arithmetic_le_lem_5312 : G t * (P t * g t) = P t * g t := by rw [← mul_assoc, h3]
      simp only [star_sub, star_mul, star_one, sF]
      linear_combination (norm := noncomm_ring) core_arithmetic_le_lem_4728 - σ * core_arithmetic_le_lem_2850 + core_arithmetic_le_lem_3670 - core_arithmetic_le_lem_3792 - core_arithmetic_le_lem_5312)
  refine ((convexMeasureDef_116 σ matrix_linear_mem_lem_2394 (h_step_hyp_46492.sumDef p)).core_arithmetic_prop_lem_12 (convexMeasureDef_116 σ h_step_hyp_32590 (h_step_hyp_46492.star.sumDef p).mvpoly_poly_eq_lem_14)).ev (e.mono fun t h => ?_)
  obtain ⟨h1, -, -, -, h5, core_arithmetic_eq_lem_23628⟩ := h
  have h_eq_hyp_8490 : star (g t) * p = p := by simpa only [star_mul, sp] using congrArg star h1
  have linear_recurrence_eq_lem_486 : σ * p * σ * g t = p := by rw [mvpolyPolyDef_950, h1]
  have linear_recurrence_eq_lem_500 : σ * star (g t) * σ * p = p := by
    linear_combination (norm := noncomm_ring) σ * star (g t) * cp + σ * h_eq_hyp_8490 * σ + mvpolyPolyDef_950
  have linear_recurrence_eq_lem_320 : σ * p * σ * p = p := by rw [mvpolyPolyDef_950, o.pp]
  have core_arithmetic_eq_lem_9840 : σ * p * star (τ t) * σ = -(p * star (τ t)) := by
    linear_combination (norm := noncomm_ring) σ * p * c2 t - mvpolyPolyDef_950 * star (τ t)
  have prop_fld_68 : σ * p * τ t * σ = -(p * τ t) := by linear_combination (norm := noncomm_ring) σ * p * c1 t - mvpolyPolyDef_950 * τ t
  have prop_fld_1064 : star (P t) * σ * P t = σ * P t := by rw [core_arithmetic_eq_lem_23628, mul_assoc, h5]
  simp only [star_sub, star_mul, star_neg, star_star, sp]
  linear_combination (norm := noncomm_ring) linear_recurrence_eq_lem_486 + linear_recurrence_eq_lem_500 - linear_recurrence_eq_lem_320 + core_arithmetic_eq_lem_9840 * τ t * p + σ * star (g t) * prop_fld_1064 * g t - prop_fld_68 * star (τ t) * p

theorem core_arithmetic_eq_lem_90 {E H K : B → A} (h_step_hyp_49314 : CoreArithmeticNs1678 s 2 E) (h_step_hyp_49902 : CoreArithmeticNs1678 s 3 fun t => H t - (1 + E t)) (e : ∀ᶠ t in 𝓝 s, K t * H t = 1) :
    CoreArithmeticNs1678 s 3 fun t => K t - (1 - E t) := by
  have matrix_linear_le_lem_2040 : CoreArithmeticNs1678 s 1 fun t => 1 - H t := (h_step_hyp_49902.ideal_prime_eq_zero_lem.add h_step_hyp_49314).ideal_prime_eq_zero_lem.mvpoly_poly_eq_lem_14.eq fun t => by noncomm_ring
  have z : Tendsto (fun t : B => ‖t - s‖ ^ 1) (𝓝 s) (𝓝 0) := by
    simpa only [pow_one] using tendsto_norm_sub_self s
  have l := (tendsto_zero_iff_norm_tendsto_zero.1 (IsBigO.trans_tendsto matrix_linear_le_lem_2040 z)).eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)
  have sqrtDef_8 : CoreArithmeticNs1678 s 0 K := IsBigO.of_bound (2 * ‖(1 : A)‖) ((e.and l).mono fun t h => by
    have a : K t = K t * (1 - H t) + 1 := by linear_combination (norm := noncomm_ring) h.1
    have b := (norm_add_le (K t * (1 - H t)) 1).trans (add_le_add_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left h.2 (norm_nonneg _))) _)
    rw [← a] at b
    rw [pow_zero, norm_one (α := ℝ), mul_one]
    linarith)
  have core_arithmetic_le_lem_1400 : CoreArithmeticNs1678 s (0 + 3) _ := sqrtDef_8.mul ((h_step_hyp_49314.mul h_step_hyp_49314).ideal_prime_eq_zero_lem.core_arithmetic_prop_lem_12 (h_step_hyp_49902.mul ((core_arithmetic_eq_lem_24654 1).core_arithmetic_prop_lem_12 h_step_hyp_49314.ideal_prime_eq_zero_lem.ideal_prime_eq_zero_lem)))
  exact core_arithmetic_le_lem_1400.ev (e.mono fun t h => by linear_combination (norm := noncomm_ring) h * (1 - E t))

variable [NormedSpace ℂ B]
theorem diff_cont_deriv_eventually_lem_2 [FiniteDimensional ℂ B] (θ : B →ₗ[ℂ] A) : CoreArithmeticNs1678 s 1 fun t => θ (t - s) :=
  norm_eventually_lem_12 ((LinearMap.toContinuousLinearMap θ).isBigO_sub _ s)
theorem deriv_eq_of_diff_lem_2 (d : ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ f t) (d' : DifferentiableAt ℂ (fderiv ℂ f) s) :
    CoreArithmeticNs1678 s 2 fun t => f t - f s - fderiv ℂ f s (t - s) := by
  obtain ⟨c, c0, h⟩ := d'.isBigO_sub.exists_nonneg
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := Metric.eventually_nhds_iff_ball.1 (d.and h.bound)
  refine IsBigO.of_bound c (mem_of_superset (ball_mem_nhds s abelianHeightsDef_526) fun t ht => ?_)
  have sub : closedBall s ‖t - s‖ ⊆ ball s r := closedBall_subset_ball (mem_ball_iff_norm.1 ht)
  have := (convex_closedBall s ‖t - s‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℂ) (f := f) (φ := fderiv ℂ f s)
    (C := c * ‖t - s‖) (fun x hx => (hr x (sub hx)).1)
    (fun x hx => (hr x (sub hx)).2.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) c0))
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)
  rwa [Set.mem_setOf_eq, norm_pow, norm_norm, pow_two, ← mul_assoc]

end ProjectiveVarieties.CoreArithmeticNs3214.PolynomialRingsNs1828
