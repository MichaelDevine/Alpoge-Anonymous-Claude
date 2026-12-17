import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics Metric
namespace aux_sym_7646.aux_sym_8701.aux_sym_8648

section aux_sym_9507
variable {A : Type} [Ring A]

theorem finset_sum_eq_lem_27 {n : ℕ} {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (z : ∀ k, n < k → q k = 0) (a : ℕ → A)
    (j : ℕ) : (∑ k ∈ Finset.range (n + 1), a k * q k) * q j = a j * q j := by
  rw [Finset.sum_mul, Finset.sum_eq_single j]
  · rw [mul_assoc, o, if_pos rfl]
  · exact fun k _ h => by rw [mul_assoc, o, if_neg h, mul_zero]
  · exact fun h => by rw [z j (by simpa using h), mul_zero]

theorem finset_sum_mem_lem_38 {n : ℕ} {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (z : ∀ k, n < k → q k = 0)
    (a b c : ℕ → A) : (∑ k ∈ Finset.range (n + 1), a k * q k) * ∑ k ∈ Finset.range (n + 1), q k * b k * c k =
      ∑ k ∈ Finset.range (n + 1), a k * q k * b k * c k := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, ← mul_assoc, finset_sum_eq_lem_27 o z]

structure Or (p F : A) : Prop where
  aux_sym_6514 : p * F = 0
  aux_sym_6220 : F * p = 0
  pp : p * p = p
  aux_sym_9571 : F * F = F

theorem aux_sym_8686 {q : ℕ → A} (o : ∀ j k, q j * q k = if j = k then q k else 0) (k : ℕ) : Or (q k) (∑ j ∈ Finset.range k, q j) := by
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

structure aux_sym_11009 (G P F : A) : Prop where
  GP : G * P = P
  AuxNs4042 : P * G = G
  FG : F * G = F
  aux_sym_3197 : G * F = G

theorem aux_sym_7739 {p F r P G G₁ : A} (a : Or p F) (b : Or r P) (g : aux_sym_11009 G P F) (g₁ : aux_sym_11009 G₁ (P + r) (F + p)) :
    p * G₁ = p ∧ F * G₁ = F ∧ r * G₁ = (1 - P) * G₁ ∧ p * (1 - G) * r * G₁ * p = p ∧ r * G₁ * p * (1 - G) * r = r := by
  have h1 : p * G₁ = p := by
    have := congrArg (p * ·) g₁.FG
    simpa only [← mul_assoc, mul_add, a.aux_sym_6514, a.pp, zero_add] using this
  have h2 : F * G₁ = F := by linear_combination (norm := noncomm_ring) g₁.FG - h1
  have h3 : r * G₁ = (1 - P) * G₁ := by linear_combination (norm := noncomm_ring) g₁.AuxNs4042
  have h4 : G * G₁ = G := by rw [← g.aux_sym_3197, mul_assoc, h2]
  have h5 : G * p = 0 := by rw [← g.aux_sym_3197, mul_assoc, a.aux_sym_6220, mul_zero]
  have aux_sym_10106 : G₁ * r = r := by
    have := congrArg (· * r) g₁.GP
    simpa only [mul_assoc, add_mul, b.aux_sym_6220, b.pp, zero_add] using this
  have h7 : G₁ * P = P := by linear_combination (norm := noncomm_ring) g₁.GP - aux_sym_10106
  have h_step_21241 : G₁ * G = G := by rw [← g.AuxNs4042, ← mul_assoc, h7]
  have h_step_256 : r * G = 0 := by rw [← g.AuxNs4042, ← mul_assoc, b.aux_sym_6514, zero_mul]
  have aux_sym_5336 : (1 - G) * r * G₁ = G₁ - G := by
    linear_combination (norm := noncomm_ring) (1 - G) * h3 + g.GP * G₁ - h4
  have aux_sym_5555 : G₁ * p * (1 - G) = G₁ - G := by
    linear_combination (norm := noncomm_ring) g₁.aux_sym_3197 * (1 - G) + G₁ * g.FG - h_step_21241
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · linear_combination (norm := noncomm_ring) p * aux_sym_5336 * p + h1 * p - p * h5 + a.pp
  · linear_combination (norm := noncomm_ring) r * aux_sym_5555 * r + r * aux_sym_10106 - h_step_256 * r + b.pp
end aux_sym_9507

variable {B A : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CStarAlgebra A] {s : B} {i j : ℕ} {f g : B → A}

def aux_sym_4312 (s : B) (j : ℕ) (f : B → A) : Prop := f =O[𝓝 s] fun t => ‖t - s‖ ^ j

omit [NormedSpace ℂ B]
theorem aux_lem_31872 (c : A) : aux_sym_4312 s 0 fun _ => c := by
  simp only [aux_sym_4312, pow_zero]
  exact isBigO_const_const _ one_ne_zero _
theorem aux_sym_4312.mul (a : aux_sym_4312 s i f) (b : aux_sym_4312 s j g) : aux_sym_4312 s (i + j) fun t => f t * g t :=
  (IsBigO.mul a b).congr_right fun _ => (pow_add _ _ _).symm
theorem aux_sym_4312.aux_decl_224 (c : A) (b : aux_sym_4312 s j g) : aux_sym_4312 s j fun t => c * g t := by simpa only [zero_add] using (aux_lem_31872 c).mul b
theorem aux_sym_4312.aux_decl_24 (b : aux_sym_4312 s j g) (c : A) : aux_sym_4312 s j fun t => g t * c := b.mul (aux_lem_31872 c)
theorem aux_sym_4312.add (a : aux_sym_4312 s j f) (b : aux_sym_4312 s j g) : aux_sym_4312 s j fun t => f t + g t := IsBigO.add a b
theorem aux_sym_4312.aux_sym_60 (a : aux_sym_4312 s j f) (b : aux_sym_4312 s j g) : aux_sym_4312 s j fun t => f t - g t := IsBigO.sub a b
theorem aux_sym_4312.aux_sym_191 (a : aux_sym_4312 s j f) : aux_sym_4312 s j fun t => -f t := IsBigO.neg_left a
theorem aux_sym_4312.star (a : aux_sym_4312 s j f) : aux_sym_4312 s j fun t => star (f t) :=
  ((IsBigO.norm_left a).congr_left fun t => (norm_star (f t)).symm).of_norm_left
theorem aux_sym_4312.aux_decl_44 (a : aux_sym_4312 s (j + 1) f) : aux_sym_4312 s j f :=
  IsBigO.trans a ((isLittleO_norm_pow_norm_pow j.lt_succ_self).comp_tendsto (tendsto_sub_nhds_zero_iff.2 tendsto_id)).isBigO
theorem aux_sym_4312.ev (a : aux_sym_4312 s j f) (h : ∀ᶠ t in 𝓝 s, g t = f t) : aux_sym_4312 s j g := IsBigO.congr' a (EventuallyEq.symm h) .rfl
theorem aux_sym_4312.eq (a : aux_sym_4312 s j f) (h : ∀ t, g t = f t) : aux_sym_4312 s j g := a.ev (.of_forall h)
theorem aux_sym_4312.aux_sym_39 {S : Finset ℕ} {f : ℕ → B → A} (h : ∀ k ∈ S, aux_sym_4312 s j (f k)) : aux_sym_4312 s j fun t => ∑ k ∈ S, f k t :=
  (IsBigO.sum h).congr_left fun _ => by simp only [Finset.sum_apply]
theorem aux_lem_10182 (h : f =O[𝓝 s] fun t => t - s) : aux_sym_4312 s 1 f := h.norm_right.congr_right fun _ => (pow_one _).symm
theorem aux_sym_4312.bound (a : aux_sym_4312 s j f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 s, ‖f t‖ ≤ C * ‖t - s‖ ^ j := by
  obtain ⟨c, c0, h⟩ := IsBigO.exists_nonneg a
  exact ⟨c, c0, h.bound.mono fun t h => by rwa [norm_pow, norm_norm] at h⟩

theorem aux_sym_1413 (σ : A) (a : aux_sym_4312 s 2 fun t => f t - g t) (b : aux_sym_4312 s 1 g) :
    aux_sym_4312 s 3 fun t => σ * star (f t) * σ * f t - σ * star (g t) * σ * g t :=
  have c : aux_sym_4312 s 1 f := (a.aux_decl_44.add b).eq fun _ => (sub_add_cancel _ _).symm
  ((((a.star.aux_decl_224 σ).aux_decl_24 σ).mul c).add (((b.star.aux_decl_224 σ).aux_decl_24 σ).mul a)).eq fun t => by rw [star_sub]; noncomm_ring

theorem term {p F σ : A} {τ G P : B → A} (o : Or p F) (sp : star p = p) (sF : star F = F) (aux_sym_9323 : σ * σ = 1) (cp : σ * p = p * σ)
    (cF : σ * F = F * σ) (c1 : ∀ t, σ * τ t = -(τ t * σ)) (c2 : ∀ t, σ * star (τ t) = -(star (τ t) * σ))
    (aux_sym_10146 : ∀ t, F * star (τ t) * p = star (τ t) * p)
    (e : ∀ᶠ t in 𝓝 s, p * g t = p ∧ F * g t = 0 ∧ G t * P t = P t ∧ P t * G t = G t ∧ P t * P t = P t ∧ star (P t) * σ = σ * P t)
    (h_step_41061 : aux_sym_4312 s 1 τ) (aux_sym_9350 : aux_sym_4312 s 2 fun t => g t - p - τ t * p) (h_step_15509 : aux_sym_4312 s 2 fun t => G t - F - (1 - F) * τ t * F)
    (h_step_16214 : aux_sym_4312 s 1 fun t => P t - F) :
    aux_sym_4312 s 3 fun t => σ * star (g t) * σ * (1 - P t) * g t - (p + p * τ t * star (τ t) * p - p * star (τ t) * τ t * p) := by
  have aux_sym_10762 : aux_sym_4312 s 1 fun t => g t - p := (aux_sym_9350.aux_decl_44.add (h_step_41061.aux_decl_24 p)).eq fun _ => (sub_add_cancel _ _).symm
  have h_step_36445 : aux_sym_4312 s 1 fun t => G t - F := (h_step_15509.aux_decl_44.add ((h_step_41061.aux_decl_224 (1 - F)).aux_decl_24 F)).eq fun _ => (sub_add_cancel _ _).symm
  have aux_sym_543 : aux_sym_4312 s 0 g := (aux_sym_10762.aux_decl_44.add (aux_lem_31872 p)).eq fun _ => (sub_add_cancel _ _).symm
  have h_step_45498 : aux_sym_4312 s 1 fun t => P t * g t := (h_step_16214.mul aux_sym_543).ev (e.mono fun t h => by rw [sub_mul, h.2.1, sub_zero])
  have aux_sym_3336 : σ * F * σ = F := by rw [cF, mul_assoc, aux_sym_9323, mul_one]
  have aux_sym_7167 : σ * p * σ = p := by rw [cp, mul_assoc, aux_sym_9323, mul_one]
  have h_step_32028 := (h_step_36445.star.aux_decl_224 σ).aux_decl_24 σ
  have h_step_28720 : aux_sym_4312 s 2 fun t => P t * g t - -(star (τ t) * p) :=
    ((((((h_step_15509.star.aux_decl_224 σ).aux_decl_24 σ).aux_decl_24 p).add (h_step_32028.mul aux_sym_10762)).aux_sym_60 (h_step_32028.mul h_step_45498)).add (h_step_36445.mul h_step_45498)).ev (e.mono fun t h => by
      obtain ⟨-, h2, h3, h4, -, aux_sym_10106⟩ := h
      have aux_sym_7635 : σ * (F * (star (τ t) * (1 - F))) * σ * p = -(star (τ t) * p) := by
        linear_combination (norm := noncomm_ring) σ * F * star (τ t) * (1 - F) * cp - σ * F * star (τ t) * o.aux_sym_6220 * σ
          + σ * aux_sym_10146 t * σ + c2 t * p * σ - star (τ t) * aux_sym_7167
      have aux_sym_4725 : star (G t) * σ * g t = star (G t) * σ * (P t * g t) := by
        rw [← mul_assoc, mul_assoc (star (G t)) σ (P t), ← aux_sym_10106, ← mul_assoc, ← star_mul, h4]
      have aux_sym_5959 : σ * F * σ * g t = 0 := by rw [aux_sym_3336, h2]
      have aux_sym_6145 : σ * F * σ * (P t * g t) = F * (P t * g t) := by rw [aux_sym_3336]
      have aux_sym_8537 : G t * (P t * g t) = P t * g t := by rw [← mul_assoc, h3]
      simp only [star_sub, star_mul, star_one, sF]
      linear_combination (norm := noncomm_ring) aux_sym_7635 - σ * aux_sym_4725 + aux_sym_5959 - aux_sym_6145 - aux_sym_8537)
  refine ((aux_sym_1413 σ aux_sym_9350 (h_step_41061.aux_decl_24 p)).aux_sym_60 (aux_sym_1413 σ h_step_28720 (h_step_41061.star.aux_decl_24 p).aux_sym_191)).ev (e.mono fun t h => ?_)
  obtain ⟨h1, -, -, -, h5, aux_sym_10106⟩ := h
  have h_step_48525 : star (g t) * p = p := by simpa only [star_mul, sp] using congrArg star h1
  have aux_sym_5336 : σ * p * σ * g t = p := by rw [aux_sym_7167, h1]
  have aux_sym_5555 : σ * star (g t) * σ * p = p := by
    linear_combination (norm := noncomm_ring) σ * star (g t) * cp + σ * h_step_48525 * σ + aux_sym_7167
  have aux_sym_3657 : σ * p * σ * p = p := by rw [aux_sym_7167, o.pp]
  have aux_sym_4350 : σ * p * star (τ t) * σ = -(p * star (τ t)) := by
    linear_combination (norm := noncomm_ring) σ * p * c2 t - aux_sym_7167 * star (τ t)
  have aux_sym_725 : σ * p * τ t * σ = -(p * τ t) := by linear_combination (norm := noncomm_ring) σ * p * c1 t - aux_sym_7167 * τ t
  have aux_sym_5151 : star (P t) * σ * P t = σ * P t := by rw [aux_sym_10106, mul_assoc, h5]
  simp only [star_sub, star_mul, star_neg, star_star, sp]
  linear_combination (norm := noncomm_ring) aux_sym_5336 + aux_sym_5555 - aux_sym_3657 + aux_sym_4350 * τ t * p + σ * star (g t) * aux_sym_5151 * g t - aux_sym_725 * star (τ t) * p

theorem aux_decl_130 {E H K : B → A} (h_step_43641 : aux_sym_4312 s 2 E) (h_step_44163 : aux_sym_4312 s 3 fun t => H t - (1 + E t)) (e : ∀ᶠ t in 𝓝 s, K t * H t = 1) :
    aux_sym_4312 s 3 fun t => K t - (1 - E t) := by
  have aux_sym_9003 : aux_sym_4312 s 1 fun t => 1 - H t := (h_step_44163.aux_decl_44.add h_step_43641).aux_decl_44.aux_sym_191.eq fun t => by noncomm_ring
  have z : Tendsto (fun t : B => ‖t - s‖ ^ 1) (𝓝 s) (𝓝 0) := by
    simpa only [pow_one] using tendsto_norm_sub_self s
  have l := (tendsto_zero_iff_norm_tendsto_zero.1 (IsBigO.trans_tendsto aux_sym_9003 z)).eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)
  have aux_sym_6372 : aux_sym_4312 s 0 K := IsBigO.of_bound (2 * ‖(1 : A)‖) ((e.and l).mono fun t h => by
    have a : K t = K t * (1 - H t) + 1 := by linear_combination (norm := noncomm_ring) h.1
    have b := (norm_add_le (K t * (1 - H t)) 1).trans (add_le_add_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left h.2 (norm_nonneg _))) _)
    rw [← a] at b
    rw [pow_zero, norm_one (α := ℝ), mul_one]
    linarith)
  have aux_sym_2337 : aux_sym_4312 s (0 + 3) _ := aux_sym_6372.mul ((h_step_43641.mul h_step_43641).aux_decl_44.aux_sym_60 (h_step_44163.mul ((aux_lem_31872 1).aux_sym_60 h_step_43641.aux_decl_44.aux_decl_44)))
  exact aux_sym_2337.ev (e.mono fun t h => by linear_combination (norm := noncomm_ring) h * (1 - E t))

variable [NormedSpace ℂ B]
theorem of_linear_map_complex_lem_20 [FiniteDimensional ℂ B] (θ : B →ₗ[ℂ] A) : aux_sym_4312 s 1 fun t => θ (t - s) :=
  aux_lem_10182 ((LinearMap.toContinuousLinearMap θ).isBigO_sub _ s)
theorem complex_deriv_of_eventually_lem_2 (d : ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ f t) (d' : DifferentiableAt ℂ (fderiv ℂ f) s) :
    aux_sym_4312 s 2 fun t => f t - f s - fderiv ℂ f s (t - s) := by
  obtain ⟨c, c0, h⟩ := d'.isBigO_sub.exists_nonneg
  obtain ⟨r, aux_sym_6612, hr⟩ := Metric.eventually_nhds_iff_ball.1 (d.and h.bound)
  refine IsBigO.of_bound c (mem_of_superset (ball_mem_nhds s aux_sym_6612) fun t ht => ?_)
  have sub : closedBall s ‖t - s‖ ⊆ ball s r := closedBall_subset_ball (mem_ball_iff_norm.1 ht)
  have := (convex_closedBall s ‖t - s‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℂ) (f := f) (φ := fderiv ℂ f s)
    (C := c * ‖t - s‖) (fun x hx => (hr x (sub hx)).1)
    (fun x hx => (hr x (sub hx)).2.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) c0))
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)
  rwa [Set.mem_setOf_eq, norm_pow, norm_norm, pow_two, ← mul_assoc]

end aux_sym_7646.aux_sym_8701.aux_sym_8648
