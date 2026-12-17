import Proofs.NumberField.NumberFieldMvpolyMatrix45
import Proofs.LinearMap.LinearMapComplexAnalyticEq2
import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero2

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_3620.AuxNs931
open aux_sym_9078 Finset Matrix Complex Metric AuxNs6402.A
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184)
open aux_sym_9078.N (matrixDef_295)
open scoped ContDiff
variable {g : ℕ}

theorem aux_le_lem_477 (g : ℕ) : 4 * ((g + 1 : ℝ) ^ (g + 1) * 4 ^ g) ^ 2 ≤ aux_sym_6 g ∧ (7 * g + 1 : ℝ) ^ g ≤ aux_sym_6 g ∧
    4 * ((g + 1 : ℝ) * 4 ^ g) ≤ aux_sym_6 g ∧ (16 : ℝ) ≤ aux_sym_6 g := by
  have h1 : 4 * ((g + 1) * 4 ^ g) ≤ aux_sym_6 g := le_trans (Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_right _
    (Nat.le_self_pow (Nat.succ_ne_zero g) _)).trans (Nat.le_self_pow two_ne_zero _))) (aux_sym_10951 g).1
  have h2 : 2 ^ 4 ≤ aux_sym_6 g := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h3 : _ ≤ aux_sym_6 g := (aux_sym_10951 g).1
  have h4 : _ ≤ aux_sym_6 g := (aux_sym_10951 g).2
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem aux_lem_19690 (v : complexDef_360 g) {i j : Fin g} (h : i ≤ j) : sym v i j = v ⟨(i, j), h⟩ := dif_pos h

theorem aux_eq_lem_7464 (v : complexDef_360 g) (i j : Fin g) : sym v i j = sym v j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [aux_lem_19690 v h.le]; symm; exact dif_neg h.not_ge
  · rfl
  · rw [aux_lem_19690 v h.le]; exact dif_neg h.not_ge

theorem aux_eq_lem_2858 (i j : Fin g) : ∃ p, ∀ v : complexDef_360 g, sym v i j = v p :=
  (le_total i j).elim (fun h => ⟨_, fun v => aux_lem_19690 v h⟩) fun h => ⟨_, fun v => (aux_eq_lem_7464 v i j).trans (aux_lem_19690 v h)⟩

theorem aux_eq_lem_2150 (t : AuxStruct232 g → ℝ) (p : aux_sym_6959 g) : (aux_sym_178 t p).re = aux_sym_4166 p t := by simp [aux_sym_178]
theorem aux_eq_lem_1973 (t : AuxStruct232 g → ℝ) (p : aux_sym_6959 g) : (aux_sym_178 t p).im = aux_sym_3429 p.1.1 p.1.2 t := by simp [aux_sym_178]

theorem aux_eq_lem_13125 {t : AuxStruct232 g → ℝ} {u : complexDef_360 g} (h1 : ∀ p, aux_sym_4166 p t = (u p).re) (h2 : ∀ i j, i ≤ j → aux_sym_3429 i j t = aux_sym_6666 u i j) : aux_sym_178 t = u :=
  funext fun p => Complex.ext ((aux_eq_lem_2150 t p).trans (h1 p)) ((aux_eq_lem_1973 t p).trans ((h2 _ _ p.2).trans (congrArg im (aux_lem_19690 u p.2))))

theorem le_of_dist_lem_16 {t : AuxStruct232 g → ℝ} {v : complexDef_360 g} {ρ : ℝ} (h : v ∈ closedBall (aux_sym_178 t) ρ) (i j : Fin g) : |aux_sym_6666 v i j - aux_sym_3429 i j t| ≤ ρ := by
  wlog l : i ≤ j generalizing i j
  · have := this j i (le_of_not_ge l)
    rwa [aux_sym_6666, aux_eq_lem_7464, aux_sym_3429, aux_eq_lem_15215] at this
  rw [aux_sym_6666, aux_lem_19690 v l, ← aux_eq_lem_1973 t ⟨(i, j), l⟩, ← sub_im]
  exact (abs_im_le_norm _).trans ((norm_le_pi_norm (v - aux_sym_178 t) _).trans (mem_closedBall_iff_norm.1 h))

theorem le_of_dist_lem_4 {t : AuxStruct232 g → ℝ} {v : complexDef_360 g} (h : v ∈ closedBall (aux_sym_178 t) (1 / (aux_sym_6 g : ℝ) ^ 3)) :
    v ∈ aux_sym_6687 g ∧ ∀ i, aux_sym_4684 i t ≤ 2 * aux_sym_6666 v i i := by
  obtain ⟨a, b, c, d⟩ := aux_sym_3679 (Y := aux_sym_6666 v) (aux_sym_3790 t) (one_le_pow₀ (by norm_num)) (aux_sym_10741 t) (aux_le_lem_477 g).1 (le_of_dist_lem_16 h)
  refine ⟨⟨b, c, d, fun p => ?_⟩, a⟩
  have h1 := (abs_re_le_norm _).trans ((norm_le_pi_norm (v - aux_sym_178 t) p).trans (mem_closedBall_iff_norm.1 h))
  have h2 : 1 / (aux_sym_6 g : ℝ) ^ 3 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith [(aux_le_lem_477 g).2.2.2])) (by positivity)
  rw [Pi.sub_apply, sub_re, aux_eq_lem_2150] at h1
  linarith [abs_sub_abs_le_abs_sub (v p).re (aux_sym_4166 p t), show |aux_sym_4166 p t| < 1 from aux_lt_lem_901 _]

theorem le_of_norm_lem_2 {v Δ : complexDef_360 g} {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p : aux_sym_6959 g, ‖Δ p‖ ≤ a * min (aux_sym_6666 v p.1.1 p.1.1) (aux_sym_6666 v p.1.2 p.1.2) ^ 2) :
    aux_sym_9502 v Δ ≤ (aux_sym_6 g : ℝ) ^ 2 / 2 * a := by
  refine (sum_le_card_nsmul _ _ a fun p _ => div_le_of_le_mul₀ (sq_nonneg _) a0 (h p)).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (card_le_lem_153 g)).trans ?_) a0
  have h1 := (aux_le_lem_477 g).2.2.1
  have h2 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have h3 : (0 : ℝ) ≤ g := g.cast_nonneg
  have h4 : 4 * (g : ℝ) ≤ aux_sym_6 g := by nlinarith
  push_cast
  nlinarith

theorem aux_lem_28683 {v Δ : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_6687 g) {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p, ‖Δ p‖ ≤ a) : 1 / (aux_sym_6 g : ℝ) ^ 4 * aux_sym_9502 v Δ ≤ 1 / 2 * a := by
  have aux_sym_3759 : (0 : ℝ) < aux_sym_6 g := by linarith [(aux_le_lem_477 g).2.2.2]
  refine (mul_le_mul_of_nonneg_left (le_of_norm_lem_2 (a := a * (aux_sym_6 g : ℝ) ^ 2) (by positivity) fun p => (h p).trans ?_)
    (by positivity)).trans_eq (by field_simp)
  rw [mul_assoc, ← mul_pow, mul_min_of_nonneg _ _ aux_sym_3759.le]
  exact le_mul_of_one_le_right a0 (one_le_pow₀ (le_min (aux_sym_6589.1 _).le (aux_sym_6589.1 _).le))

theorem aux_lem_20944 (p : aux_sym_6959 g) : ContDiff ℝ ω fun t => aux_sym_178 t p :=
  of_complex_lem_957 (by simp only [aux_eq_lem_2150]; exact aux_lem_23786 (aux_mem_lem_912 g).2 (aux_le_lem_9546 (aux_mem_lem_2180 (.inl p))))
    (by simp only [aux_eq_lem_1973]; exact aux_lem_23786 (aux_mem_lem_912 g).2 (aux_sym_60 (List.subset_append_right _ (aux_sym_6390 g)) (aux_mem_lem_1597 p.1.1 p.1.2)))

theorem aux_decl_367 {ψ : complexDef_360 g → complexDef_360 g} {δ : aux_sym_6959 g → complexDef_360 g → complexDef_360 g} (hs : ∀ p, aux_sym_2464 (fun _ => 1 / (aux_sym_6 g : ℝ) ^ 4) fun v => ψ v p)
    (hd : ∀ k, ∀ v ∈ aux_sym_6687 g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1) :
    ∃ T : (AuxStruct232 g → ℝ) → complexDef_360 g, ContDiff ℝ ω T ∧ (∀ t, T t ∈ aux_sym_6687 g ∧ T t + ψ (T t) = aux_sym_178 t) ∧
      (∀ p, matrixDef_295 p → ∃ t, sym (T t) = p) ∧
      (∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => aux_sym_178 t k) t ξ • δ k (T t)) ∧
      ∀ t ξ Λ, 0 ≤ Λ → (∀ p, |fderiv ℝ (aux_sym_4166 p) t ξ| ≤ Λ) → (∀ i j, |fderiv ℝ (aux_sym_344 i j) t ξ| ≤ Λ) →
        (∀ k : Fin g, |fderiv ℝ (aux_sym_2758 (k + 1)) t ξ| ≤ Λ) → aux_sym_9502 (T t) (fderiv ℝ T t ξ) ≤ (aux_sym_6 g : ℝ) ^ 7 * Λ := by
  obtain ⟨-, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := aux_le_lem_477 g
  have aux_sym_3759 : (0 : ℝ) < aux_sym_6 g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have aux_sym_6713 : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ aux_sym_6 g := by nlinarith
  have aux_sym_7757 : 3 * (g : ℝ) + 1 ≤ aux_sym_6 g := by nlinarith
  have e0 : 0 < 1 / (aux_sym_6 g : ℝ) ^ 4 := by positivity
  have e1 : 1 / (aux_sym_6 g : ℝ) ^ 3 = aux_sym_6 g * (1 / (aux_sym_6 g : ℝ) ^ 4) := by field_simp
  have e2 : (aux_sym_6 g : ℝ) ^ 2 * ((aux_sym_6 g : ℝ) ^ 2 * (1 / (aux_sym_6 g : ℝ) ^ 4)) = 1 := by field_simp
  have aux_sym_5420 : ∀ v ∈ aux_sym_6687 g, AnalyticAt ℂ ψ v := fun v aux_sym_6589 => AnalyticAt.pi fun p => (hs p v aux_sym_6589).1
  have dp : ∀ v ∈ aux_sym_6687 g, ∀ Δ p, ‖fderiv ℂ ψ v Δ p‖ ≤ 1 / (aux_sym_6 g : ℝ) ^ 4 * aux_sym_9502 v Δ := fun v aux_sym_6589 Δ p => by
    rw [show fderiv ℂ ψ v = _ from fderiv_pi fun p => (hs p v aux_sym_6589).1.differentiableAt]
    exact (hs p v aux_sym_6589).2.2 Δ
  have hf : ∀ v ∈ aux_sym_6687 g, ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖ := fun v aux_sym_6589 Δ => (pi_norm_le_iff_of_nonneg (by positivity)).2
    fun p => (dp v aux_sym_6589 Δ p).trans (aux_lem_28683 aux_sym_6589 (norm_nonneg _) (norm_le_pi_norm Δ))
  have aux_sym_10448 : ∀ v ∈ aux_sym_6687 g, ‖ψ v‖ ≤ 1 / (aux_sym_6 g : ℝ) ^ 4 := fun v aux_sym_6589 => (pi_norm_le_iff_of_nonneg e0.le).2 fun p => (hs p v aux_sym_6589).2.1
  obtain ⟨τ, hτ⟩ := aux_decl_130 (R := aux_sym_6687 g) (ψ := ψ) (ρ := 1 / (aux_sym_6 g : ℝ) ^ 3) (by positivity) fun v aux_sym_6589 =>
    ⟨aux_sym_5420 v aux_sym_6589, (aux_sym_10448 v aux_sym_6589).trans (by rw [e1]; nlinarith), hf v aux_sym_6589⟩
  replace hτ := fun t => hτ (aux_sym_178 t) fun v aux_sym_6589 => (le_of_dist_lem_4 aux_sym_6589).1
  have aux_sym_6198 : ContDiff ℝ ω (aux_sym_178 (g := g)) := contDiff_pi.2 aux_lem_20944
  have aux_sym_3156 := of_complex_analytic_lem_13 (fun t => (hτ t).1) aux_sym_6198
  have aux_sym_10769 := fun t => le_of_dist_lem_4 (hτ t).2.1
  have key : ∀ t ξ, fderiv ℝ (fun t => τ (aux_sym_178 t)) t ξ + fderiv ℂ ψ (τ (aux_sym_178 t)) (fderiv ℝ (fun t => τ (aux_sym_178 t)) t ξ) =
      fun k => fderiv ℝ (fun t => aux_sym_178 t k) t ξ := fun t ξ => by
    have d := aux_sym_3156.differentiable (by simp) t
    have c := complex_deriv_eq_lem_20 (T := fun t => τ (aux_sym_178 t)) (aux_sym_5420 _ (aux_sym_10769 t).1).differentiableAt d ξ
    rw [← c.2, ← ContinuousLinearMap.add_apply, ← fderiv_fun_add d c.1, funext fun t => (hτ t).2.2.1,
      show fderiv ℝ (fun t => aux_sym_178 t) t = _ from fderiv_pi fun p => (aux_lem_20944 p).differentiable (by simp) t]
    rfl
  refine ⟨_, aux_sym_3156, fun t => ⟨(aux_sym_10769 t).1, (hτ t).2.2.1⟩, ?_, fun t ξ => eq_of_complex_norm_lem_17 (hf _ (aux_sym_10769 t).1) ?_, fun t ξ Λ h_step_25883 h1 h2 h3 => ?_⟩
  · rintro p ⟨⟨s1, -⟩, s2, ν, d, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7⟩
    have sp : sym (aux_sym_1184 p) = p := Matrix.ext fun i j => (le_total i j).elim (fun h => aux_lem_19690 _ h) fun h =>
      (aux_eq_lem_7464 _ i j).trans ((aux_lem_19690 _ h).trans (s1.apply i j))
    have u : AuxNs882 ν := ⟨a1, a2, fun i j => by
      rcases lt_trichotomy i j with h | rfl | h
      exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
    have aux_sym_3129 : ∀ i j, aux_sym_6666 (aux_sym_1184 p) i j = aux_sym_7256 ν d i j := fun i j => by
      rw [aux_sym_6666, sp, ← eq_of_matrix_lem_559, ← a7]; rfl
    have aux_sym_7933 := aux_eq_lem_13310 u aux_sym_6438 fun i j _ => aux_sym_3129 i j
    obtain ⟨t0, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_le_lem_10317 (Y := aux_sym_6666 (aux_sym_1184 p)) (η := 0) (fun q => (aux_sym_1184 p q).re)
      (fun q => (s2 _ _).trans_lt (by norm_num)) a1 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 (fun i => by linarith [aux_sym_6438 i]) fun i j h => by simp [aux_sym_7933 i j h]
    have e := aux_eq_lem_13125 aux_sym_8407 aux_sym_5404
    have aux_sym_10081 : aux_sym_1184 p ∈ aux_sym_6687 g := (le_of_dist_lem_4 (t := t0) (by rw [e]; exact mem_closedBall_self (by positivity))).1
    have nb : aux_sym_1184 p + ψ (aux_sym_1184 p) ∈ closedBall (aux_sym_178 t0) (1 / (aux_sym_6 g : ℝ) ^ 4) := by
      rw [e, mem_closedBall, dist_self_add_left]; exact aux_sym_10448 _ aux_sym_10081
    have dl : ∀ i, 8 * (aux_sym_6 g * (1 / (aux_sym_6 g : ℝ) ^ 4)) ≤ d i := fun i => by
      have := (aux_sym_10741 t0).one i
      simp only [aux_sym_6691, aux_sym_7933 i i le_rfl, a1, mul_one] at this
      refine le_of_mul_le_mul_left ?_ aux_sym_3759
      have k : 0 < (aux_sym_6 g : ℝ) ^ 2 * (1 / (aux_sym_6 g : ℝ) ^ 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right cN (aux_sym_6438 i).le, mul_le_mul_of_nonneg_right (show 2 ≤ (aux_sym_6 g : ℝ) ^ 2 by nlinarith) k.le]
    have η := mul_le_mul_of_nonneg_right aux_sym_6544 e0.le
    obtain ⟨t, c1, -, aux_sym_10146⟩ := aux_le_lem_10317 (Y := aux_sym_6666 (aux_sym_1184 p + ψ (aux_sym_1184 p))) (fun q => ((aux_sym_1184 p + ψ (aux_sym_1184 p)) q).re) (fun q => by
        have aux_sym_5336 := (abs_re_le_norm _).trans ((norm_le_pi_norm _ q).trans (aux_sym_10448 _ aux_sym_10081))
        have aux_sym_5555 : 1 / (aux_sym_6 g : ℝ) ^ 4 < 1 / 2 := one_div_lt_one_div_of_lt two_pos
          (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
        rw [Pi.add_apply, add_re]
        exact (abs_add_le _ _).trans_lt (by linarith [show |(aux_sym_1184 p q).re| ≤ 1 / 2 from s2 _ _])) a1 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 dl
      fun i j h => (aux_le_lem_890 u dl (by positivity) e0.le (fun i j h => by rw [← aux_sym_3129, ← aux_sym_5404 i j h]; exact le_of_dist_lem_16 nb i j)
        (η.trans (by linarith [mul_pos aux_sym_3759 e0])) i j h).trans η
    exact ⟨t, (congrArg sym ((hτ t).2.2.2 _ aux_sym_10081 (aux_eq_lem_13125 c1 aux_sym_10146).symm)).trans sp⟩
  · rw [key, map_sum, ← sum_add_distrib]
    simp only [map_smul, ← smul_add, hd _ _ (aux_sym_10769 t).1]
    exact pi_eq_sum_univ' _
  · have k := key t ξ
    have aux_sym_6643 : ∀ Δ, 0 ≤ aux_sym_9502 (τ (aux_sym_178 t)) Δ := fun Δ => sum_nonneg fun _ _ => by positivity
    generalize fderiv ℝ (fun t => τ (aux_sym_178 t)) t ξ = Δ at k ⊢
    have aux_sym_5336 := aux_lem_28683 (aux_sym_10769 t).1 (mul_nonneg e0.le (aux_sym_6643 Δ)) (dp _ (aux_sym_10769 t).1 Δ)
    have aux_sym_5555 : aux_sym_9502 (τ (aux_sym_178 t)) Δ ≤ aux_sym_9502 (τ (aux_sym_178 t)) (Δ + fderiv ℂ ψ (τ (aux_sym_178 t)) Δ) + aux_sym_9502 (τ (aux_sym_178 t)) (fderiv ℂ ψ (τ (aux_sym_178 t)) Δ) := by
      simp only [aux_sym_9502, ← sum_add_distrib, ← add_div]
      exact sum_le_sum fun p _ => div_le_div_of_nonneg_right (norm_le_add_norm_add _ _) (sq_nonneg _)
    have aux_sym_3657 := le_of_norm_lem_2 (v := τ (aux_sym_178 t)) (Δ := fun k => fderiv ℝ (fun t => aux_sym_178 t k) t ξ) (a := (aux_sym_6 g : ℝ) ^ 5 * Λ)
      (by positivity) fun p => by
        have aux_sym_3724 : ∀ {f : AuxNs6402.aux_sym_6047 (AuxStruct232 g)} {D}, f ∈ AuxNs6402.W (aux_sym_1764 g) ^ D → DifferentiableAt ℝ f t := fun h =>
          ((aux_lem_23786 (aux_mem_lem_912 g).2 h).differentiable (by simp)) t
        refine (complex_deriv_le_lem_5 (x := aux_sym_4166 p) (aux_sym_3724 (aux_le_lem_9546 (aux_mem_lem_2180 (.inl p)))) (aux_sym_3724 (aux_sym_60 (List.subset_append_right _ (aux_sym_6390 g))
          (aux_mem_lem_1597 p.1.1 p.1.2)))).trans ((add_le_add (h1 p) (deriv_le_lem_2 h2 h3 _ _)).trans ?_)
        have g1 := (aux_sym_10741 t).one p.1.1
        have m : 4 ^ g * aux_sym_4684 p.1.1 t ≤ (aux_sym_6 g : ℝ) ^ 2 * min (aux_sym_6666 (τ (aux_sym_178 t)) p.1.1 p.1.1) (aux_sym_6666 (τ (aux_sym_178 t)) p.1.2 p.1.2) := by
          have : ∀ j, p.1.1 ≤ j → 4 ^ g * aux_sym_4684 p.1.1 t ≤ (aux_sym_6 g : ℝ) ^ 2 * aux_sym_6666 (τ (aux_sym_178 t)) j j := fun j hj => by
            have aux_sym_1323 := mul_le_mul_of_nonneg_left ((aux_sym_10741 t).le _ j hj) (zero_le_one.trans c1)
            have aux_sym_1492 := mul_le_mul_of_nonneg_left ((aux_sym_10769 t).2 j) (sq_nonneg (aux_sym_6 g : ℝ))
            have aux_sym_4257 := mul_le_mul_of_nonneg_right (show 2 * ((4 : ℝ) ^ g * 4 ^ g) ≤ (aux_sym_6 g : ℝ) ^ 2 by nlinarith) ((aux_sym_10741 t).pos j).le
            linarith
          rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
          exact le_min (this _ le_rfl) (this _ p.2)
        generalize 4 ^ g * aux_sym_4684 p.1.1 t = A at g1 m ⊢
        generalize min (aux_sym_6666 (τ (aux_sym_178 t)) p.1.1 p.1.1) (aux_sym_6666 (τ (aux_sym_178 t)) p.1.2 p.1.2) = y at m ⊢
        have aux_sym_1323 := mul_le_mul_of_nonneg_right (one_le_pow₀ g1 (n := 2)) h_step_25883
        have aux_sym_1492 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans g1) m 2) h_step_25883
        have aux_sym_4257 := mul_le_mul aux_sym_7757 aux_sym_1492 (by positivity) aux_sym_3759.le
        linarith
    rw [k] at aux_sym_5555
    rw [mul_left_comm] at aux_sym_5336
    linarith [le_of_mul_le_mul_left aux_sym_5336 e0]

end aux_sym_3620.AuxNs931
