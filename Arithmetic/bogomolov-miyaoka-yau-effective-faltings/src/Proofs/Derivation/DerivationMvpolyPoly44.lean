import Proofs.General.AuxLemmas912

noncomputable section

open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs1513

private def mvpolyCoeffSumDef_30 (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) : ℝ :=
  ∑ m ∈ Δ.support, ((Δ.coeff m).natAbs : ℝ)

private lemma norm_le_of_mvpoly_complex_lem_7 {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} {d : ℕ} (hΔ : Δ.IsHomogeneous d)
    (G : AuxNs781 ℂ) {K : ℝ} (hG : ∀ m, ‖G.coeff m‖ ≤ K) :
    ‖aux_sym_42 Δ G‖ ≤ mvpolyCoeffSumDef_30 Δ * K ^ d := by
  unfold aux_sym_42
  rw [aeval_def, eval₂_eq, mvpolyCoeffSumDef_30, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  have aux_sym_8921 : ∑ n ∈ m.support, m n = d := by
    have h := hΔ (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  refine mul_le_mul (le_of_eq ?_) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)
  · simp [Nat.cast_natAbs]
  · calc ∏ n ∈ m.support, ‖G.coeff n ^ m n‖ ≤ ∏ n ∈ m.support, K ^ m n := by
          gcongr with n hn
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hG n) _
      _ = K ^ d := by rw [Finset.prod_pow_eq_pow_sum, aux_sym_8921]

private lemma aux_eq_lem_5541 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : AuxNs781 R) : aux_sym_42 Δ (map φ G) = φ (aux_sym_42 Δ G) := by
  simp only [aux_sym_42, aeval_def, hom_eval₂, coeff_map]
  congr 1
  exact RingHom.ext_int _ _

private lemma eval_eq_of_ring_hom_lem_2 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (P : AuxNs781 R)
    (y : Fin 3 → R) : eval (φ ∘ y) (map φ P) = φ (eval y P) := by
  rw [eval_map]
  change _ = φ (eval₂ (RingHom.id R) y P)
  rw [hom_eval₂, RingHom.comp_id]
  rfl

private lemma eval_eq_lem_43 {P : AuxNs781 ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (c : ℂ)
    (y : Fin 3 → ℂ) : eval (c • y) P = c ^ n * eval y P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have aux_sym_8921 : ∑ j, m j = n := by
    have h := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    aux_sym_8921]
  ring

private lemma norm_le_of_mvpoly_complex_lem_3 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (h_step_36126 : AuxNs3808)
    (hδ : 3 ≤ δ) (hΔ : mvpolyCoeffSumDef_32 δ Δ) {G : AuxNs781 ℂ} (hG : G.IsHomogeneous δ)
    (hc : ∀ m, ‖G.coeff m‖ ≤ 1) {x : Fin 3 → ℂ} {i : Fin 3} (hxi : x i = 1) (hx : eval x G = 0)
    (hg : ‖aux_sym_5438 G x‖ ≤ 1) :
    ‖aux_sym_42 Δ G‖ ≤ 7 ^ (3 * (δ - 1) ^ 2) * mvpolyCoeffSumDef_30 Δ * ‖aux_sym_5438 G x‖ ^ 2 := by
  set g := aux_sym_5438 G x with h_step_45057
  have hS0 : 0 ≤ mvpolyCoeffSumDef_30 Δ := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rcases (norm_nonneg g).eq_or_lt with h0 | hpos
  · have hg0 : g = 0 := norm_eq_zero.mp h0.symm
    have h := (h_step_36126 δ Δ hδ hΔ ℂ G x i ⊥ hG hxi (fun j => by simp [← h_step_45057, hg0])).1 hx
    rw [pow_two, Ideal.bot_mul, Ideal.mem_bot] at h
    rw [h, norm_zero]
    positivity
  set r : ℝ := ‖g‖⁻¹ with h_step_19755
  have hr1 : 1 ≤ r := (one_le_inv₀ hpos).mpr hg
  have hr0 : 0 < r := one_pos.trans_le hr1
  have h_step_47391 : r * ‖g‖ = 1 := inv_mul_cancel₀ hpos.ne'
  set L : AuxNs781 ℂ := ∑ j, C (g j) * X j with h_step_47527
  set B : AuxNs781 ℂ := L * X i ^ (δ - 1) with h_step_18648
  set aux_sym_5986 : AuxNs781 (Polynomial ℂ) :=
    map Polynomial.C G - C (1 - Polynomial.X) * map Polynomial.C B with h_step_49875
  set y : Fin 3 → Polynomial ℂ := Polynomial.C ∘ x with h_step_11123
  have hL : eval x L = 0 := by
    have h := congrArg (eval x) hG.sum_X_mul_pderiv
    simp only [map_sum, map_mul, eval_X, map_nsmul, hx, nsmul_zero] at h
    rw [← h]
    simp only [h_step_47527, map_sum, map_mul, eval_C, eval_X, h_step_45057, aux_sym_5438]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hB : eval x B = 0 := by simp [h_step_18648, hL]
  have h_step_14542 : ∀ j, eval x (pderiv j B) = g j := by
    intro j
    rw [h_step_18648, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hL, zero_mul,
      zero_add, map_pow, eval_X, hxi, one_pow, one_mul, h_step_47527]
    simp [pderiv_X, Pi.single_apply]
  have h_step_56133 : L.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ => by simpa using (isHomogeneous_C (Fin 3) (g j)).mul (isHomogeneous_X ℂ j)
  have h_step_4549 : B.IsHomogeneous δ := by
    have h := h_step_56133.mul (isHomogeneous_X_pow i (δ - 1))
    rwa [show 1 + (δ - 1) = δ by omega] at h
  have h_step_6257 : aux_sym_5986.IsHomogeneous δ := by
    have h := (isHomogeneous_C (Fin 3) (1 - Polynomial.X : Polynomial ℂ)).mul (h_step_4549.map Polynomial.C)
    rw [zero_add] at h
    exact (hG.map Polynomial.C).sub h
  have aux_sym_5060 : ∀ z : ℂ, map (Polynomial.evalRingHom z) aux_sym_5986 = G - C (1 - z) * B := by
    intro z
    have hcomp : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℂ := by ext; simp
    simp [h_step_49875, map_map, hcomp, map_id]
  have aux_sym_1515 : ∀ z : ℂ, (aux_sym_42 Δ aux_sym_5986).eval z = aux_sym_42 Δ (G - C (1 - z) * B) := by
    intro z
    rw [← aux_sym_5060, aux_eq_lem_5541]
    rfl
  have hyi : y i = 1 := by simp [h_step_11123, hxi]
  have aux_sym_398 : eval y aux_sym_5986 = 0 := by
    simp only [h_step_49875, map_sub, map_mul, eval_C, h_step_11123, eval_eq_of_ring_hom_lem_2, hx, hB, map_zero, mul_zero,
      sub_zero]
  have hgr : ∀ j, aux_sym_5438 aux_sym_5986 y j ∈ Ideal.span {(Polynomial.X : Polynomial ℂ)} := by
    intro j
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    have h : Polynomial.eval 0 (aux_sym_5438 aux_sym_5986 y j) = eval x (pderiv j (G - C (1 - 0) * B)) := by
      have hy0 : (Polynomial.evalRingHom 0) ∘ y = x := by funext k; simp [h_step_11123]
      rw [← aux_sym_5060 0, pderiv_map]
      change Polynomial.evalRingHom 0 (eval y (pderiv j aux_sym_5986)) = _
      rw [← eval_eq_of_ring_hom_lem_2, hy0]
    rw [h, sub_zero, map_one, one_mul, map_sub, map_sub, h_step_14542]
    change eval x (pderiv j G) - g j = 0
    rw [h_step_45057]
    exact sub_self _
  obtain ⟨Q, hQ⟩ : (Polynomial.X ^ 2 : Polynomial ℂ) ∣ aux_sym_42 Δ aux_sym_5986 := by
    have h := (h_step_36126 δ Δ hδ hΔ (Polynomial ℂ) aux_sym_5986 y i _ h_step_6257 hyi hgr).1 aux_sym_398
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  have hBc : ∀ n, ‖B.coeff n‖ ≤ 3 * ‖g‖ := by
    intro n
    have hB' : B = ∑ j, monomial (Finsupp.single j 1 + Finsupp.single i (δ - 1)) (g j) := by
      rw [h_step_18648, h_step_47527, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [X_pow_eq_monomial, X, C_mul_monomial, monomial_mul_monomial, mul_one, mul_one]
    rw [hB', coeff_sum]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j : Fin 3, ‖g‖ := Finset.sum_le_sum fun j _ => by
          rw [coeff_monomial]
          split_ifs
          exacts [norm_le_pi_norm g j, by simp]
      _ = 3 * ‖g‖ := by simp
  have hPz : ∀ z : ℂ, ‖z‖ ≤ r → ‖(aux_sym_42 Δ aux_sym_5986).eval z‖ ≤ mvpolyCoeffSumDef_30 Δ * 7 ^ (3 * (δ - 1) ^ 2) := by
    intro z hz
    rw [aux_sym_1515]
    refine norm_le_of_mvpoly_complex_lem_7 hΔ.1 _ fun n => ?_
    rw [coeff_sub, coeff_C_mul]
    have aux_sym_10234 : ‖1 - z‖ ≤ 1 + r := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    calc ‖G.coeff n - (1 - z) * B.coeff n‖ ≤ ‖G.coeff n‖ + ‖1 - z‖ * ‖B.coeff n‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ 1 + (1 + r) * (3 * ‖g‖) :=
          add_le_add (hc n) (mul_le_mul aux_sym_10234 (hBc n) (norm_nonneg _) (by positivity))
      _ ≤ 7 := by nlinarith
  have hQb : ‖Q.eval 1‖ ≤ mvpolyCoeffSumDef_30 Δ * 7 ^ (3 * (δ - 1) ^ 2) / r ^ 2 := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 r) Metric.isBounded_ball
      Q.differentiable.diffContOnCl (fun z hz => ?_) ?_
    · rw [frontier_ball _ hr0.ne'] at hz
      have hzr : ‖z‖ = r := by simpa using hz
      have h := hPz z hzr.le
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow, hzr] at h
      rw [le_div_iff₀ (by positivity)]
      linarith
    · rw [closure_ball _ hr0.ne']
      simpa using hr1
  have aux_sym_3753 : aux_sym_42 Δ G = Q.eval 1 := by
    have h := aux_sym_1515 1
    simp only [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
      sub_self, map_zero, zero_mul, sub_zero] at h
    exact h.symm
  rw [aux_sym_3753]
  refine hQb.trans (le_of_eq ?_)
  rw [h_step_19755, inv_pow, div_inv_eq_mul]
  ring

private lemma aux_lem_33159 {δ : ℕ} (hδ : 3 ≤ δ) : 3 * (3 * (δ - 1) ^ 2) + (3 * δ) ^ 5 ≤ (3 * δ) ^ 7 := by
  have h1 : (δ - 1) ^ 2 ≤ δ ^ 2 := Nat.pow_le_pow_left (Nat.sub_le δ 1) 2
  have h2 : (3 * δ) ^ 2 ≤ (3 * δ) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : 2 ≤ (3 * δ) ^ 2 := by nlinarith
  have h3 : 2 * (3 * δ) ^ 5 ≤ (3 * δ) ^ 7 :=
    calc 2 * (3 * δ) ^ 5 ≤ (3 * δ) ^ 2 * (3 * δ) ^ 5 := Nat.mul_le_mul_right _ h4
      _ = (3 * δ) ^ 7 := by ring
  have h5 : (3 * δ) ^ 2 = 9 * δ ^ 2 := by ring
  linarith

theorem aux_lem_8965 : auxDef_4948 := by
  intro h_step_36126 δ Δ hδ hΔ G x hG hc
  have hS : mvpolyCoeffSumDef_30 Δ ≤ 2 ^ (3 * δ) ^ 5 := by
    unfold mvpolyCoeffSumDef_30; exact_mod_cast hΔ.2.1
  have h1 : ‖aux_sym_42 Δ G‖ ≤ 2 ^ (3 * δ) ^ 5 := by
    have h := norm_le_of_mvpoly_complex_lem_7 hΔ.1 G hc
    rw [one_pow, mul_one] at h
    exact h.trans hS
  refine ⟨h1, fun hx h0 => ?_⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) Finset.univ_nonempty
  have hxk : ‖x k‖ = 1 := le_antisymm (hx ▸ norm_le_pi_norm x k)
    (hx ▸ (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hk j (Finset.mem_univ _))
  have hu : x k ≠ 0 := by
    intro h; rw [h, norm_zero] at hxk; exact zero_ne_one hxk
  set y := (x k)⁻¹ • x with h_step_11123
  have hyk : y k = 1 := by simp [y, hu]
  have hy : eval y G = 0 := by rw [eval_eq_lem_43 hG, h0, mul_zero]
  have hcomp : ∀ j, ‖aux_sym_5438 G y j‖ = ‖aux_sym_5438 G x j‖ := by
    intro j
    change ‖eval y (pderiv j G)‖ = ‖eval x (pderiv j G)‖
    rw [eval_eq_lem_43 hG.pderiv, norm_mul, norm_pow, norm_inv, hxk]
    simp
  have hnorm : ‖aux_sym_5438 G y‖ = ‖aux_sym_5438 G x‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => (hcomp j).le.trans (norm_le_pi_norm _ j))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => (hcomp j).ge.trans (norm_le_pi_norm _ j))
  have h_step_2030 : (7 : ℝ) ^ (3 * (δ - 1) ^ 2) * mvpolyCoeffSumDef_30 Δ ≤ 2 ^ (3 * δ) ^ 7 := by
    have h7 : (7 : ℝ) ^ (3 * (δ - 1) ^ 2) ≤ 2 ^ (3 * (3 * (δ - 1) ^ 2)) := by
      rw [pow_mul (2 : ℝ) 3]
      exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) (by norm_num : (7 : ℝ) ≤ 2 ^ 3) _
    calc (7 : ℝ) ^ (3 * (δ - 1) ^ 2) * mvpolyCoeffSumDef_30 Δ
        ≤ 2 ^ (3 * (3 * (δ - 1) ^ 2)) * 2 ^ (3 * δ) ^ 5 := mul_le_mul h7 hS (by
          exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      _ = 2 ^ (3 * (3 * (δ - 1) ^ 2) + (3 * δ) ^ 5) := by rw [pow_add]
      _ ≤ 2 ^ (3 * δ) ^ 7 := pow_le_pow_right₀ (by norm_num) (aux_lem_33159 hδ)
  rcases le_or_gt ‖aux_sym_5438 G x‖ 1 with hle | hgt
  · have h := norm_le_of_mvpoly_complex_lem_3 h_step_36126 hδ hΔ hG hc hyk hy (hnorm ▸ hle)
    rw [hnorm] at h
    exact h.trans (mul_le_mul_of_nonneg_right h_step_2030 (sq_nonneg _))
  · calc ‖aux_sym_42 Δ G‖ ≤ 2 ^ (3 * δ) ^ 5 := h1
      _ ≤ 2 ^ (3 * δ) ^ 7 := pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) (by norm_num))
      _ ≤ 2 ^ (3 * δ) ^ 7 * ‖aux_sym_5438 G x‖ ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)

end aux_sym_5167.aux_sym_7962.AuxNs1513
