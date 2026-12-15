module
public import Mathlib

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Filter Topology Metric

variable {ι X : Type*} [Fintype ι]

def IsMvpolyPolyDerivEventuallyPred (w : X → ι → ℂ) (y : X → ℂ) (w₀ : ι → ℂ) : Set ℂ := {v | ∃ x, w x = w₀ ∧ y x = v}

omit [Fintype ι] in
theorem mvpoly_poly_eq_zero_lem_16 (P : Polynomial (MvPolynomial ι ℂ)) (w₀ : ι → ℂ) (v : ℂ)
    (core_arithmetic_eq_lem_15176 : (P.map (MvPolynomial.eval w₀)).derivative.eval v ≠ 0) :
    ∀ᶠ q : (ι → ℂ) × ℂ × ℂ in 𝓝 (w₀, v, v), (P.map (MvPolynomial.eval q.1)).eval q.2.1 = 0 →
      (P.map (MvPolynomial.eval q.1)).eval q.2.2 = 0 → q.2.1 = q.2.2 := by
  set n := P.natDegree + 1 with hn
  have IsPolyCoeffNatDegLePred6 : ∀ a : ι → ℂ, (P.map (MvPolynomial.eval a)).natDegree < n :=
    fun a => lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)
  let R : (ι → ℂ) × ℂ × ℂ → ℂ := fun q => ∑ j ∈ Finset.range n,
    MvPolynomial.eval q.1 (P.coeff j) * ∑ k ∈ Finset.range j, q.2.1 ^ k * q.2.2 ^ (j - 1 - k)
  have hR : Continuous R :=
    continuous_finsetSum _ fun j _ => ((MvPolynomial.continuous_eval _).comp continuous_fst).mul
      (continuous_finsetSum _ fun k _ => by fun_prop)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (a : ι → ℂ) (t : ℂ), (P.map (MvPolynomial.eval a)).eval t =
      ∑ j ∈ Finset.range n, MvPolynomial.eval a (P.coeff j) * t ^ j := by
    intro a t
    rw [Polynomial.eval_eq_sum_range' (IsPolyCoeffNatDegLePred6 a)]
    simp [Polynomial.coeff_map]
  have h_step_hyp_14068 : R (w₀, v, v) ≠ 0 := by
    convert core_arithmetic_eq_lem_15176 using 1
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) n (IsPolyCoeffNatDegLePred6 w₀)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, mul_assoc]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => v ^ (j - 1)) fun k hk => by
      rw [← pow_add]
      congr 1
      have := Finset.mem_range.1 hk
      omega]
    simp
  have hsub : ∀ q : (ι → ℂ) × ℂ × ℂ, (P.map (MvPolynomial.eval q.1)).eval q.2.1 -
      (P.map (MvPolynomial.eval q.1)).eval q.2.2 = R q * (q.2.1 - q.2.2) := by
    intro q
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, geom_sum₂_mul, mul_sub]
  filter_upwards [hR.continuousAt.eventually_ne h_step_hyp_14068] with q hq h1 h2
  have h := hsub q
  rw [h1, h2, sub_self] at h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left hq)

theorem card_norm_le_lem_40 (s : Finset ℂ) (j : ℕ) {B : ℝ} (h : ∀ v ∈ s, ‖v‖ ≤ B) :
    ‖s.val.esymm j‖ ≤ s.card.choose j * B ^ j := by
  have he := Finset.esymm_map_val id s j
  rw [Multiset.map_id] at he
  rw [he]
  calc ‖∑ t ∈ s.powersetCard j, ∏ i ∈ t, id i‖ ≤ ∑ t ∈ s.powersetCard j, ‖∏ i ∈ t, id i‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ s.powersetCard j, B ^ j := Finset.sum_le_sum fun t ht => by
        have ht' := Finset.mem_powersetCard.1 ht
        rw [norm_prod, ← ht'.2, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => h i (ht'.1 hi)
    _ = s.card.choose j * B ^ j := by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_18 (w : X → ι → ℂ) (y : X → ℂ) (w₀ : ι → ℂ)
    (P : Polynomial (MvPolynomial ι ℂ)) (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ x, (P.map (MvPolynomial.eval (w x))).eval (y x) = 0)
    (hfin : (IsMvpolyPolyDerivEventuallyPred w y w₀).Finite)
    (diff_deriv_eq_lem_12 : ∀ x, w x = w₀ → (P.map (MvPolynomial.eval w₀)).derivative.eval (y x) ≠ 0)
    (hloc : ∀ x, w x = w₀ → ∃ r > 0, ∃ β : (ι → ℂ) → ℂ, DifferentiableOn ℂ β (ball w₀ r) ∧
      β w₀ = y x ∧ ∀ u ∈ ball w₀ r, ∃ x', w x' = u ∧ y x' = β u)
    (h_step_hyp_2004 : ∀ s : ℕ → X, Tendsto (fun k => w (s k)) atTop (𝓝 w₀) →
      ∃ x₀, w x₀ = w₀ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => y (s (φ k))) atTop (𝓝 (y x₀))) :
    ∃ (S : Finset ℂ) (β : ℂ → (ι → ℂ) → ℂ), (S : Set ℂ) = IsMvpolyPolyDerivEventuallyPred w y w₀ ∧
      (∀ v ∈ S, DifferentiableAt ℂ (β v) w₀) ∧ ∀ᶠ w₁ in 𝓝 w₀,
        IsMvpolyPolyDerivEventuallyPred w y w₁ = ↑(S.image fun v => β v w₁) ∧ Set.InjOn (fun v => β v w₁) S := by
  classical
  set S := hfin.toFinset with hS
  have h_mem_hyp_4116 : (S : Set ℂ) = IsMvpolyPolyDerivEventuallyPred w y w₀ := hfin.coe_toFinset
  have h_step_hyp_47926 : ∀ v ∈ S, ∃ r : ℝ, ∃ β : (ι → ℂ) → ℂ, 0 < r ∧ DifferentiableOn ℂ β (ball w₀ r) ∧ β w₀ = v ∧
      (∀ u ∈ ball w₀ r, ∃ x', w x' = u ∧ y x' = β u) ∧
      (P.map (MvPolynomial.eval w₀)).derivative.eval v ≠ 0 := by
    intro v core_arithmetic_eq_lem_15176
    rw [hfin.mem_toFinset] at core_arithmetic_eq_lem_15176
    obtain ⟨x, hx, rfl⟩ := core_arithmetic_eq_lem_15176
    obtain ⟨r, hr, β, hβ, h_step_hyp_41848, h_mem_hyp_2256⟩ := hloc x hx
    exact ⟨r, β, hr, hβ, h_step_hyp_41848, h_mem_hyp_2256, diff_deriv_eq_lem_12 x hx⟩
  choose! r β hr h_eq_hyp_6626 h_ne_zero_hyp_1696 h_mem_hyp_2256 hd using h_step_hyp_47926
  have h_diff_mem_hyp : ∀ v ∈ S, DifferentiableAt ℂ (β v) w₀ := fun v core_arithmetic_eq_lem_15176 =>
    (h_eq_hyp_6626 v core_arithmetic_eq_lem_15176).differentiableAt (ball_mem_nhds w₀ (hr v core_arithmetic_eq_lem_15176))
  have huniq : ∀ v ∈ S, ∃ η > 0, ∀ (a : ι → ℂ) (t t' : ℂ), dist a w₀ < η → dist t v < η → dist t' v < η →
      (P.map (MvPolynomial.eval a)).eval t = 0 → (P.map (MvPolynomial.eval a)).eval t' = 0 → t = t' := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (mvpoly_poly_eq_zero_lem_16 P w₀ v (hd v core_arithmetic_eq_lem_15176))
    refine ⟨η, hη, fun a t t' ha ht ht' h1 h2 => h (y := (a, t, t')) ?_ h1 h2⟩
    simp only [Prod.dist_eq, max_lt_iff]
    exact ⟨ha, ht, ht'⟩
  choose! η hη h_mem_hyp_272 using huniq
  have hsep : ∀ v ∈ S, ∀ v' ∈ S, ∀ᶠ ε in 𝓝 (0 : ℝ), v ≠ v' → 2 * ε < dist v v' := by
    intro v _ v' _
    by_cases h_eq_hyp_9068 : v = v'
    · exact Eventually.of_forall fun _ h => absurd h_eq_hyp_9068 h
    · have ht : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 0) :=
        (by fun_prop : Continuous fun ε : ℝ => 2 * ε).tendsto' 0 0 (by simp)
      exact (ht.eventually (gt_mem_nhds (dist_pos.2 h_eq_hyp_9068))).mono fun _ h _ => h
  obtain ⟨ε, hε, h_step_hyp_42486, h_le_hyp_10680⟩ : ∃ ε : ℝ, 0 < ε ∧ (∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → 2 * ε < dist v v') ∧
      ∀ v ∈ S, ε < η v := by
    have core_arithmetic_eq_lem_7230 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ (∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → 2 * ε < dist v v') ∧
        ∀ v ∈ S, ε < η v := by
      refine eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ?_)
      exact ((eventually_all_finset S).2 fun v core_arithmetic_eq_lem_15176 => (eventually_all_finset S).2 fun v' hv' =>
        hsep v core_arithmetic_eq_lem_15176 v' hv').and ((eventually_all_finset S).2 fun v core_arithmetic_eq_lem_15176 => gt_mem_nhds (hη v core_arithmetic_eq_lem_15176))
    exact core_arithmetic_eq_lem_7230.exists
  have h_step_hyp_47996 : ∃ ρ > 0, ∀ x, dist (w x) w₀ < ρ → ∃ v ∈ S, dist (y x) v < ε := by
    by_contra! hcon
    choose s hs1 det_eq_lem_132 using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
    have ht : Tendsto (fun k => w (s k)) atTop (𝓝 w₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hs1 k).le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨x₀, hx₀, φ, -, hy⟩ := h_step_hyp_2004 s ht
    have hmem : y x₀ ∈ S := by
      rw [hfin.mem_toFinset]
      exact ⟨x₀, hx₀, rfl⟩
    obtain ⟨k, hk⟩ := (hy.eventually (ball_mem_nhds (y x₀) hε)).exists
    exact absurd (det_eq_lem_132 (φ k) (y x₀) hmem) (not_le.2 (mem_ball.1 hk))
  obtain ⟨ρ, hρ, h_mem_hyp_240⟩ := h_step_hyp_47996
  have hball : ∀ δ > 0, ∀ᶠ w₁ in 𝓝 w₀, dist w₁ w₀ < δ := fun δ hδ =>
    Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun _ h => h⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w₁ in 𝓝 w₀, dist w₁ w₀ < ρ ∧
      ∀ v ∈ S, dist w₁ w₀ < r v ∧ dist w₁ w₀ < η v ∧ dist (β v w₁) v < ε := by
    refine (hball ρ hρ).and ((eventually_all_finset S).2 fun v core_arithmetic_eq_lem_15176 => ?_)
    refine (hball _ (hr v core_arithmetic_eq_lem_15176)).and ((hball _ (hη v core_arithmetic_eq_lem_15176)).and ?_)
    have hc := ((h_diff_mem_hyp v core_arithmetic_eq_lem_15176).continuousAt.eventually (ball_mem_nhds (β v w₀) hε))
    exact hc.mono fun w₁ h => by rwa [h_ne_zero_hyp_1696 v core_arithmetic_eq_lem_15176] at h
  refine ⟨S, β, h_mem_hyp_4116, h_diff_mem_hyp, matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun w₁ ⟨h1, h2⟩ => ?_⟩
  have hinj : Set.InjOn (fun v => β v w₁) S := by
    intro v core_arithmetic_eq_lem_15176 v' hv' heq
    by_contra coeff_ne_zero_of_val_lem
    have hs := h_step_hyp_42486 v core_arithmetic_eq_lem_15176 v' hv' coeff_ne_zero_of_val_lem
    have a1 := (h2 v core_arithmetic_eq_lem_15176).2.2
    have a2 := (h2 v' hv').2.2
    have h_eq_hyp_6180 : dist v v' ≤ dist (β v w₁) v + dist (β v' w₁) v' := by
      calc dist v v' ≤ dist v (β v w₁) + dist (β v w₁) v' := dist_triangle _ _ _
        _ = dist (β v w₁) v + dist (β v' w₁) v' := by
          simp only at heq
          rw [heq, dist_comm v]
    linarith
  refine ⟨Set.ext fun u => ⟨?_, ?_⟩, hinj⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_42908⟩ := h_mem_hyp_240 x (by rwa [hx])
    obtain ⟨x', hx', hy'⟩ := h_mem_hyp_2256 v core_arithmetic_eq_lem_15176 w₁ (h2 v core_arithmetic_eq_lem_15176).1
    have h1 : (P.map (MvPolynomial.eval w₁)).eval (y x) = 0 := by rw [← hx]; exact witt_subspace_prop_of_mvpoly_poly_lem_138 x
    have h2' : (P.map (MvPolynomial.eval w₁)).eval (β v w₁) = 0 := by rw [← hy', ← hx']; exact witt_subspace_prop_of_mvpoly_poly_lem_138 x'
    have := h_mem_hyp_272 v core_arithmetic_eq_lem_15176 w₁ (y x) (β v w₁) (h2 v core_arithmetic_eq_lem_15176).2.1 (h_step_hyp_42908.trans (h_le_hyp_10680 v core_arithmetic_eq_lem_15176))
      ((h2 v core_arithmetic_eq_lem_15176).2.2.trans (h_le_hyp_10680 v core_arithmetic_eq_lem_15176)) h1 h2'
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨v, core_arithmetic_eq_lem_15176, this.symm⟩
  · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    rintro ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    exact h_mem_hyp_2256 v core_arithmetic_eq_lem_15176 w₁ (h2 v core_arithmetic_eq_lem_15176).1

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_92 (w : X → ι → ℂ) (y : X → ℂ) {U : Set (ι → ℂ)} (hUo : IsOpen U)
    (hUc : IsPreconnected U) (h_ideal_norm_ideal_hyp_2 : U.Nonempty) (P : Polynomial (MvPolynomial ι ℂ))
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ x, (P.map (MvPolynomial.eval (w x))).eval (y x) = 0)
    (hP : ∀ w₀ ∈ U, P.map (MvPolynomial.eval w₀) ≠ 0)
    (diff_deriv_eq_lem_12 : ∀ x, w x ∈ U → (P.map (MvPolynomial.eval (w x))).derivative.eval (y x) ≠ 0)
    (hloc : ∀ x, w x ∈ U → ∃ r > 0, ∃ β : (ι → ℂ) → ℂ, DifferentiableOn ℂ β (ball (w x) r) ∧
      β (w x) = y x ∧ ∀ u ∈ ball (w x) r, ∃ x', w x' = u ∧ y x' = β u)
    (h_step_hyp_2004 : ∀ w₀ ∈ U, ∀ s : ℕ → X, Tendsto (fun k => w (s k)) atTop (𝓝 w₀) →
      ∃ x₀, w x₀ = w₀ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => y (s (φ k))) atTop (𝓝 (y x₀))) :
    ∃ K : ℕ, (∀ w₀ ∈ U, ∃ hf : (IsMvpolyPolyDerivEventuallyPred w y w₀).Finite, hf.toFinset.card = K) ∧
      ∀ (j : ℕ) (F : (ι → ℂ) → ℂ), (∀ w₁ ∈ U, ∀ hf : (IsMvpolyPolyDerivEventuallyPred w y w₁).Finite,
        F w₁ = hf.toFinset.val.esymm j) → DifferentiableOn ℂ F U := by
  classical
  have hfin : ∀ w₀ ∈ U, (IsMvpolyPolyDerivEventuallyPred w y w₀).Finite := fun w₀ hw₀ =>
    (Polynomial.finite_setOfPred_isRoot (hP w₀ hw₀)).subset fun v ⟨x, hx, core_arithmetic_eq_lem_15176⟩ => by
      subst hx core_arithmetic_eq_lem_15176
      exact witt_subspace_prop_of_mvpoly_poly_lem_138 x
  have hl : ∀ w₀ ∈ U, ∃ (S : Finset ℂ) (β : ℂ → (ι → ℂ) → ℂ), (S : Set ℂ) = IsMvpolyPolyDerivEventuallyPred w y w₀ ∧
      (∀ v ∈ S, DifferentiableAt ℂ (β v) w₀) ∧ ∀ᶠ w₁ in 𝓝 w₀,
        IsMvpolyPolyDerivEventuallyPred w y w₁ = ↑(S.image fun v => β v w₁) ∧ Set.InjOn (fun v => β v w₁) S :=
    fun w₀ hw₀ => combinatorics_graph_prop_of_mvpoly_poly_lem_18 w y w₀ P witt_subspace_prop_of_mvpoly_poly_lem_138 (hfin w₀ hw₀)
      (fun x hx => by subst hx; exact diff_deriv_eq_lem_12 x hw₀) (fun x hx => by subst hx; exact hloc x hw₀) (h_step_hyp_2004 w₀ hw₀)
  have hcard : ∀ w₀ ∈ U, ∀ᶠ w₁ in 𝓝 w₀, (IsMvpolyPolyDerivEventuallyPred w y w₁).ncard = (IsMvpolyPolyDerivEventuallyPred w y w₀).ncard := by
    intro w₀ hw₀
    obtain ⟨S, β, hS, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hl w₀ hw₀
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with w₁ h
    rw [h.1, ← hS, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_image_of_injOn h.2]
  obtain ⟨w', hw'⟩ := h_ideal_norm_ideal_hyp_2
  refine ⟨(IsMvpolyPolyDerivEventuallyPred w y w').ncard, fun w₀ hw₀ => ⟨hfin w₀ hw₀, ?_⟩, fun j F hF => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ (hfin w₀ hw₀)]
    exact hUc.constant (f := fun a => (IsMvpolyPolyDerivEventuallyPred w y a).ncard)
      (fun a ha => (continuousAt_const.congr ((hcard a ha).mono fun _ h => h.symm)).continuousWithinAt) hw₀ hw'
  · intro w₀ hw₀
    obtain ⟨S, β, -, hβ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hl w₀ hw₀
    have mvpoly_poly_tot_deg_le_lem_206 : ∀ t : Finset ℂ, t ⊆ S → DifferentiableAt ℂ (fun w₁ => ∏ v ∈ t, β v w₁) w₀ := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | insert a t ha ih =>
        intro hsub
        simp only [Finset.prod_insert ha]
        exact (hβ a (hsub (Finset.mem_insert_self a t))).mul (ih ((Finset.subset_insert a t).trans hsub))
    have hG : DifferentiableAt ℂ (fun w₁ => ∑ t ∈ S.powersetCard j, ∏ v ∈ t, β v w₁) w₀ :=
      DifferentiableAt.fun_sum fun t ht => mvpoly_poly_tot_deg_le_lem_206 t (Finset.mem_powersetCard.1 ht).1
    refine (hG.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, hUo.mem_nhds hw₀] with w₁ h hw₁
    rw [hF w₁ hw₁ (hfin w₁ hw₁)]
    have ht : (hfin w₁ hw₁).toFinset = S.image fun v => β v w₁ := by
      ext u
      rw [Set.Finite.mem_toFinset, h.1, Finset.mem_coe]
    rw [ht, Finset.image_val_of_injOn h.2, Finset.esymm_map_val]

end Arithmetic2.AbelianHeights
