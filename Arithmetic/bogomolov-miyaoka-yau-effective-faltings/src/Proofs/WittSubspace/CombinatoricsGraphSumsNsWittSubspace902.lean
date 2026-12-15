import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.CoreArithmetic.WittSubspaceLawsNs2Done
import Proofs.ArtinGalois.CombinatoricsGraphSumsNsArtinGaloisEqPart2

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2.CombinatoricsGraphSumsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial EffectiveForm
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

theorem witt_subspace_prop_lem_902 (hPL : WittSubspaceNs188) (prop_fld_480 : IsWittSubspaceExistsPred304) (hIM : IsNormAbsExistsPred16) (h_step_hyp_6276 : IsTendstoExistsPred6) (h_step_hyp_20446 : IsInfPlaceFinrankLogExistsPred)
    (h_step_hyp_18880 : IsLinIndepMatrixDetExistsPred) : IsLinIndepSubmoduleExistsPred2 := by
  obtain ⟨c₁, t₁, h_step_hyp_20446⟩ := h_step_hyp_20446
  obtain ⟨c₂, t₂, hIM⟩ := hIM
  refine ⟨fun p => p.2.2.2.1 * (p.2.1 + 1) * Real.log p.2.1.factorial + p.2.2.2.1 * Real.log (2 *
    max (c₂ (p.1, p.2.1, p.2.2.1, expDef_4 (p.2.2.2.2.val / (p.2.2.2.1 * max (c₁ p.1) 0 + 1)))) 1) + p.2.2.2.2.val, ?_,
    fun N₀ N w r ε hε hN hw => ?_⟩
  · have h : ArtinGaloisNs2378 fun p : ℕ × ℕ × ℕ × ℕ × ArtinGaloisNs2132 => expDef_4 (p.2.2.2.2.val / (p.2.2.2.1 * max (c₁ p.1) 0 + 1)) :=
      ArtinGaloisNs2378.core_arithmetic_eq_lem_22710 (by fun_prop) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)
    refine ArtinGaloisNs2378.polynomial_rings_eq_lem_6698 (ArtinGaloisNs2378.polynomial_rings_eq_lem_6698 (ArtinGaloisNs2378.polynomial_rings_eq_lem_2186 (by fun_prop) (ArtinGaloisNs2378.log_eq_lem_178 (by fun_prop)))
      (ArtinGaloisNs2378.polynomial_rings_eq_lem_2186 (by fun_prop) (ArtinGaloisNs2378.log_eq_lem_2 (ArtinGaloisNs2378.polynomial_rings_eq_lem_2186 (.const _) (ArtinGaloisNs2378.exp_eq_lem_86 (t₂.comp
        (ArtinGaloisNs2378.mvpoly_poly_eq_lem_28 (by fun_prop) (ArtinGaloisNs2378.mvpoly_poly_eq_lem_28 (by fun_prop) (ArtinGaloisNs2378.mvpoly_poly_eq_lem_28 (by fun_prop) h)))) (.const _)))
        (ArtinGaloisNs2378.core_arithmetic_eq_lem_22244 _ fun p => one_le_mul_of_one_le_of_one_le one_le_two (le_max_right _ _))))) (by fun_prop)
  obtain ⟨MatrixLinearNs2008, e₁, combinatoricsGraphDef_90⟩ := h_step_hyp_20446 N₀
  have h_step_hyp_18696 : 0 < (r : ℝ) * max MatrixLinearNs2008 0 + 1 := by positivity
  set δ : ℝ := ε / (r * max MatrixLinearNs2008 0 + 1) with h_step_hyp_59250
  have hδ : 0 < δ := div_pos hε h_step_hyp_18696
  have h_eq_hyp_1956 : (r : ℝ) * δ * MatrixLinearNs2008 ≤ ε := by
    have h1 : (r : ℝ) * max MatrixLinearNs2008 0 / (r * max MatrixLinearNs2008 0 + 1) ≤ 1 := by
      rw [div_le_one h_step_hyp_18696]; linarith
    have h2 : (r : ℝ) * δ * max MatrixLinearNs2008 0 = ε * ((r : ℝ) * max MatrixLinearNs2008 0 / (r * max MatrixLinearNs2008 0 + 1)) := by
      rw [h_step_hyp_59250]; ring
    have h3 : (r : ℝ) * δ * MatrixLinearNs2008 ≤ (r : ℝ) * δ * max MatrixLinearNs2008 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    nlinarith
  obtain ⟨MatrixLinearNs298, e₂, h_measurable_hyp_14⟩ := hIM N₀ N w δ hδ
  set A' : ℝ := max MatrixLinearNs298 1 with hA'
  have h_le_hyp_7546 : 1 ≤ A' := le_max_right _ _
  refine ⟨r * (N + 1) * Real.log N.factorial + r * Real.log (2 * A') + ε, by rw [hA', e₂, h_step_hyp_59250, e₁], ?_⟩
  clear e₁ e₂
  intro F K _ _ _ _ _ _ n C X s b f hP hli mvpoly_poly_submodule_exists_lem_6
  have hmem : ∀ j, f j ∈ X.R w 0 := fun j => mvpoly_poly_submodule_exists_lem_6 ▸ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨MatrixLinearSysNs, val_fld_588⟩ := h_step_hyp_18880 N₀ N w K X s b hP.branch hP.le hN hw r f hli hmem
  obtain ⟨ArtinGaloisNs2428, hZ2⟩ := h_step_hyp_6276 F K n C (Finset.univ.image f)
  refine ⟨MatrixLinearSysNs ∪ ArtinGaloisNs2428 ∪ Finset.univ.image b, ?_⟩
  intro E _ _ _ hFE IsConvexMeasureExistsPred82 T
  have hb : ∀ i, ArtinGaloisNs846 E (b i) := fun i => IsConvexMeasureExistsPred82 _ (by simp)
  choose b' hb' using hb
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  obtain ⟨h_step_hyp_34620, hγ⟩ := val_fld_588 E (fun a ha => IsConvexMeasureExistsPred82 a (by simp [ha]))
  choose h_det_ne_zero_hyp_26 h_le_hyp_8336 using hγ
  have log_height_finrank_le_lem_62 := hZ2 E (fun a ha => IsConvexMeasureExistsPred82 a (by simp [ha]))
  have hs : s ≤ N₀ := by have := hP.le; omega
  have hinj : Function.Injective b' := fun i j h => hP.branch.inj (by simp only [h])
  obtain ⟨rr, PolynomialRingsNs1248, h_step_hyp_38272, hsum⟩ := combinatoricsGraphDef_90 E s hs b' hinj
  have h_eq_hyp_7622 : 0 ≤ ht fun i => up (b' i) :=
    (hPL.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have h_le_hyp_10284 : ∀ v, 1 ≤ PolynomialRingsNs1248 v / rr v := fun v => by
    have h0 := (h_step_hyp_38272 v).2.1
    rw [le_div_iff₀ h0]; linarith [(h_step_hyp_38272 v).1]
  have hX1 : ∀ v, 1 ≤ A' * (PolynomialRingsNs1248 v / rr v) ^ δ := fun v => by
    have := Real.one_le_rpow (h_le_hyp_10284 v) hδ.le
    nlinarith
  set M : InfinitePlace E → ℕ := fun v => ⌈A' * (PolynomialRingsNs1248 v / rr v) ^ δ⌉₊ with h_step_hyp_22732
  have hM1 : ∀ v, A' * (PolynomialRingsNs1248 v / rr v) ^ δ ≤ M v := fun v => Nat.le_ceil _
  have hM2 : ∀ v, (M v : ℝ) ≤ 2 * A' * (PolynomialRingsNs1248 v / rr v) ^ δ := fun v => by
    have := Nat.ceil_lt_add_one (show 0 ≤ A' * (PolynomialRingsNs1248 v / rr v) ^ δ by linarith [hX1 v])
    have h' : (M v : ℝ) = (⌈A' * (PolynomialRingsNs1248 v / rr v) ^ δ⌉₊ : ℝ) := rfl
    linarith [hX1 v]
  have h_lt_hyp_2154 : ∀ v, (0 : ℝ) < M v := fun v => by linarith [hX1 v, hM1 v]
  have h_le_hyp_3986 : ∀ v, Real.log (M v) ≤ Real.log (2 * A') + δ * Real.log (PolynomialRingsNs1248 v / rr v) :=
    fun v => by
    have h1 := Real.log_le_log (h_lt_hyp_2154 v) (hM2 v)
    have hp : 0 < PolynomialRingsNs1248 v / rr v := by linarith [h_le_hyp_10284 v]
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp] at h1
    exact h1
  have h_step_hyp_33036 : ∀ (c : E) (g : Matrix (Fin r) (Fin r) E) i,
      ∑ j, up ((c • g) i j) • f j = up c • ∑ j, up (g i j) • f j := by
    intro c g i
    simp [Matrix.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]
  have h_mem_hyp_3958 : ∀ (g : Matrix (Fin r) (Fin r) E) i, ∑ j, up (g i j) • f j ∈ X.R w 0 :=
    fun g i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)
  have h_step_hyp_48540 : ∀ v : InfinitePlace E,
      v (h_det_ne_zero_hyp_26 v.1).det * IsWittSubspaceEqPred1374 (T.inf v) X (fun i => up (b' i)) N w f = 1 :=
    fun v => (h_le_hyp_8336 v.1 (T.inf v) (T.inf_eq v)).1
  have h_ne_hyp_262 : ∀ v : FinitePlace E,
      v (h_det_ne_zero_hyp_26 v.1).det * IsWittSubspaceEqPred1374 (T.fin v) X (fun i => up (b' i)) N w f = 1 :=
    fun v => (h_le_hyp_8336 v.1 (T.fin v) (T.mvpoly_poly_exists_lem_152 v)).1
  have h_eq_hyp_626 : ∀ (v : InfinitePlace E) (c : E) (g : Matrix (Fin r) (Fin r) E),
      v (c • g).det = v c ^ r * v g.det := by
    intro v c g; rw [Matrix.det_smul, Fintype.card_fin, map_mul, map_pow]
  have h_step_hyp_52292 : ∀ (v : FinitePlace E) (c : E) (g : Matrix (Fin r) (Fin r) E),
      v (c • g).det = v c ^ r * v g.det := by
    intro v c g; rw [Matrix.det_smul, Fintype.card_fin, map_mul, map_pow]
  have h_eq_hyp_2232 : ∀ v : InfinitePlace E, v (((M v : ℚ)⁻¹ : ℚ) : E) = (M v : ℝ)⁻¹ :=
    fun v => by
    rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀, ← v.norm_embedding_eq, map_natCast,
      Complex.norm_natCast]
  have h_le_hyp_9768 : ((N.factorial : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
  have h_finrank_le_hyp_114 : ∀ v : FinitePlace E, 0 < v ((N.factorial : ℕ) : E) := fun v =>
    FinitePlace.pos_iff.2 h_le_hyp_9768
  obtain ⟨hsupp, mvpoly_poly_tot_deg_le_lem_206⟩ := (hPL.plain E).2.2.2.2 N.factorial (Nat.factorial_ne_zero N)
  set q : InfinitePlace E → ℚ := fun v => ((M v : ℚ))⁻¹ with h_step_hyp_4582
  have polynomial_rings_eq_lem_1442 : ∀ v, ((q v : ℚ) : E) ≠ 0 := fun v => by
    have : (M v : ℚ) ≠ 0 := by exact_mod_cast (h_lt_hyp_2154 v).ne'
    exact Rat.cast_ne_zero.2 (inv_ne_zero this)
  refine ⟨fun v => ((q v : ℚ) : E) • h_det_ne_zero_hyp_26 v.1,
    fun v => (((N.factorial : ℕ) : E) ^ (N + 1)) • h_det_ne_zero_hyp_26 v.1,
    ⟨fun j => log_height_finrank_le_lem_62 (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j)), ⟨hli, mvpoly_poly_submodule_exists_lem_6⟩,
      ?_, ?_, ?_⟩, ?_⟩
  ·
    intro v
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_smul]
      refine mul_ne_zero (pow_ne_zero _ (polynomial_rings_eq_lem_1442 v)) fun h => ?_
      have := h_step_hyp_48540 v
      rw [h, map_zero, zero_mul] at this
      exact zero_ne_one this
    · intro i σ hσ
      rw [h_step_hyp_33036]
      have mvpoly_poly_ideal_exists_lem_42 : up ((q v : ℚ) : E) = ((q v : ℚ) : ArtinGaloisStruct462) := map_ratCast _ _
      rw [mvpoly_poly_ideal_exists_lem_42]
      set v' : AbsoluteValue ArtinGaloisStruct462 ℝ := (NormedField.toAbsoluteValue ℂ).comp σ.injective
        with h_step_hyp_32566
      have hv' : ∀ a, v' a = ‖σ a‖ := fun a => by
        rw [h_step_hyp_32566, AbsoluteValue.comp_apply, NormedField.toAbsoluteValue_apply]
      have h_step_hyp_42490 : ∀ a : E, v' (up a) = v.1 a := fun a => by rw [hv']; exact hσ a
      obtain ⟨_, h_step_hyp_29500⟩ := h_le_hyp_8336 v.1 v' h_step_hyp_42490
      have h_eq_hyp_9734 : (⇑v' : ArtinGaloisStruct462 → ℝ) = fun a => ‖σ a‖ := funext hv'
      rw [h_eq_hyp_9734] at h_step_hyp_29500
      refine h_measurable_hyp_14 K X s _ hP.branch hP.le hN hw σ (rr v) (PolynomialRingsNs1248 v) _ (h_mem_hyp_3958 _ i) (h_step_hyp_29500 i)
        ⟨(h_step_hyp_38272 v).2.1, fun i j hij => ?_⟩ (q v) ?_
      · show rr v ≤ ‖σ (up (b' i) - up (b' j))‖ ∧
          ‖σ (up (b' i) - up (b' j))‖ ≤ PolynomialRingsNs1248 v
        rw [← map_sub, hσ]; exact (h_step_hyp_38272 v).2.2 i j hij
      · have hqr : ((q v : ℚ) : ℝ) = (M v : ℝ)⁻¹ := by simp [h_step_hyp_4582]
        rw [hqr, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (h_lt_hyp_2154 v), mul_one]
        calc MatrixLinearNs298 * (PolynomialRingsNs1248 v / rr v) ^ δ ≤ A' * (PolynomialRingsNs1248 v / rr v) ^ δ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.rpow_nonneg (by linarith [h_le_hyp_10284 v]) _)
          _ ≤ M v := hM1 v
  ·
    intro v
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_smul]
      refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ h_le_hyp_9768)) fun h => ?_
      have := h_ne_hyp_262 v
      rw [h, map_zero, zero_mul] at this
      exact zero_ne_one this
    · intro i v' V h_step_hyp_42490 hV
      obtain ⟨_, h_step_hyp_29500⟩ := h_le_hyp_8336 v.1 v' h_step_hyp_42490
      have hna : IsNonarchimedean v' := WittSubspaceNs162.witt_subspace_exists_of_fin_place_lem_12 v' fun m => by
        have := h_step_hyp_42490 (m : E)
        rw [show up (m : E) = (m : ArtinGaloisStruct462) from map_natCast _ _] at this
        rw [this]
        exact WittSubspaceNs162.witt_subspace_le_of_fin_place_lem_70 v m
      obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ :=
        prop_fld_480 N₀ N w K X s _ hP.branch hP.le hN hw v' hna _ (h_mem_hyp_3958 _ i) (h_step_hyp_29500 i) V hV
      refine ⟨_, matrix_linear_eq_zero_lem_1390, X.x - algebraMap ArtinGaloisStruct462 K (up (b' i0)), ?_, ?_⟩
      · show C.WittSubspaceNs42 E _
        intro γ hγ
        rw [map_sub, WittSubspaceNs162.witt_subspace_prop_lem_1006 C hFE hP.rat γ hγ, C.mvpoly_poly_eq_lem_416, hγ]
      · have hD : X.D (X.x - algebraMap ArtinGaloisStruct462 K (up (b' i0))) = 1 := by
          rw [map_sub, X.hD, X.D.map_algebraMap, sub_zero]
        have hu : X.x - algebraMap ArtinGaloisStruct462 K (up (b' i0)) ≠ 0 := fun h => by
          rw [h, map_zero] at hD
          exact zero_ne_one hD
        have hc : algebraMap ArtinGaloisStruct462 K (up (((N.factorial : ℕ) : E) ^ (N + 1))) =
            ((N.factorial : ℕ) : K) ^ (N + 1) := by simp [up]
        beta_reduce
        rw [h_step_hyp_33036, hD, Algebra.smul_def, hc, div_pow, one_pow, mul_one_div, mul_div_assoc,
          div_self (pow_ne_zero _ hu), mul_one]
  ·
    refine (hsupp.union (h_step_hyp_34620 T)).subset fun v core_arithmetic_eq_lem_15176 => ?_
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    have h_eq_hyp_8490 : Real.log (v ((N.factorial : ℕ) : E)) = 0 := by
      by_contra coeff_ne_zero_of_val_lem; exact h1 coeff_ne_zero_of_val_lem
    have h2' : IsWittSubspaceEqPred1374 (T.fin v) X (fun i => up (b' i)) N w f = 1 := by simpa using h2
    have h_step_hyp_18510 := Real.eq_one_of_pos_of_log_eq_zero (h_finrank_le_hyp_114 v) h_eq_hyp_8490
    have h3 := h_ne_hyp_262 v
    rw [h2', mul_one] at h3
    apply core_arithmetic_eq_lem_15176
    show v ((((N.factorial : ℕ) : E) ^ (N + 1)) • h_det_ne_zero_hyp_26 v.1).det = 1
    rw [h_step_hyp_52292, map_pow, h_step_hyp_18510, h3]
    simp
  ·
    simp only [Ext.matrix_linear_eq_lem_60, WittSubspaceNs2.convex_measure_eq_lem_7024]
    have h_le_hyp_120 : ∀ v : InfinitePlace E, v ((q v : ℚ) : E) = (M v : ℝ)⁻¹ := fun v => by
      rw [h_step_hyp_4582]; exact h_eq_hyp_2232 v
    have hinf : ∀ v : InfinitePlace E,
        (v.mult : ℝ) * -Real.log (IsWittSubspaceEqPred1374 (T.inf v) X (fun i => up (b' i)) N w f)
          ≤ v.mult * Real.log (v ((((q v : ℚ) : E)) • h_det_ne_zero_hyp_26 v.1).det)
            + v.mult * r * (Real.log (2 * A') + δ * Real.log (PolynomialRingsNs1248 v / rr v)) := by
      intro v
      have core_arithmetic_exists_lem_828 : v (h_det_ne_zero_hyp_26 v.1).det ≠ 0 := left_ne_zero_of_mul_eq_one (h_step_hyp_48540 v)
      have polynomial_rings_eq_lem_774 : v ((q v : ℚ) : E) ^ r ≠ 0 := by
        rw [h_le_hyp_120]; exact pow_ne_zero _ (inv_ne_zero (h_lt_hyp_2154 v).ne')
      rw [WittSubspaceNs162.log_ne_zero_lem_24 _ _ (h_step_hyp_48540 v), h_eq_hyp_626, Real.log_mul polynomial_rings_eq_lem_774 core_arithmetic_exists_lem_828, Real.log_pow, h_le_hyp_120,
        Real.log_inv]
      have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left (h_le_hyp_3986 v) (mul_nonneg hm hr)]
    have hI := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
    rw [Finset.sum_add_distrib] at hI
    have hm : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    have matrix_linear_eq_lem_5150 : ∑ v : InfinitePlace E,
        (v.mult : ℝ) * r * (Real.log (2 * A') + δ * Real.log (PolynomialRingsNs1248 v / rr v))
        = r * Real.log (2 * A') * ∑ v : InfinitePlace E, (v.mult : ℝ)
          + r * δ * ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (PolynomialRingsNs1248 v / rr v) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have h_step_hyp_31584 : ∀ v : FinitePlace E,
        Real.log (v ((((N.factorial : ℕ) : E) ^ (N + 1)) • h_det_ne_zero_hyp_26 v.1).det)
          = -Real.log (IsWittSubspaceEqPred1374 (T.fin v) X (fun i => up (b' i)) N w f)
            + (r * (N + 1)) * Real.log (v ((N.factorial : ℕ) : E)) := by
      intro v
      have core_arithmetic_exists_lem_828 : v (h_det_ne_zero_hyp_26 v.1).det ≠ 0 := left_ne_zero_of_mul_eq_one (h_ne_hyp_262 v)
      rw [h_step_hyp_52292, map_pow, ← pow_mul, Real.log_mul (pow_ne_zero _ (h_finrank_le_hyp_114 v).ne') core_arithmetic_exists_lem_828,
        Real.log_pow, WittSubspaceNs162.log_ne_zero_lem_24 _ _ (h_ne_hyp_262 v)]
      push_cast; ring
    have ha : (Function.support fun v : FinitePlace E =>
        -Real.log (IsWittSubspaceEqPred1374 (T.fin v) X (fun i => up (b' i)) N w f)).Finite :=
      (h_step_hyp_34620 T).subset fun v core_arithmetic_eq_lem_15176 => by
        rw [Function.mem_support] at core_arithmetic_eq_lem_15176
        simp only [Set.mem_ofPred_eq]
        intro h
        exact core_arithmetic_eq_lem_15176 (by rw [h, Real.log_one, neg_zero])
    have hb2 : (Function.support fun v : FinitePlace E =>
        ((r : ℝ) * (N + 1)) * Real.log (v ((N.factorial : ℕ) : E))).Finite :=
      hsupp.subset fun v core_arithmetic_eq_lem_15176 => by
        rw [Function.mem_support] at core_arithmetic_eq_lem_15176 ⊢
        intro h
        exact core_arithmetic_eq_lem_15176 (by rw [h, mul_zero])
    have hF :
        ∑ᶠ v : FinitePlace E, Real.log (v ((((N.factorial : ℕ) : E) ^ (N + 1)) • h_det_ne_zero_hyp_26 v.1).det)
        = ∑ᶠ v : FinitePlace E, -Real.log (IsWittSubspaceEqPred1374 (T.fin v) X (fun i => up (b' i)) N w f)
          - (r * (N + 1)) * (finrank ℚ E * Real.log (N.factorial : ℕ)) := by
      rw [finsum_congr h_step_hyp_31584, finsum_add_distrib ha hb2, ← mul_finsum, mvpoly_poly_tot_deg_le_lem_206]
      ring
    have key : (r : ℝ) * δ * (finrank ℚ E * (MatrixLinearNs2008 * ((ht fun i => up (b' i)) + 1)))
        ≤ finrank ℚ E * (ε * ((ht fun i => up (b' i)) + 1)) := by
      have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
      have e1 : (r : ℝ) * δ * MatrixLinearNs2008 * ((ht fun i => up (b' i)) + 1)
          ≤ ε * ((ht fun i => up (b' i)) + 1) :=
        mul_le_mul_of_nonneg_right h_eq_hyp_1956 (by linarith)
      calc _ = (finrank ℚ E : ℝ) * ((r : ℝ) * δ * MatrixLinearNs2008 * ((ht fun i => up (b' i)) + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 hd
    have hsum' := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ r * δ by positivity)
    rw [matrix_linear_eq_lem_5150, hm] at hI
    linarith [hI, hF, key, hsum']

end Arithmetic2.Parshin.WittSubspaceLawsNs2.CombinatoricsGraphSumsNs2

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.WittSubspaceLawsNs2

theorem witt_subspace_eq_lem_2922 : IsWittSubspaceEqPred1220 := fun g m =>
  CombinatoricsGraphSumsNs2.witt_subspace_prop_lem_902 g.place (ArtinGaloisNs2046 g.val g.val_fld_4332 (ArtinGaloisNs1892 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.val g.val_fld_4736.eq artin_galois_eq_lem_1092)) m ArtinGaloisNs1560
    (CombinatoricsGraphSumsNs2.artin_galois_eq_lem_2320 g.place) (ArtinGaloisNs550 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.val_fld_4736.eq (MatrixLinearOrdNs g.polynomial_rings_mem_of_has_deriv_deriv_lem g.val) artin_galois_eq_lem_2956)

end Arithmetic2.EffectiveForm
