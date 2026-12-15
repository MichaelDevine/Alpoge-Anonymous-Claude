import Proofs.CoreArithmetic.SchemesCurvesNs12CoreArithmeticStruct526

noncomputable section

namespace Arithmetic2.SmoothCurve.SchemesCurvesNs12
open AbelianHeightsStateNs

namespace MatrixLinearDefsNs
open NumberField Module Height

theorem inf_place_log_height_le_of_sum_lem_2 {E : Type} [Field E] [NumberField E] (g : E) :
    ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (v g)⁻¹) ≤ logHeight₁ g := by
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq]
  refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
    (finsum_nonneg fun _ => Real.posLog_nonneg)
  rw [map_inv₀, Real.posLog_eq_log_max_one (x := (v g)⁻¹) (inv_nonneg.2 (v.1.nonneg g))]

theorem log_sum_prod_mem_lem_4 {ι : Type} (Z : Finset ι) (x : ι → ℝ) (c δ : ℝ) (hc : 1 ≤ c) :
    Real.log (2 * (c * ∏ z ∈ Z, (max 1 (x z)⁻¹) ^ δ)) =
      Real.log 2 + Real.log c + δ * ∑ z ∈ Z, Real.log (max 1 (x z)⁻¹) := by
  have hp : ∀ z ∈ Z, (max 1 (x z)⁻¹) ^ δ ≠ 0 := fun z _ =>
    (Real.rpow_pos_of_pos (lt_max_of_lt_left one_pos) δ).ne'
  rw [Real.log_mul two_ne_zero (mul_ne_zero (by linarith) (Finset.prod_ne_zero_iff.2 hp)),
    Real.log_mul (by linarith) (Finset.prod_ne_zero_iff.2 hp), Real.log_prod hp, Finset.mul_sum]
  simp only [Real.log_rpow (lt_max_of_lt_left one_pos)]
  ring

theorem schemes_curves_eq_lem_836 {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) (a : K)
    (ω : Ω[K⁄F]) : power_2 F m (a • ω) = a ^ m • power_2 F m ω := by
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => Ω[K⁄F])).map_smul_univ
    (fun _ => a) (fun _ => ω)
  simpa [Finset.prod_const, power_2] using h

theorem artin_galois_eq_zero_lem_488 {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) :
    power_2 F (m + 1) (0 : Ω[K⁄F]) = 0 :=
  (PiTensorProduct.tprod K (s := fun _ : Fin (m + 1) => Ω[K⁄F])).map_coord_zero 0 rfl

theorem sumDef_378 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (v : AbsoluteValue F ℝ) (m M N : ℕ)
    (τ s : K) (H : ℝ) (hW : ∀ W : ValuationSubring K, (∀ a, algebraMap F K a ∈ W ↔ v a ≤ 1) →
      ∃ z : K × K × F, IsCardLePred18 τ M H z ∧ IsSchemesCurvesMemPred20 {x | (N : K) * x ∈ W} m s z) :
    IsLogarithmic (((N : K) * s) • power_2 F m (KaehlerDifferential.D F K τ)) v := by
  intro W core_arithmetic_eq_lem_15176
  obtain ⟨⟨u, d, g⟩, ⟨hD, hd, -⟩, hf⟩ := hW W core_arithmetic_eq_lem_15176
  simp only at hD hd
  refine ⟨(N : K) * (s * (u / d) ^ m), hf.elim (·.2.1) (·.2.1), u, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have h0 : KaehlerDifferential.D F K τ = 0 := by
      rw [map_zero, eq_comm, smul_eq_zero] at hD
      exact hD.resolve_left hd
    rcases m with _ | m
    · simp [h0]
    · simp [h0, artin_galois_eq_zero_lem_488]
  · rw [hD, smul_smul, schemes_curves_eq_lem_836, smul_smul, mul_assoc (N : K), mul_assoc s,
      ← mul_pow, show u / d * (u⁻¹ * d) = 1 by field_simp, one_pow, mul_one]

theorem ideal_exists_of_prime_lem : IsCoreArithmeticEqPred1748 := by
  intro G mass IsLogPrimeEqPred m k M N hm
  have gauge := G.val_fld_5766
  have compare := G.val_fld_5156
  have param := G.val_fld_1612
  have scale := G.val_exists_lem_98
  have hδ : (0 : ℝ) < 1 := one_pos
  obtain ⟨δ', h_step_hyp_61952⟩ : ∃ δ' : ℝ, δ' = 1 / (k * m * M + 1) := ⟨_, rfl⟩
  have artin_galois_eq_lem_8704 : (0 : ℝ) ≤ k * m * M := by positivity
  have prop_fld_1140 : 0 < δ' := h_step_hyp_61952 ▸ div_pos hδ (by linarith)
  have h_le_hyp_6022 : (k * m * M : ℝ) * δ' ≤ 1 := by
    rw [h_step_hyp_61952, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨c₀, hc₀, h_sum_hyp_258⟩ := mass m M N δ' hm prop_fld_1140
  refine ⟨k * m * (Real.log 2 + Real.log c₀) + (k + 2) * Real.log ((N : ℕ) : ℝ), ?_⟩
  intro E _ _ C x T n n' a b H h ha hb h_step_hyp_33396 hcan
  obtain ⟨τ, l, Y, Z, R, hτ, hl, hY, h_step_hyp_32108, IsConvexMeasureExistsPred82, hZc, hR, h_step_hyp_3308, h_eq_hyp_5914⟩ := h_step_hyp_33396
  have hH : 0 ≤ H := (Finset.sum_nonneg fun x _ => zero_le_logHeight₁ x).trans h_step_hyp_3308
  have h_mem_hyp_2840 : IsFunctionField E C.field := (G.words' E C).1
  have matrix_linear_mem_lem_1702 : Transcendental E τ := (param E C x τ hτ).1
  choose y h_eq_hyp_3080 h_step_hyp_59288 h_step_hyp_18754 using fun v : InfinitePlace E =>
    h_eq_hyp_5914 (fun N' => {e : E | ‖v.embedding e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge E).2.1 v.embedding)
  choose y' h_mem_hyp_1570 h_step_hyp_17170 h_step_hyp_31390 using fun v : FinitePlace E =>
    h_eq_hyp_5914 (fun N' => {e : E | v (((N' : ℕ) : E) * e) ≤ 1}) ((gauge E).2.2 v)
  choose ρ hρ h_step_hyp_59288 using h_step_hyp_59288
  choose ρ' h_le_hyp_10960 h_step_hyp_17170 using h_step_hyp_17170
  obtain ⟨A, hA⟩ : ∃ A : InfinitePlace E → ℝ, ∀ v, A v = c₀ * ∏ z ∈ Z, (max 1 (v z.2.2)⁻¹) ^ δ' :=
    ⟨_, fun _ => rfl⟩
  have hA1 : ∀ v, 1 ≤ A v := fun v => by
    rw [hA]
    exact one_le_mul_of_one_le_of_one_le hc₀
      (Finset.one_le_prod₀ fun z _ => Real.one_le_rpow (le_max_left _ _) prop_fld_1140.le)
  have hfin : (Set.range fun v : FinitePlace E => (y' v).2).Finite :=
    (hY.image Prod.snd).subset (Set.range_subset_iff.2 fun v => ⟨y' v, h_mem_hyp_1570 v, rfl⟩)
  have h_step_hyp_59508 : ∀ v : InfinitePlace E, ∀ σ, InfinitePlace.mk σ = v →
      IsNormSumIntegralEqPred σ m (y v).1 τ ≤ ENNReal.ofReal (A v) := by
    intro v σ hσ
    have key := h_sum_hyp_258 E C.field h_mem_hyp_2840 σ τ (y v).1 H Z matrix_linear_mem_lem_1702 IsConvexMeasureExistsPred82 hZc fun χ =>
      h_step_hyp_18754 v (fun N' => {e | ‖χ.1 e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge C.field).2.1 χ.1) fun M' e he => by
        have matrix_linear_eq_zero_lem_1192 : ‖v.embedding e‖ ≤ ((M' : ℕ) : ℝ) := he
        show ‖χ.1 (algebraMap E C.field e)‖ ≤ ((M' : ℕ) : ℝ)
        rw [← RingHom.comp_apply, χ.2, ← InfinitePlace.apply, hσ, ← InfinitePlace.norm_embedding_eq]
        exact matrix_linear_eq_zero_lem_1192
    subst hσ
    rw [hA]
    simpa only [InfinitePlace.apply] using key
  have mvpoly_poly_supp_mem_lem_114 := scale E C x T m N h τ (fun v => (y v).1) (fun v => (y v).2) (fun v => (y' v).1)
    (fun v => (y' v).2) A hm N.pos hcan hτ hfin (fun v => ⟨h_step_hyp_32108 _ (h_eq_hyp_3080 v), hA1 v, h_step_hyp_59508 v⟩)
    fun v => ⟨h_step_hyp_32108 _ (h_mem_hyp_1570 v), sumDef_378 v.1 m M N τ (y' v).1 H fun W hW => by
      obtain ⟨z, hz, hfz⟩ := h_step_hyp_31390 v (fun M' => {e | ((M' : ℕ) : C.field) * e ∈ W})
        ((gauge C.field).1 W) fun M' e he => by
          have := (hW (((M' : ℕ) : E) * e)).2 he
          show ((M' : ℕ) : C.field) * algebraMap E C.field e ∈ W
          simpa only [map_mul, map_natCast] using this
      exact ⟨z, hZc z hz, hfz⟩⟩
  have hcmp := compare E n n' m k N a b l (fun v => (y v).2 / ρ v) (fun v => (y' v).2 / ρ' v) hm N.pos ha hb hl
    ((hfin.image2 (· / ·) R.finite_toSet).subset (Set.range_subset_iff.2 fun v => ⟨_, ⟨v, rfl⟩, _, h_le_hyp_10960 v, rfl⟩))
    (fun v => ⟨div_ne_zero (h_step_hyp_32108 _ (h_eq_hyp_3080 v)).2.2 (ne_of_mem_of_not_mem (hρ v) hR), by
      obtain ⟨j, hj⟩ := h_step_hyp_59288 v
      exact ⟨j, fun i => by
        obtain ⟨g, hg, e⟩ := hj i
        exact ⟨g, by rw [← InfinitePlace.norm_embedding_eq]; exact hg, e⟩⟩⟩)
    fun v => ⟨div_ne_zero (h_step_hyp_32108 _ (h_mem_hyp_1570 v)).2.2 (ne_of_mem_of_not_mem (h_le_hyp_10960 v) hR), h_step_hyp_17170 v⟩
  have s0 := mul_le_mul_of_nonneg_left ((IsLogPrimeEqPred E R _ ρ _ ρ' hR (fun v => ⟨(h_step_hyp_32108 _ (h_eq_hyp_3080 v)).2.2, hρ v⟩)
    (fun v => ⟨(h_step_hyp_32108 _ (h_mem_hyp_1570 v)).2.2, h_le_hyp_10960 v⟩) hfin).trans (add_le_add le_rfl h_step_hyp_3308)) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hT : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (2 * A v) ≤
      finrank ℚ E * (Real.log 2 + Real.log c₀) + δ' * (M * H) := by
    have e1 : ∀ v : InfinitePlace E, (v.mult : ℝ) * Real.log (2 * A v) = v.mult *
        (Real.log 2 + Real.log c₀) + δ' * ∑ z ∈ Z, v.mult * Real.log (max 1 (v z.2.2)⁻¹) := by
      intro v
      rw [hA, log_sum_prod_mem_lem_4 Z (fun z => v z.2.2) c₀ δ' hc₀, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_add_distrib, ← Finset.sum_mul, polynomial_rings_eq_of_mvpoly_poly_lem_560,
      ← Finset.mul_sum, Finset.sum_comm]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ prop_fld_1140.le)
    calc ∑ z ∈ Z, ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (v z.2.2)⁻¹)
        ≤ ∑ _z ∈ Z, H := Finset.sum_le_sum fun z hz => (inf_place_log_height_le_of_sum_lem_2 z.2.2).trans (hZc z hz).2.2.2.2
      _ = Z.card * H := by simp
      _ ≤ M * H := by gcongr
  have s1 := mul_le_mul_of_nonneg_left mvpoly_poly_supp_mem_lem_114 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have s2 := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ k * m)
  have witt_subspace_eq_lem_2272 := mul_le_mul_of_nonneg_right h_le_hyp_6022 hH
  linarith

end MatrixLinearDefsNs

theorem witt_subspace_eq_lem_80 : IsCoreArithmeticEqPred1748 := MatrixLinearDefsNs.ideal_exists_of_prime_lem

end Arithmetic2.SmoothCurve.SchemesCurvesNs12
