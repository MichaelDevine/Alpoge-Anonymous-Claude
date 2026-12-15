import Proofs.MatrixLinear.SchemesCurvesNs8MatrixLinearNs2546

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8
open MatrixLinearNs110

private theorem witt_subspace_le_of_fin_place_submodule_lem {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra L L⸨X⸩} (j : A →+* A') (v : FinitePlace L) (O' : Subring L)
    (h_eq_hyp_4800 : ∀ a, a ∈ O' ↔ v a ≤ 1) (φ : A' →ₐ[L] L) (B : Set A) (hB : ∀ f ∈ B, v (φ (j f)) ≤ 1) {f : A'}
    (hf : f ∈ Submodule.span O' (j '' B)) : v (φ f) ≤ 1 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact hB b hb
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (FinitePlace.add_le v _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [Subring.smul_def, map_smul, smul_eq_mul, map_mul]
    simpa using mul_le_mul ((h_eq_hyp_4800 a).1 a.2) hx (by positivity) zero_le_one

theorem witt_subspace_eq_lem_1924 : IsMatrixLinearEqPred428 := by
  intro sums sumDef_50 extension polynomial_rings_mem_of_has_deriv_deriv_lem model finrankDef_16 splitting IsMatrixLePred24 discr_log_prime_le_lem matrix_linear_eq_lem_10600 g n r ε B hg hε0 prop_fld_734 hB hM F _ _ hF A I S hA hI h_integral_hyp_2 hn h_step_hyp_26672
  subst hn
  have := finrankDef_16 F g A I hA hI
  obtain ⟨L, _, _, _, χ, h_step_hyp_49662, IsPolyCoeffNatDegLePred6, hinj, h_mem_hyp_1406, hσ⟩ := splitting F A I h_integral_hyp_2 inferInstance
  have := h_step_hyp_49662
  obtain ⟨⟨A', j, hj⟩, schemes_curves_eq_lem_3492⟩ := extension F L A
  have hlift := (schemes_curves_eq_lem_3492 A' j hj).2 L
  have hχ' : ∀ i, ∃ φ : A' →ₐ[L] L, ∀ f, φ (j f) = χ i f := fun i =>
    hlift (χ i : A →+* L) fun c => by simp
  choose χ' hχ' using hχ'
  have hA' : IsPointedCurve g A' := polynomial_rings_mem_of_has_deriv_deriv_lem F L g A A' j hj hA
  have h_inj_hyp_128 : Function.Injective χ' := fun a b hab =>
    hinj (AlgHom.ext fun f => by rw [← hχ' a f, ← hχ' b f, hab])
  obtain ⟨h_step_hyp_28640, hfin, h_step_hyp_14294⟩ := sums.2.2.1 F L
  set S' := (hfin (S : Set (FinitePlace F)) S.finite_toSet).toFinset with hS'
  have h_fin_place_eq_hyp_6 : (S' : Set (FinitePlace L)) = InjSurjStruct L (S : Set (FinitePlace F)) := by simp [S']
  have hbelow : ∀ v : FinitePlace L, ∃ w : FinitePlace F, v ∈ InjSurjStruct L {w} := by
    intro v
    have core_arithmetic_eq_lem_15176 : v ∈ InjSurjStruct L (Set.univ : Set (FinitePlace F)) := h_step_hyp_28640 ▸ Set.mem_univ v
    obtain ⟨w, -, hw⟩ := core_arithmetic_eq_lem_15176
    exact ⟨w, w, rfl, hw⟩
  have h_step_hyp_55990 : ∀ (w : FinitePlace F) (v : FinitePlace L), v ∈ InjSurjStruct L {w} → ∀ (ι : A →ₐ[F] F⸨X⸩) (μ : F)
      (O : Subring F) (B₀ : Subalgebra O A), (∀ a, a ∈ O ↔ w a ≤ 1) → Submodule.span F (B₀ : Set A) = ⊤ →
      Module.Finite O (B₀ ⧸ I.comap B₀.val) → Algebra.FormallyUnramified O (B₀ ⧸ I.comap B₀.val) →
        IsMatrixLinearExistsPred304 χ B₀ v := by
    intro w v core_arithmetic_eq_lem_15176 ι μ O B₀ hO h_mem_hyp_2074 hfinite hunr
    refine IsMatrixLePred24 F L A _ I χ v O B₀ (fun a ha => ?_) h_mem_hyp_2074 hfinite hunr hinj h_mem_hyp_1406
    exact ((h_step_hyp_14294 w v core_arithmetic_eq_lem_15176 a).1).2 ((hO a).1 ha)
  have h_deg_eq_hyp : ∀ v ∉ S', MarkedReduction g χ' v.1 := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨w, hw⟩ := hbelow v
    have h_step_hyp_60128 : w ∉ S := fun h_step_hyp_60128 => core_arithmetic_eq_lem_15176 (by
      rw [← Finset.mem_coe, h_fin_place_eq_hyp_6]
      obtain ⟨w', hw', hww'⟩ := hw
      exact ⟨w, h_step_hyp_60128, (Set.mem_singleton_iff.1 hw') ▸ hww'⟩)
    obtain ⟨ι, μ, O, B₀, hdisc, hO, hB₀, h_mem_hyp_2074, hsmooth, hfinite, hunr⟩ := h_step_hyp_26672 w h_step_hyp_60128
    obtain ⟨ι', O', B', ⟨h_le_hyp_5180, h_eq_hyp_4800, hB', h_eq_hyp_4730, h_step_hyp_22794⟩, h_step_hyp_62222⟩ :=
      model F L g A A' j w v ι μ O B₀ hg hj hA hw ⟨hdisc, hO, hB₀, h_mem_hyp_2074, hsmooth⟩
    have hst := h_step_hyp_55990 w v hw ι μ O B₀ hO h_mem_hyp_2074 hfinite hunr
    refine ⟨ι', algebraMap F L μ, O', B', h_le_hyp_5180, h_eq_hyp_4800, hB', h_eq_hyp_4730, h_step_hyp_22794, fun i => ⟨fun f hf => ?_, ?_⟩⟩
    · have hf' : f ∈ Submodule.span O' (j '' (B₀ : Set A)) := by
        rw [← SetLike.mem_coe, ← h_step_hyp_62222]; exact hf
      exact witt_subspace_le_of_fin_place_submodule_lem j v O' h_eq_hyp_4800 (χ' i) B₀
        (fun b hb => by rw [hχ' i b]; exact (hst i).1 b hb) hf'
    · intro k hk
      obtain ⟨b, hb, hb1⟩ := (hst i).2 k hk
      refine ⟨j b, ?_, ?_⟩
      · rw [← SetLike.mem_coe, h_step_hyp_62222]
        exact Submodule.subset_span ⟨b, hb, rfl⟩
      · change v (χ' i (j b) - χ' k (j b)) = 1
        rw [hχ' i b, hχ' k b]; exact hb1
  have h_finrank_hyp_4 : finrank ℚ F * finrank F L = finrank ℚ L := Module.finrank_mul_finrank ℚ F L
  have h_lt_hyp_998 : 0 < finrank F L := by
    rcases Nat.eq_zero_or_pos (finrank F L) with h | h
    · have := (finrank_pos : 0 < finrank ℚ L); rw [← h_finrank_hyp_4, h, mul_zero] at this; omega
    · exact h
  have hLr : finrank ℚ L ≤ r * (finrank F (A ⧸ I)).factorial := by
    rw [← h_finrank_hyp_4]; exact Nat.mul_le_mul hF IsPolyCoeffNatDegLePred6
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, h_fin_place_log_eq_hyp_24, hsum⟩ := hM L hLr A' χ' S' hA' h_inj_hyp_128 h_deg_eq_hyp
  have h_step_hyp_28364 : ∀ w ∉ (S : Set (FinitePlace F)), Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal := by
    intro w hw
    obtain ⟨ι, μ₀, O, B₀, -, hO, -, h_mem_hyp_2074, -, hfinite, hunr⟩ := h_step_hyp_26672 w hw
    exact discr_log_prime_le_lem F L A _ χ B₀ w hσ fun v core_arithmetic_eq_lem_15176 => h_step_hyp_55990 w v core_arithmetic_eq_lem_15176 ι μ₀ O B₀ hO h_mem_hyp_2074 hfinite hunr
  have h_step_hyp_49114 := sumDef_50 F L S S.finite_toSet h_step_hyp_28364
  let _ : Algebra F E := ((algebraMap L E).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h_step_hyp_22254 : Fin (finrank F (A ⧸ I)) → A →ₐ[F] E := fun i => (IsScalarTower.toAlgHom F L E).comp (χ i)
  have h_step_hyp_3622 : ∀ i f, h_step_hyp_22254 i f = algebraMap L E (χ' i (j f)) := fun i f => by
    simp [h_step_hyp_22254, hχ' i f]
  refine ⟨E, inferInstance, inferInstance, inferInstance, h_step_hyp_22254, μ, ν, ?_, ?_, ?_, ?_, h_fin_place_log_eq_hyp_24, ?_⟩
  · intro a b hab
    exact hinj (AlgHom.ext fun f => (algebraMap L E).injective (congrArg (fun φ => φ f) hab))
  · intro i f hf
    simp [h_step_hyp_22254, h_mem_hyp_1406 i f hf]
  · intro v
    obtain ⟨ι', hι'⟩ := hμ v
    exact matrix_linear_eq_lem_10600 F L E g _ A A' j h_step_hyp_22254 χ' v.1 ι' (μ v) hj h_step_hyp_3622 hι'
  · intro v
    obtain ⟨ι', hι'⟩ := hν v
    exact matrix_linear_eq_lem_10600 F L E g _ A A' j h_step_hyp_22254 χ' v.1 ι' (ν v) hj h_step_hyp_3622 hι'
  ·
    refine hsum.trans ?_
    rw [← Module.finrank_mul_finrank F L E, Nat.cast_mul, mul_comm (finrank F L : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [h_fin_place_eq_hyp_6]
    set d := finrank F L with hd
    set m := (finrank F (A ⧸ I)).factorial
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h_lt_hyp_998
    have hdm : (d : ℝ) ≤ m := by exact_mod_cast IsPolyCoeffNatDegLePred6
    have diff_on_diff_exists_lem_8 : Real.log d ≤ m := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h_log_le_hyp_998 : 0 ≤ Real.log d := Real.log_nonneg hdR
    have h_eq_hyp_9128 : (finrank ℚ L : ℝ) ≤ r * d := by
      rw [← h_finrank_hyp_4]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (Nat.cast_nonneg _)
    have h1 : (finrank ℚ L : ℝ) * Real.log d ≤ r * d * m :=
      (mul_le_mul h_eq_hyp_9128 diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)).trans (by rw [mul_assoc])
    have h2 := mul_le_mul_of_nonneg_left h_step_hyp_49114 (by linarith : (0 : ℝ) ≤ 1 + ε)
    have h3 : (1 + ε) * ((finrank ℚ L : ℝ) * Real.log d) ≤ 2 * (r * d * m) :=
      mul_le_mul (by linarith) h1 (by positivity) (by norm_num)
    have h4 : B ≤ d * B := le_mul_of_one_le_left hB hdR
    nlinarith [h2, h3, h4]

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8
