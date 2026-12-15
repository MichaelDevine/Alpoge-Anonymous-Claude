import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs1292CoreArithmetic2958

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K.CoreArithmeticNs1292

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem combinatorics_graph_prop_of_finrank_mono_lem (h1 : CoreArithmeticNs124) (h_step_hyp_34306 : DiffDerivBijStruct) (h2b : DerivBijStruct) (h_step_hyp_60864 : CoreArithmeticStruct48) (h_step_hyp_50878 : ContStruct10) (h_step_hyp_2602 : ConvexMeasureNs200) (h5 : PolynomialRingsNs556)
    (core_arithmetic_eq_lem_23628 : MatrixLinearNs2768) (C : CoreArithmeticNs812 X) (M α K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F : X → V)
    (Z : Finset X) (hM : 10 ≤ M) (hX : finrank ℝ X ≤ M) (hα2 : 2 ≤ α) (hα : α ≤ 3 * M ^ 2)
    (hb : Monotone b) (h_step_hyp_35992 : IsFinrankLePred52 C b) (hN : MatrixLinearNs2216 C α ξ) (hFI : PolynomialRingsNs1144 C α ξ K c) (hF : IsCoreArithmeticEqPred2632 C α F)
    (hdim : finrank ℝ V + 2 = finrank ℝ X) (hH : IsCoreArithmeticPropPred18 C.U (fun x => (F x, c x)))
    (IsConvexMeasureExistsPred82 : ∀ x ∈ Z, x ∈ C.U ∧ (F x, c x) = 0) :
    (Z.card : ℝ) ≤ 2 * (16 * ((α : ℝ) * K + 3) + 4) * b (M ^ 9) := by
  classical
  have hS := hN.smooth
  obtain ⟨ρ, hρ, h_lt_hyp_894, h_mem_hyp_3336⟩ := hN.matrix_linear_prop_lem_1924
  set R₀ : ℝ := ∑ x ∈ Z, ρ x with hR₀
  have h_step_hyp_27358 : ∀ x ∈ Z, ρ x ≤ R₀ := fun x hx =>
    Finset.single_le_sum (f := ρ) (fun y hy => h_lt_hyp_894 y (IsConvexMeasureExistsPred82 y hy).1) hx
  set MatrixLinearNs650 : Set X := {x | x ∈ C.U ∧ ρ x ≤ R₀ + 1} with hKc
  have hKU : MatrixLinearNs650 ⊆ C.U := fun x hx => hx.1
  obtain ⟨ε, hε, h_step_hyp_7254⟩ := (h_step_hyp_50878 X _ _ _ hH).2.2 MatrixLinearNs650 (h_mem_hyp_3336 _) hKU
  obtain ⟨B, hB⟩ := (h_mem_hyp_3336 (R₀ + 1)).exists_bound_of_continuousOn (f := c)
    (hFI.diff.continuousOn.mono hKU)
  have hcd : ∀ x ∈ C.U, DifferentiableAt ℝ c x := fun x hx =>
    (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds hx)
  have hfd : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ (fun y => (F y, c y)) x ζ = (fderiv ℝ F x ζ, fderiv ℝ c x ζ) := by
    intro x hx ζ
    rw [(diff_prop_lem_26 h1 hS hF hx).fderiv_prodMk (hcd x hx)]; rfl
  set W : ℝ := 16 * ((α : ℝ) * K + 3) + 4 with hW
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := by positivity
  have key : ∀ G : ℕ, (G : ℝ) * Z.card ≤ b (M ^ 9) * (W * (2 * G + 16 * |B| / ε + 8)) := by
    intro G
    set d : Fin G → V × ℂ := fun g => (0, Complex.exp (((g : ℝ) / G : ℝ) * Complex.I)) with hd
    obtain ⟨R, -, h_le_hyp_668, hex⟩ := h_step_hyp_2602 X _ C.U _ ρ R₀ (Z × Fin G) (fun i => i.1.1) (fun i => d i.2) hH
      ((h1 X C).1 hS ℝ α ρ (deriv_eq_lem_876 h1 hρ)) h_mem_hyp_3336 fun i => ⟨(IsConvexMeasureExistsPred82 _ i.1.2).1, h_step_hyp_27358 _ i.1.2, fun h =>
        Complex.exp_ne_zero _ (congrArg Prod.snd h)⟩
    choose τ σ hτ hL h0 h_le_hyp_13792 ζ hζ1 h_le_hyp_6502 using hex
    have hL' : ∀ i, Lift C.U (fun x => (F x, c x)) 0 (d i.2) 0 (τ i) (σ i) := fun i => by
      have := hL i
      simp only [(IsConvexMeasureExistsPred82 _ i.1.2).2] at this
      exact this
    set e : Z × Fin G → X := fun i => σ i (τ i) with he
    have heU : ∀ i, e i ∈ C.U ∧ (F (e i), c (e i)) = τ i • d i.2 := fun i => by
      simpa using (hL' i).2 (τ i) ⟨(hτ i).le, le_rfl⟩
    have heF : ∀ i, F (e i) = 0 := fun i => by simpa [hd] using congrArg Prod.fst (heU i).2
    have h_le_hyp_2834 : ∀ i, e i ∈ MatrixLinearNs650 := fun i => ⟨(heU i).1, by rw [h_le_hyp_13792 i]; exact h_le_hyp_668.le⟩
    have h_step_hyp_1722 : IsCoreArithmeticEqPred2632 C α (fun x => ρ x - R) :=
      deriv_eq_lem_876 h1 (.congr (fun x _ => by ring) (.add hρ (.mono (Nat.zero_le _) (.const (-R)))))
    have h_deriv_mem_hyp : ∀ x ∈ C.U, ∀ z, fderiv ℝ (fun y => (F y, ρ y - R)) x z =
        (fderiv ℝ F x z, fderiv ℝ ρ x z) := by
      intro x hx z
      rw [(diff_prop_lem_26 h1 hS hF hx).fderiv_prodMk (diff_prop_lem_26 h1 hS h_step_hyp_1722 hx), fderiv_sub_const]; rfl
    obtain ⟨n, a, a', s, hn, hcov, h_step_hyp_44144⟩ := core_arithmetic_prop_of_finrank_compact_lem h1 h_step_hyp_34306 h2b h_step_hyp_60864 h_step_hyp_50878 h5 C M α K b ξ c
      (fun x => (F x, ρ x - R)) (Finset.univ.image e) hM hX hα2 hα hb h_step_hyp_35992 hN hFI (core_arithmetic_eq_lem_16082 hF h_step_hyp_1722)
      (by rw [finrank_prod, finrank_self]; omega) MatrixLinearNs650 (h_mem_hyp_3336 _) hKU
      (fun x hx h => ⟨hx, by have := congrArg Prod.snd h; simp only [Prod.snd_zero] at this; linarith⟩)
      (fun x hx z matrix_linear_eq_lem_13028 hz2 => (hH.2.2 x hx).1 (by
        rw [h_deriv_mem_hyp x hx] at matrix_linear_eq_lem_13028
        rw [hfd x hx, map_zero, hz2, show fderiv ℝ F x z = 0 from congrArg Prod.fst matrix_linear_eq_lem_13028]; rfl))
      (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        refine ⟨(heU i).1, by rw [heF i, h_le_hyp_13792 i, sub_self]; rfl, ?_⟩
        rintro ⟨v, r⟩
        obtain ⟨z, hz⟩ := (hH.2.2 _ (heU i).1).2 (v, 0)
        rw [hfd _ (heU i).1] at hz
        have linear_recurrence_eq_lem_486 : fderiv ℝ F (e i) (ζ i) = 0 := by
          have := hζ1 i
          rw [hfd _ (heU i).1] at this
          exact congrArg Prod.fst this
        have linear_recurrence_eq_lem_500 : fderiv ℝ ρ (e i) (ζ i) ≠ 0 := h_le_hyp_6502 i
        refine ⟨z + ((r - fderiv ℝ ρ (e i) z) / fderiv ℝ ρ (e i) (ζ i)) • ζ i, ?_⟩
        rw [h_deriv_mem_hyp _ (heU i).1, map_add, map_add, map_smul, map_smul, linear_recurrence_eq_lem_486, smul_zero, add_zero,
          show fderiv ℝ F (e i) z = v from congrArg Prod.fst hz, smul_eq_mul]
        congr 1
        field_simp
        ring)
    choose combinatoricsGraphDef_306 tt h_ne_hyp_304 hst using fun i => hcov (e i) (Finset.mem_image_of_mem e (Finset.mem_univ i))
    have hsep : ∀ (p p' : Z) (g : Fin G) (s' : V × ℂ → X),
        ContinuousOn s' (ball (F (e (p, g)), c (e (p, g))) ε) →
        s' (F (e (p, g)), c (e (p, g))) = e (p, g) →
        (∀ v ∈ ball (F (e (p, g)), c (e (p, g))) ε, s' v ∈ C.U ∧ (F (s' v), c (s' v)) = v) →
        (F (e (p', g)), c (e (p', g))) ∈ ball (F (e (p, g)), c (e (p, g))) ε →
        e (p', g) = s' (F (e (p', g)), c (e (p', g))) → p = p' := by
      intro p p' g s' witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 polynomial_rings_eq_lem_2634
      have := sum_exists_lem_6 h_step_hyp_50878 hH (hτ (p, g)).le (hτ (p', g)).le (hL' (p, g)) (hL' (p', g)) s' witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 polynomial_rings_eq_lem_2634
      rw [h0, h0] at this
      exact Subtype.ext this
    set E : Fin n → Fin G → Finset ℝ := fun j g =>
      (Finset.univ.filter fun p : Z => combinatoricsGraphDef_306 (p, g) = j).image fun p => tt (p, g) with hE
    have h_le_hyp_2016 : ∀ j g, ∀ t ∈ E j g, ∃ p : Z, tt (p, g) = t ∧ t ∈ Ioo (a j) (a' j) ∧ s j t = e (p, g) := by
      intro j g t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      obtain rfl := (Finset.mem_filter.1 hp).2
      exact ⟨p, rfl, h_ne_hyp_304 _, hst _⟩
    have hcard : ∀ g, ∑ j, (E j g).card = Z.card := by
      intro g
      have : ∀ j, (E j g).card = (Finset.univ.filter fun p : Z => combinatoricsGraphDef_306 (p, g) = j).card := by
        intro j
        refine Finset.card_image_of_injOn fun p hp p' hp' hpp => ?_
        have e1 := (Finset.mem_filter.1 hp).2
        have e2 := (Finset.mem_filter.1 hp').2
        have matrix_linear_eq_lem_9940 : e (p', g) = e (p, g) := by
          rw [← hst (p, g), ← hst (p', g), e1, e2]; exact congrArg _ hpp.symm
        obtain ⟨s', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := h_step_hyp_7254 _ (h_le_hyp_2834 (p, g))
        exact hsep p p' g s' witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 (by rw [matrix_linear_eq_lem_9940]; exact mem_ball_self hε) (by rw [matrix_linear_eq_lem_9940]; exact core_arithmetic_exists_lem_182.symm)
      simp only [this]
      rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
      simp
    have matrix_linear_le_lem_796 : ∀ j, (∑ g, ((E j g).card : ℝ)) ≤ W * (2 * G + 16 * |B| / ε + 8) := by
      intro j
      obtain ⟨hc, hp, κ', h_step_hyp_61990, Φ, Φ', hk⟩ := h_step_hyp_44144 j
      have hF0 : ∀ t ∈ Icc (a j) (a' j), F (s j t) = 0 := fun t ht => congrArg Prod.fst (hp t ht).2
      refine core_arithmetic_eq_lem_23628 (a j) (a' j) _ |B| ε G (fun t => c (s j t)) κ' h_step_hyp_61990 Φ Φ' (E j) hε (by positivity)
        (abs_nonneg _) (fun t ht => ?_) (fun g t ht => ?_) (fun g t ht t' ht' hlt => ?_)
      · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := hk t ht
        obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := hp t (Ioo_subset_Icc_self ht)
        refine ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem, le_trans (hB _ ⟨u1, ?_⟩) (le_abs_self _)⟩
        have := congrArg Prod.snd core_arithmetic_eq_lem_20322
        simp only [Prod.snd_zero] at this
        linarith
      · obtain ⟨p, -, u1, core_arithmetic_eq_lem_20322⟩ := h_le_hyp_2016 j g t ht
        refine ⟨u1, ?_⟩
        have wittMvpolyPolyDef_84 : c (e (p, g)) = τ (p, g) • Complex.exp (((g : ℝ) / G : ℝ) * Complex.I) :=
          congrArg Prod.snd (heU (p, g)).2
        show (c (s j t) * _).im = 0
        rw [core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, Complex.real_smul, mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel]
        simp
      · by_contra hcon
        push Not at hcon
        obtain ⟨p, v0, v1, v2⟩ := h_le_hyp_2016 j g t ht
        obtain ⟨p', polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := h_le_hyp_2016 j g t' ht'
        have hsub : Icc t t' ⊆ Icc (a j) (a' j) := Icc_subset_Icc v1.1.le abelianHeightsDef_260.2.le
        obtain ⟨s', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := h_step_hyp_7254 _ (h_le_hyp_2834 (p, g))
        have hball : ∀ x ∈ Icc t t', (F (s j x), c (s j x)) ∈ ball (F (e (p, g)), c (e (p, g))) ε := by
          intro x hx
          rw [mem_ball, Prod.dist_eq, hF0 x (hsub hx), heF, dist_self, ← v2, dist_eq_norm]
          exact max_lt hε (hcon x hx)
        have hcont : ContinuousOn (fun x => (F (s j x), c (s j x))) (Icc t t') :=
          hH.2.1.continuousOn.comp (hc.mono hsub) fun x hx => (hp x (hsub hx)).1
        have := (h_step_hyp_50878 X _ _ _ hH).1 t t' (s j) (fun x => s' (F (s j x), c (s j x))) (hc.mono hsub)
          (witt_subspace_eq_lem_336.comp hcont hball)
          (fun x hx => ⟨(hp x (hsub hx)).1, (matrix_linear_ne_zero_lem_334 _ (hball x hx)).1, (matrix_linear_ne_zero_lem_334 _ (hball x hx)).2.symm⟩)
          ⟨t, ⟨le_rfl, hlt.le⟩, by show s j t = s' _; rw [v2]; exact core_arithmetic_exists_lem_182.symm⟩ t' ⟨hlt.le, le_rfl⟩
        have hpp := hsep p p' g s' witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 (by rw [← complexAnalyticDef_38]; exact hball t' ⟨hlt.le, le_rfl⟩)
          (by rw [← complexAnalyticDef_38]; exact this)
        rw [← v0, ← polynomial_rings_lt_lem_158, hpp] at hlt
        exact lt_irrefl _ hlt
    calc (G : ℝ) * Z.card = ∑ g : Fin G, ∑ j, ((E j g).card : ℝ) := by
          simp only [← Nat.cast_sum, hcard]; simp
      _ = ∑ j, ∑ g : Fin G, ((E j g).card : ℝ) := Finset.sum_comm
      _ ≤ ∑ _j : Fin n, W * (2 * G + 16 * |B| / ε + 8) := Finset.sum_le_sum fun j _ => matrix_linear_le_lem_796 j
      _ = n * (W * (2 * G + 16 * |B| / ε + 8)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  by_contra hcon
  push Not at hcon
  obtain ⟨G, hG⟩ := exists_nat_gt (b (M ^ 9) * (W * (16 * |B| / ε + 8)) / (Z.card - 2 * W * b (M ^ 9)))
  rw [div_lt_iff₀ (by linarith)] at hG
  have := key G
  linarith

end MatrixLinearNs610.K.CoreArithmeticNs1292

namespace MatrixLinearNs610.K

open Module CoreArithmeticNs1292

theorem combinatorics_graph_prop_lem_1194 (h1 : CoreArithmeticNs124) (h_step_hyp_34306 : DiffDerivBijStruct) (h2b : DerivBijStruct) (h_step_hyp_60864 : CoreArithmeticStruct48) (h_step_hyp_50878 : ContStruct10) (h_step_hyp_2602 : ConvexMeasureNs200) (h5 : PolynomialRingsNs556)
    (core_arithmetic_eq_lem_23628 : MatrixLinearNs2768) : ArtinGaloisNs934 := by
  intro X V _ _ _ _ _ _ C M K b ξ c F Z hM hK hX hb h_step_hyp_35992 hN hFI hF IsConvexMeasureExistsPred82
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hS := hN.smooth
  have hdim : finrank ℝ (V × ℂ) = finrank ℝ X :=
    (LinearEquiv.ofBijective (fderiv ℝ (fun y => (F y, c y)) x₀).toLinearMap
      (IsConvexMeasureExistsPred82 x₀ hx₀).2.2).finrank_eq.symm
  obtain ⟨μ, A, k, g, -, -, hμ, hA, -, -⟩ := hFI.ex
  obtain ⟨J, matrix_eq_zero_lem_168, h_eq_hyp_5164⟩ := ((h1 X C).2.2.1 (V × ℂ) (M + M)
    (fun x => ((fderiv ℝ F x).prod (A x)).comp (ξ x))
    (fun e => core_arithmetic_eq_lem_16082 (deriv_eq_lem_330 h1 hN hF e) (core_arithmetic_prop_lem_1040 (hA e) (by omega)))).1 hdim
  have hJ2 : MatrixLinearNs2040 C (2 * M ^ 2) J := .mono (by nlinarith) matrix_eq_zero_lem_168
  have hiff : ∀ x ∈ C.U, J x ≠ 0 ↔ Function.Bijective (fderiv ℝ (fun y => (F y, c y)) x) := by
    intro x hx
    have hcd : DifferentiableAt ℝ c x :=
      (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds hx)
    have e : ⇑(fderiv ℝ (fun y => (F y, c y)) x) =
        (Equiv.prodCongr (Equiv.refl V) (Equiv.mulLeft₀ (μ x) (hμ x hx).1)) ∘
          ((fderiv ℝ F x).prod (A x)) := by
      funext z
      rw [(diff_prop_lem_26 h1 hS hF hx).fderiv_prodMk hcd]
      exact Prod.ext rfl ((hμ x hx).2 z)
    rw [h_eq_hyp_5164 x, e, Equiv.comp_bijective]
    exact Function.Bijective.of_comp_iff (⇑((fderiv ℝ F x).prod (A x))) (hN.bij x hx)
  obtain ⟨hN1, h_step_hyp_10562⟩ := (h_step_hyp_60864 X X C M ξ (by omega) hN).1 _ J hJ2
  have h_le_hyp_11280 : 100 ≤ M ^ 2 := by nlinarith
  have h_le_hyp_6800 : 10 * M ≤ M ^ 2 := by nlinarith
  have h_eq_hyp_1326 := combinatorics_graph_prop_of_finrank_mono_lem h1 h_step_hyp_34306 h2b h_step_hyp_60864 h_step_hyp_50878 h_step_hyp_2602 h5 core_arithmetic_eq_lem_23628 (C.core_arithmetic_eq_lem_236 J) M (M + 2 * M ^ 2 + 2) K
    (fun m => b (m + 2 * M ^ 2 + 3)) ξ c F Z hM hX (by omega) (by omega)
    (fun _ _ h => hb (by omega)) ((h2b X C b _ hS).2.1 J hJ2 h_step_hyp_35992) hN1 (h_step_hyp_10562 K c hFI)
    (fun l => core_arithmetic_prop_lem_552 J (.mono (by omega) (hF l)))
    (by rw [← hdim, finrank_prod, Complex.finrank_real_complex])
    ⟨hN1.smooth.1, (((h1 X C).1 hS V M F hF).prodMk hFI.diff).mono fun x hx => hx.1,
      fun x hx => (hiff x hx.1).1 hx.2⟩
    fun x hx => ⟨⟨(IsConvexMeasureExistsPred82 x hx).1, (hiff x (IsConvexMeasureExistsPred82 x hx).1).2 (IsConvexMeasureExistsPred82 x hx).2.2⟩, (IsConvexMeasureExistsPred82 x hx).2.1⟩
  have log_height_abs_le_lem : Z.card ≤ 2 * (16 * ((M + 2 * M ^ 2 + 2) * K + 3) + 4) * b (M ^ 9 + 2 * M ^ 2 + 3) := by
    exact_mod_cast h_eq_hyp_1326
  have h_eq_hyp_32 : M ^ 2 ≤ M ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_hyp_48100 : 10 * M ^ 9 ≤ M ^ 10 := by rw [pow_succ' M 9]; exact Nat.mul_le_mul_right _ hM
  refine log_height_abs_le_lem.trans (Nat.mul_le_mul ?_ (hb (by omega)))
  have matrix_linear_eq_lem_662 : M ^ 4 = M ^ 2 * M ^ 2 := by ring
  have witt_subspace_eq_lem_336 : (M + 2 * M ^ 2 + 2) * K ≤ 3 * M ^ 2 * K := Nat.mul_le_mul_right _ (by omega)
  have core_arithmetic_exists_lem_182 : 100 * (M ^ 2 * K) ≤ K * M ^ 4 := by rw [matrix_linear_eq_lem_662]; nlinarith [Nat.zero_le (M ^ 2 * K)]
  have matrix_linear_ne_zero_lem_334 : 100 ≤ M ^ 2 * K := by nlinarith
  nlinarith

end MatrixLinearNs610.K
