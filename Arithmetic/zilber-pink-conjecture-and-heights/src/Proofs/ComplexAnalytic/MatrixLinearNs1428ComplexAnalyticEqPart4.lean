import Mathlib
import Proofs.PolynomialRings.MatrixLinearNs1428MvpolyPolyEqPart2
import Proofs.MatrixLinear.MatrixLinearNs1428MatrixLinearEq
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem ComplexAnalyticNs160.complex_analytic_eq_of_inj_lem {E d d' : Type} {D : Set E} {a : E → d → ℂ} (h : ComplexAnalyticNs160 D a) {φ : d' → d}
    (hφ : Function.Injective φ) : ComplexAnalyticNs160 D fun w k => a w (φ k) := fun P hP =>
  MvPolynomial.rename_injective φ hφ (by
    rw [map_zero]
    exact h _ fun w hw => by rw [MvPolynomial.eval_rename]; exact hP w hw)

theorem ComplexAnalyticNs22.complex_analytic_prop_of_inj_lem {E d d' : Type} {D : Set E} {a : E → d → ℂ} {f : E → ℂ} {φ : d' → d}
    (hφ : Function.Injective φ) (h : ComplexAnalyticNs22 D (fun w k => a w (φ k)) f) : ComplexAnalyticNs22 D a f := by
  obtain ⟨P, hP, h0⟩ := h
  refine ⟨P.map (MvPolynomial.rename φ).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective φ hφ)).2 hP, fun w hw => ?_⟩
  have := h0 w hw
  unfold zmodDef_250 at this ⊢
  rw [Polynomial.map_map]
  convert this using 3
  ext <;> simp

theorem complex_analytic_eq_lem_870 : IsMatrixLinearEqPred940 := by
  intro polynomial_rings_prop_lem_952 core_arithmetic_eq_lem_9840 complex_analytic_mem_lem_50 val_fld_2680 val_fld_4528 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_4138 h_step_hyp_43352 h_step_hyp_17560 g M 𝒯 hL c₀ v1 core_arithmetic_eq_lem_15176 h0
  obtain ⟨L₁, W, val_fld_5668, hW, diff_det_eq_of_matrix_lem_6, h_step_hyp_28838⟩ := val_fld_2680 g (fun i => ((c₀ i : ℕ) : ℚ) / M) v1 core_arithmetic_eq_lem_15176 h0
  obtain ⟨M₀, prop_fld_1538, h_step_hyp_24042⟩ := polynomial_rings_prop_lem_952 g
  have hk : 0 < M₀ * L₁ := Nat.mul_pos prop_fld_1538 val_fld_5668
  obtain ⟨h_step_hyp_59978, hL'⟩ := h_step_hyp_24042 (M * (M₀ * L₁)) (Nat.mul_pos hL.1 hk) ⟨M * L₁, by ring⟩
  let up : MatrixLinearNs1568 g M → MatrixLinearNs1568 g (M * (M₀ * L₁)) := fun c i => ⟨c i * (M₀ * L₁), Nat.mul_lt_mul_of_pos_right (c i).2 hk⟩
  have mvpoly_poly_ideal_exists_lem_42 : ∀ τ c, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * (M₀ * L₁)) τ (up c) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c := fun τ c => by
    unfold matrix_linear_eq_zero_of_mvpoly_poly_lem_124
    congr 1
    funext i
    have : ((M₀ * L₁ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    simp only [up]
    rw [Nat.cast_mul, Nat.cast_mul M, mul_div_mul_right _ _ this]
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL'
  obtain ⟨T, hT, hχ⟩ := hB.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ core_arithmetic_eq_lem_15176
  obtain ⟨U, hU⟩ := log_sum_prod_exists_lem g _ h_step_hyp_59978 hL' (up c₀) T hT
  obtain ⟨f, hf⟩ := abelian_heights_eq_lem_2914 g M 𝒯 hL c₀ v1 core_arithmetic_eq_lem_15176 h0
  obtain ⟨𝓜, hM, absDef_164, hinv⟩ := val_fld_4138 g _ h_step_hyp_59978 hL' (up c₀) T hT U hU fun p => up (f p)
  obtain ⟨n, hn, hw⟩ := val_fld_4528 g _ h_step_hyp_59978 hL'
  obtain ⟨hΓ, h_step_hyp_61992, hx⟩ := hU
  have hxr : ∀ v p, U.x v (some (up (f p))) = artin_galois_eq_lem_56 M c₀ (sym v) (f p) := fun v p => by
    rw [hx]
    simp only [complexAnalyticDef_102, Option.elim, artin_galois_eq_lem_56, mvpoly_poly_ideal_exists_lem_42]
  have hmem : ∀ v ∈ U.Ω, v ∈ ArtinGaloisNs2080 g ∧ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀ ≠ 0 := fun v h => by
    rw [h_step_hyp_61992] at h
    exact ⟨h.1, mvpoly_poly_ideal_exists_lem_42 _ _ ▸ h.2.1⟩
  have hv1 : v1 ∈ U.Ω := by
    rw [h_step_hyp_61992]
    exact ⟨core_arithmetic_eq_lem_15176, by rw [mvpoly_poly_ideal_exists_lem_42]; exact h0, hχ⟩
  simp only [mvpoly_poly_ideal_exists_lem_42] at hinv
  obtain ⟨X, G, hF⟩ := h_step_hyp_43352 g _ U _ 𝓜 hM v1 hv1 (fun v => (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀)⁻¹ • W v)
    (fun v => (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀)⁻¹ ^ (2 * n)) n hn (fun i j => 𝓜.mul_mem hinv (absDef_164 _ (hW i j)))
    (𝓜.pow_mem hinv _) (by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) diff_det_eq_of_matrix_lem_6)
    (pow_ne_zero _ (inv_ne_zero h0)) (fun γ hγ => by
      have hγ' : γ ∈ artin_galois_exists_of_submodule_lem g (M * (M₀ * L₁)) := hΓ ▸ hγ
      have hd : ((2 * L₁ : ℕ) : ℤ) ∣ ((2 * (M * (M₀ * L₁)) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.2 ⟨M * M₀, by ring⟩
      obtain ⟨ε, hε, hl⟩ := h_step_hyp_28838 γ ((hB.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ').imp (fun h i j => hd.trans (h i j)) fun h i j => hd.trans (h i j))
      refine ⟨ε, hε, fun v core_arithmetic_eq_lem_15176 => ?_⟩
      obtain ⟨h1, h2⟩ := hmem v core_arithmetic_eq_lem_15176
      have h3 := (hmem _ (U.schemes_curves_eq_lem_248 γ hγ v core_arithmetic_eq_lem_15176).1).2
      have h4 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀ • W (complexAnalyticDef_36 γ v) =
        (ε * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym (complexAnalyticDef_36 γ v)) c₀) • (den γ.1 (sym v) * W v) := hl v h1
      constructor
      · rw [show W (complexAnalyticDef_36 γ v) = (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀)⁻¹ • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀ • W (complexAnalyticDef_36 γ v) from
          (inv_smul_smul₀ h2 _).symm, h4, Matrix.mul_smul, smul_smul, smul_smul, smul_smul]
        congr 1
        field_simp
      · have h5 := hw γ hγ' _ h1 (up c₀)
        rw [mvpoly_poly_ideal_exists_lem_42, mvpoly_poly_ideal_exists_lem_42, ← ((complex_analytic_mem_lem_50 g v).2 γ (U.schemes_curves_eq_lem_3268 γ hγ v core_arithmetic_eq_lem_15176)).2.1] at h5
        have core_arithmetic_eq_lem_23628 := U.schemes_curves_eq_lem_3268 γ hγ v core_arithmetic_eq_lem_15176
        rw [inv_pow, inv_pow, h5]
        field_simp)
  obtain ⟨C, hC, -⟩ := h_step_hyp_17560 g _ U _ 𝓜 hM v1 hv1 (by simpa only [hxr] using hf) X G hF
  exact ⟨_, U, C, f, fun v h => (hmem v h).1, fun v p => by rw [hC]; exact hxr v p⟩

theorem sum_eq_lem_2214 {g : ℕ} (τ : ArtinGaloisNs1088 g) : norm_sum_le_lem τ = pp (MatrixLinearNs1444 τ) := by
  unfold norm_sum_le_lem pp
  rw [add_comm]
  rfl

theorem card_le_lem_864 {ι κ : Type} (s : Finset ι) (F : ℂ → ι → ℂ) (hF : IsMvpolyPolyEventuallyPred6 0 fun u (i : s) => F u i.1)
    (t : Finset ι) (ht : t ⊆ s) (r : ℕ) (f : ℂ → κ → ℂ) (hr : IsMvpolyPolyMatrixExistsPred142 r f)
    (h : ∀ i ∈ t, ∃ k, ∀ u ∈ ball (0 : ℂ) 1, F u i = f u k) : t.card ≤ r := by
  by_contra hc
  obtain ⟨e⟩ : Nonempty (Fin (r + 1) ↪ t) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  choose k hk using h
  obtain ⟨P, hP, h0⟩ := hr fun i => k _ (e i).2
  let φ : Fin (r + 1) → s := fun i => ⟨(e i).1, ht (e i).2⟩
  have hφ : Function.Injective φ := fun i j hij => e.injective (Subtype.ext (congrArg (fun x : s => x.1) hij))
  refine hP (MvPolynomial.rename_injective φ hφ ?_)
  rw [map_zero]
  refine hF _ (Filter.mem_of_superset (ball_mem_nhds 0 one_pos) fun u hu => ?_)
  have := h0 u hu
  simp only [← hk _ _ u hu] at this
  show MvPolynomial.eval _ _ = 0
  rw [MvPolynomial.eval_rename]
  exact this

theorem complex_analytic_eq_lem_628 : IsMatrixLinearEqPred1688 := by
  intro polynomial_rings_prop_lem_952 core_arithmetic_eq_lem_9840 val_fld_6094 matrix_linear_le_lem_2088 conn core_arithmetic_eq_lem_15440 g
  classical
  obtain ⟨M₀, prop_fld_1538, h_step_hyp_24042⟩ := polynomial_rings_prop_lem_952 g
  refine ⟨M₀, prop_fld_1538, fun M hM hd τ c₀ ⟨artin_galois_prop_lem_1672, hs, t1, core_arithmetic_eq_lem_1284, coeff_ne_zero_of_val_lem⟩ h0 => ?_⟩
  obtain ⟨𝒯, hL⟩ := h_step_hyp_24042 M hM hd
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (mvpolyPolySuppDef_10 (τ t)) = τ t := fun t ht => (core_arithmetic_eq_lem_9840 g).1 _ (hs t ht)
  have hH : ∀ t ∈ ball (0 : ℂ) 1, mvpolyPolySuppDef_10 (τ t) ∈ ArtinGaloisNs2080 g := fun t ht => by
    show sym _ ∈ absDef_314 g
    rw [hsym t ht]
    exact hs t ht
  have matrix_eq_zero_lem_168 : ∀ t ∈ ball (0 : ℂ) 1, IsAbsExistsPred380 (mvpolyPolySuppDef_10 (τ t)) = artinGaloisDef_132 (τ t) := fun t ht => by
    unfold IsAbsExistsPred380
    rw [hsym t ht]
    rfl
  have han : AnalyticOnNhd ℂ (fun t => mvpolyPolySuppDef_10 (τ t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (artin_galois_prop_lem_1672 p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨L, U, C, f, hU, hx⟩ := conn g M 𝒯 hL c₀ (mvpolyPolySuppDef_10 (τ 0)) (hH 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  obtain ⟨𝔫, mvpoly_poly_submodule_exists_lem_6, h_step_hyp_32212, matrix_linear_eq_of_mvpoly_poly_lem_12, s, hind, hdim⟩ := core_arithmetic_eq_lem_15440 g _ U (fun t => mvpolyPolySuppDef_10 (τ t)) C hU (han 0 hz) (fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h core_arithmetic_eq_lem_1284
    exact coeff_ne_zero_of_val_lem (by rw [← hsym _ core_arithmetic_eq_lem_1284, ← hsym _ hz]; exact congrArg sym this))
  have h3 := matrix_linear_le_lem_2088 g _ _ _ (convex_ball _ _).isPreconnected han hH 0 hz h_step_hyp_32212 (val_fld_6094 g 𝔫).1 matrix_linear_eq_of_mvpoly_poly_lem_12
  refine ⟨𝔫, ⟨hs 0 hz, mvpoly_poly_submodule_exists_lem_6, fun A hA => ?_⟩, fun t ht => ⟨hs t ht, ?_⟩, fun a b ha hb => ?_⟩
  · rw [← matrix_eq_zero_lem_168 0 hz]
    exact h_step_hyp_32212 _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  · rw [← matrix_eq_zero_lem_168 0 hz, ← matrix_eq_zero_lem_168 t ht]
    exact (h3 t ht).2.1
  · have h1 := card_le_lem_864 s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a _ ha (by
      rintro (p | p) hp
      · exact ⟨p.1, fun u _ => rfl⟩
      · simp at hp)
    have h2 := card_le_lem_864 s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
      rintro (p | p) hp
      · simp at hp
      · exact ⟨f p, fun u hu => by simp only [Sum.elim_inr, hx, hsym u hu]⟩)
    have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
    have h5 : pp (IsAbsExistsPred380 (mvpolyPolySuppDef_10 (τ 0))) = norm_sum_le_lem (τ 0) := by rw [sum_eq_lem_2214, IsAbsExistsPred380, hsym 0 hz]
    unfold finrankDef_12 matrixLinearDef_666
    rw [← h5]
    beta_reduce at hdim
    omega

end MatrixLinearNs2372.MatrixLinearNs1428
