import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open MeasureTheory Set Filter Topology

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2 matrixNormSumDef)

private lemma polynomial_rings_le_lem_1180 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma matrix_linear_le_lem_1016 {n : ℕ} {c D : ℝ} (hD : 0 ≤ D)
    (h : ∃ᶠ k : ℕ in atTop,
      c * (k : ℝ) ^ (n + 1) ≤ (n + 1).factorial * (D * ((k + (n + 1)).choose (n + 1) : ℕ))) :
    c ≤ D := by
  by_contra hc
  push Not at hc
  have hlim : Tendsto (fun k : ℕ => D * (1 + (n + 1 : ℝ) / k) ^ (n + 1)) atTop (𝓝 (D * (1 + 0) ^ (n + 1))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).pow _)
  rw [add_zero, one_pow, mul_one] at hlim
  obtain ⟨k, hk, core_arithmetic_eq_lem_1694, schemes_curves_mem_lem_272⟩ :=
    (h.and_eventually ((hlim.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop 1))).exists
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast schemes_curves_mem_lem_272
  have h_sum_mem_hyp_116 : ((n + 1).factorial : ℝ) * ((k + (n + 1)).choose (n + 1) : ℕ) ≤ ((k : ℝ) + (n + 1)) ^ (n + 1) := by
    have := Nat.descFactorial_le_pow (k + (n + 1)) (n + 1)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have h1 : D * (1 + (n + 1 : ℝ) / k) ^ (n + 1) * (k : ℝ) ^ (n + 1) = D * ((k : ℝ) + (n + 1)) ^ (n + 1) := by
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have h2 : c * (k : ℝ) ^ (n + 1) ≤ D * ((k : ℝ) + (n + 1)) ^ (n + 1) :=
    calc c * (k : ℝ) ^ (n + 1) ≤ _ := hk
      _ = D * (((n + 1).factorial : ℝ) * ((k + (n + 1)).choose (n + 1) : ℕ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_sum_mem_hyp_116 hD
  have h3 : D * (1 + (n + 1 : ℝ) / k) ^ (n + 1) * (k : ℝ) ^ (n + 1) < c * (k : ℝ) ^ (n + 1) :=
    mul_lt_mul_of_pos_right core_arithmetic_eq_lem_1694 (pow_pos h_lt_hyp_660 _)
  linarith

private lemma finrank_submodule_eq_zero_lem {X : Type} {A : Set (X → ℂ)} (h : ∀ f ∈ A, f = 0) : dim A = 0 := by
  unfold dim
  rw [Submodule.span_eq_bot.2 h]
  exact finrank_bot ℂ _

private lemma matrix_linear_le_of_submodule_lem_26 {X : Type} {A B : Set (X → ℂ)} (T : (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (hB : Module.Finite ℂ (Submodule.span ℂ B)) (hAB : ∀ f ∈ A, T f ∈ B)
    (hinj : ∀ f ∈ Submodule.span ℂ A, T f = 0 → f = 0) : dim A ≤ dim B := by
  have mvpoly_poly_coeff_eq_lem_106 : Submodule.map T (Submodule.span ℂ A) ≤ Submodule.span ℂ B := by
    rw [Submodule.map_span]
    exact Submodule.span_mono (by rintro _ ⟨f, hf, rfl⟩; exact hAB f hf)
  let S : Submodule.span ℂ A →ₗ[ℂ] Submodule.span ℂ B :=
    (T.domRestrict (Submodule.span ℂ A)).codRestrict (Submodule.span ℂ B) fun f => mvpoly_poly_coeff_eq_lem_106 ⟨f, f.2, rfl⟩
  have hS : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have : T f = 0 := by simpa [S] using congrArg Subtype.val hf
    exact Subtype.ext (hinj f f.2 this)
  exact LinearMap.finrank_le_finrank_of_injective hS

private lemma matrix_linear_eq_lem_12052 (hL : CoreArithmeticNs134) {n : ℕ} {X : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2)
    {h : X → ℂ} (hh : U.MatrixLinearNs1264 h) (k : ℕ) : U.MatrixLinearNs1264 (h ^ k) := by
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_444, h_eq_hyp_6194, -⟩ := hL.matrix_linear_prop_of_norm_lem_16 n X U hU
  induction k with
  | zero =>
    have := matrix_linear_eq_of_mvpoly_poly_lem_444 1
    simp only [map_one] at this
    rw [pow_zero]
    exact this
  | succ k ih =>
    rw [pow_succ]
    exact (h_eq_hyp_6194 _ _ ih hh).2

private lemma matrix_linear_eq_zero_lem_1716 (hL : CoreArithmeticNs134) {n : ℕ} {X : Type} [TopologicalSpace X] {U V : MatrixLinearNs626 X n}
    {J : X → ℂ} (hU : U.IsMatrixLinearEqPred1430) (hUV : U.IsCoeffEqZeroPred6 V J) {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f)
    (hoff : ∀ x ∉ U.Ω, f x = 0) (witt_subspace_eq_zero_lem_174 : ∀ x ∈ V.Ω, f x = 0) : f = 0 := by
  obtain ⟨-, ⟨x₀, hx₀⟩, ⟨g, hg, h_subset_hyp_188, -⟩, -⟩ := hUV
  obtain ⟨-, -, -, -, -, hcont, coreArithmeticDef_2274, -⟩ := hL.deriv_sum_eq_of_analytic_lem n X U hU.1
  funext x
  by_cases hx : x ∈ U.Ω
  swap
  · exact hoff x hx
  by_contra hfx
  have polynomial_rings_eq_lem_148 := (coreArithmeticDef_2274 hU.2.isPreconnected f hf ⟨x, hx, hfx⟩).1
  rw [h_subset_hyp_188] at hx₀
  obtain ⟨h_mem_hyp_1422, h_ne_zero_hyp_1138⟩ := hx₀
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ y in 𝓝[U.Ω] x₀, g y ≠ 0 := (hcont g hg.1 x₀ h_mem_hyp_1422).eventually_ne h_ne_zero_hyp_1138
  have hmem : x₀ ∈ closure {y ∈ U.Ω | f y ≠ 0} := polynomial_rings_eq_lem_148 h_mem_hyp_1422
  rw [mem_closure_iff_nhdsWithin_neBot] at hmem
  have hle : 𝓝[{y ∈ U.Ω | f y ≠ 0}] x₀ ≤ 𝓝[U.Ω] x₀ := nhdsWithin_mono _ fun y hy => hy.1
  obtain ⟨y, hgy, hy⟩ := ((matrix_linear_eq_of_mvpoly_poly_lem_12.filter_mono hle).and self_mem_nhdsWithin).exists
  exact hy.2 (witt_subspace_eq_zero_lem_174 y (by rw [h_subset_hyp_188]; exact ⟨hy.1, hgy⟩))

private lemma matrix_linear_le_lem_1142 {s d a w u e C₁ C₂ : ℝ} {E k : ℕ} (hk : 0 < k) (hs : 0 ≤ s) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hu : 1 ≤ u) (h₁ : s ^ (2 / (k : ℝ)) * d ^ (2 * E) ≤ C₁ * w) (h₂ : w * u ≤ C₂ * (a ^ 2 * e)) :
    s ^ 2 * d ^ (2 * (E * k)) ≤ (max C₁ 0 * C₂) ^ k * (a ^ (2 * k) * e ^ k) := by
  have hw' : w ≤ C₂ * (a ^ 2 * e) := le_trans (le_mul_of_one_le_right hw hu) h₂
  have hb : s ^ (2 / (k : ℝ)) * d ^ (2 * E) ≤ max C₁ 0 * C₂ * (a ^ 2 * e) :=
    calc _ ≤ C₁ * w := h₁
      _ ≤ max C₁ 0 * w := mul_le_mul_of_nonneg_right (le_max_left _ _) hw
      _ ≤ max C₁ 0 * (C₂ * (a ^ 2 * e)) := mul_le_mul_of_nonneg_left hw' (le_max_right _ _)
      _ = _ := by ring
  have ha : 0 ≤ s ^ (2 / (k : ℝ)) * d ^ (2 * E) := by positivity
  have deriv_coeff_nat_deg_le_lem_6 := pow_le_pow_left₀ ha hb k
  have det_eq_lem_132 : (s ^ (2 / (k : ℝ))) ^ k = s ^ 2 := by
    rw [← Real.rpow_mul_natCast hs, div_mul_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]
    exact Real.rpow_two s
  calc s ^ 2 * d ^ (2 * (E * k)) = (s ^ (2 / (k : ℝ)) * d ^ (2 * E)) ^ k := by
        rw [mul_pow, det_eq_lem_132, ← pow_mul, mul_assoc]
    _ ≤ _ := deriv_coeff_nat_deg_le_lem_6
    _ = _ := by ring

private lemma matrix_linear_le_of_mvpoly_poly_lem_48 (hL : CoreArithmeticNs134) {n : ℕ} {X : Type} [TopologicalSpace X] {U V : MatrixLinearNs626 X n}
    {J : X → ℂ} (hU : U.IsMatrixLinearEqPred1430) (hUV : U.IsCoeffEqZeroPred6 V J) {ψ : X → ℝ} (hψ : U.ConvexMeasureAlgebraNs ψ) (E k : ℕ)
    {h : X → ℂ} (hh : U.MatrixLinearNs1264 h) (infPlaceFinPlaceDiscrDef : ∀ x ∈ V.Ω, h x ≠ 0)
    (hbound : ∀ σ ∈ U.core_arithmetic_eq_lem_244 ψ, ∃ C : ℝ, ∀ x ∈ V.Ω, ‖σ x‖ ^ 2 * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * (E * k)) ≤
      C * (‖h x‖ ^ (2 * k) * (1 + matrixNormSumDef (V.p x)) ^ k)) :
    dim (U.core_arithmetic_eq_lem_244 ψ) ≤ dim (V.core_arithmetic_eq_lem_244 ((k : ℝ) • V.α)) := by
  have hUs := hU.1
  obtain ⟨hVs, -, ⟨g, -, h_subset_hyp_188, -⟩, absDef_164, -⟩ := id hUV
  have hVU : ∀ x ∈ V.Ω, x ∈ U.Ω := fun x hx => by rw [h_subset_hyp_188] at hx; exact hx.1
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_444, -⟩ := hL.matrix_linear_prop_of_norm_lem_16 n X U hUs
  obtain ⟨-, h_step_hyp_28250, h_step_hyp_13768, -, h_step_hyp_13784, -, h_step_hyp_22950, -⟩ := hL.matrix_linear_prop_of_norm_lem_16 n X V hVs
  obtain ⟨-, h_mem_hyp_1732⟩ := hL.val_fld_2340 n X U hUs
  obtain ⟨-, h_finite_hyp_68⟩ := hL.val_fld_2340 n X V hVs
  obtain ⟨-, -, h_mem_hyp_2074, -⟩ := hL.mass n X U hUs
  set P : X → ℂ := fun x => MvPolynomial.eval (U.p x) (U.Δ ^ (E * k)) with hP
  have hm : V.MatrixLinearNs1264 (P * (h ^ k)⁻¹) :=
    (h_step_hyp_28250 _ _ (absDef_164 _ (matrix_linear_eq_of_mvpoly_poly_lem_444 _))
      (h_step_hyp_13784 _ (absDef_164 _ (matrix_linear_eq_lem_12052 hL hUs hh k)) fun x hx => pow_ne_zero _ (infPlaceFinPlaceDiscrDef x hx))).2
  have hm0 : ∀ x ∈ V.Ω, (P * (h ^ k)⁻¹) x ≠ 0 := by
    intro x hx
    simp only [hP, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (hUs.2.1 x (hVU x hx))) (inv_ne_zero (pow_ne_zero _ (infPlaceFinPlaceDiscrDef x hx)))
  have h_step_hyp_7674 : V.ConvexMeasureAlgebraNs ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_step_hyp_22950)
  apply matrix_linear_le_of_submodule_lem_26 (LinearMap.mulLeft ℂ (V.Ω.indicator (P * (h ^ k)⁻¹))) (h_finite_hyp_68 _ h_step_hyp_7674).2.1
  · intro σ hσ
    have h_step_hyp_9740 : U.MatrixLinearNs1264 σ := (h_mem_hyp_1732 ψ hψ).2.2.1 σ (Or.inr hσ)
    obtain ⟨C, hC⟩ := hbound σ hσ
    refine ⟨?_, ?_, C, ?_⟩
    · refine (h_step_hyp_13768 _ _ (h_step_hyp_28250 _ _ hm (absDef_164 _ h_step_hyp_9740)).2 fun x hx => ?_).1
      simp [Set.indicator_of_mem hx]
    · intro x hx
      simp [Set.indicator_of_notMem hx]
    · intro x hx
      have hb := hC x hx
      have ha : 0 < ‖h x‖ ^ k := pow_pos (norm_pos_iff.2 (infPlaceFinPlaceDiscrDef x hx)) k
      have he : Real.exp (((k : ℝ) • V.α) x) = (1 + matrixNormSumDef (V.p x)) ^ k := by
        rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, MatrixLinearNs626.α, Real.exp_log (by
          have := polynomial_rings_le_lem_1180 (V.p x); linarith)]
      rw [he, LinearMap.mulLeft_apply, Pi.mul_apply, Set.indicator_of_mem hx]
      simp only [hP, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_pow, norm_mul, norm_inv, norm_pow]
      rw [show (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (E * k) * (‖h x‖ ^ k)⁻¹ * ‖σ x‖) ^ 2 =
          ‖σ x‖ ^ 2 * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * (E * k)) / (‖h x‖ ^ k) ^ 2 by
        field_simp; ring, div_le_iff₀ (by positivity)]
      calc _ ≤ _ := hb
        _ = _ := by ring
  · intro f hf h_supp_finite_hyp_2
    have hfA : f ∈ U.core_arithmetic_eq_lem_244 ψ := (h_mem_hyp_2074 ψ).subset (SetLike.mem_coe.2 hf)
    obtain ⟨hfhol, h_step_hyp_26954, -⟩ := hfA
    refine matrix_linear_eq_zero_lem_1716 hL hU hUV hfhol h_step_hyp_26954 fun x hx => ?_
    have := congrFun h_supp_finite_hyp_2 x
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Set.indicator_of_mem hx, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (hm0 x hx)

theorem matrix_linear_eq_lem_326 : IsMatrixLinearEqPred1952 := by
  intro hL _ h_step_hyp_18128 h_step_hyp_40488 _ h_step_hyp_58584 h_step_hyp_27574 n X _ U φ hU hφ hvol ε hε
  have hUs := hU.1
  obtain ⟨-, -, -, -, -, -, h_step_hyp_15734, -⟩ := hL.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hUs
  have h_step_hyp_63296 : U.ConvexMeasureAlgebraNs U.α := Submodule.subset_span h_step_hyp_15734
  have hα0 : ∀ x, 0 ≤ U.α x := fun x =>
    Real.log_nonneg (by have := polynomial_rings_le_lem_1180 (U.p x); linarith)
  set φ' : X → ℝ := φ + (ε / 2) • U.α with hφ'
  have h_step_hyp_6222 : U.ConvexMeasureAlgebraNs φ' := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ h_step_hyp_63296)
  obtain ⟨E, c, hdom⟩ := h_step_hyp_27574 (n + 1) X U φ' hUs h_step_hyp_6222
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨l, hl⟩ := exists_nat_gt ((c + 1) / (ε / 2))
  have polynomial_rings_eq_lem_148 : (c : ℝ) + 1 ≤ l * (ε / 2) := ((div_lt_iff₀ hε2).1 hl).le
  have h_lt_hyp_852 : (0 : ℝ) < l := lt_of_le_of_lt (by positivity) hl
  have h_ne_zero_hyp_608 : 0 < l := by exact_mod_cast h_lt_hyp_852
  obtain ⟨r, W, hW, h_step_hyp_53544⟩ := hdom l
  have key : ∀ D : ℝ, 0 ≤ D → (∀ k : ℕ, 1 ≤ k → (dim (U.core_arithmetic_eq_lem_244 ((k : ℝ) • (l : ℝ) • φ')) : ℝ) ≤
      D * ((k + (n + 1)).choose (n + 1) : ℕ)) → (l : ℝ) ^ (n + 1) * U.convex_measure_eq_lem_7024 φ ≤ D := by
    intro D hD hdim
    obtain ⟨-, hhom, -⟩ := h_step_hyp_40488 n X U φ hU hφ
    rw [← hhom l h_lt_hyp_852]
    refine le_of_forall_lt_imp_le_of_dense fun c' hc' => ?_
    have h_frequently_hyp := (h_step_hyp_18128 n X U ((l : ℝ) • φ) c' hUs (Submodule.smul_mem _ _ hφ)).2 hc' (l * (ε / 2))
      (by positivity)
    refine matrix_linear_le_lem_1016 (n := n) hD ((h_frequently_hyp.and_eventually (eventually_ge_atTop 1)).mono ?_)
    rintro k ⟨hk, schemes_curves_mem_lem_272⟩
    have hw : (k : ℝ) • ((l : ℝ) • φ + ((l : ℝ) * (ε / 2)) • U.α) = (k : ℝ) • (l : ℝ) • φ' := by
      funext x
      simp only [hφ', Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hw] at hk
    calc _ ≤ _ := hk
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdim k schemes_curves_mem_lem_272) (by positivity)
  by_cases h_prod_ne_zero_hyp_6 : W = 0
  · exfalso
    have h0 := key 0 le_rfl fun k hk => ?_
    · have : 0 < (l : ℝ) ^ (n + 1) * U.convex_measure_eq_lem_7024 φ := by positivity
      linarith
    · rw [zero_mul, Nat.cast_nonpos]
      refine finrank_submodule_eq_zero_lem fun σ hσ => ?_
      have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast hk
      obtain ⟨C, hC⟩ := h_step_hyp_53544 k h_lt_hyp_660 σ hσ
      funext x
      by_cases hx : x ∈ U.Ω
      · have hb := hC x hx
        have hsq : cont_measurable_norm_eq_lem W x = 0 := by simp [h_prod_ne_zero_hyp_6, cont_measurable_norm_eq_lem, matrixNormSumDef]
        rw [hsq, mul_zero] at hb
        have hΔ : 0 < ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) := pow_pos (norm_pos_iff.2 (hUs.2.1 x hx)) _
        have h1 : ‖σ x‖ ^ (2 / (k : ℝ)) = 0 := by
          refine le_antisymm ?_ (Real.rpow_nonneg (norm_nonneg _) _)
          by_contra coeff_ne_zero_of_val_lem
          push Not at coeff_ne_zero_of_val_lem
          have := mul_pos coeff_ne_zero_of_val_lem hΔ
          linarith
        rw [Real.rpow_eq_zero (norm_nonneg _) (by positivity)] at h1
        simpa using h1
      · exact hσ.2.1 x hx
  have h_step_hyp_27102 : U.ConvexMeasureAlgebraNs ((l : ℝ) • φ' + (c : ℝ) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ h_step_hyp_6222) (Submodule.smul_mem _ _ h_step_hyp_63296)
  obtain ⟨V, h, C₂, ⟨⟨J, hUV⟩, h', h_step_hyp_61928, h_le_hyp_2900⟩, h_step_hyp_9368, h_step_hyp_20942⟩ :=
    h_step_hyp_58584 (n + 1) r X U ((l : ℝ) • φ' + (c : ℝ) • U.α) W hU h_step_hyp_27102 hW h_prod_ne_zero_hyp_6
  have hVU : ∀ x ∈ V.Ω, x ∈ U.Ω := by
    obtain ⟨-, -, ⟨g, -, h_subset_hyp_188, -⟩, -⟩ := hUV
    intro x hx
    rw [h_subset_hyp_188] at hx
    exact hx.1
  refine ⟨V, l, h_ne_zero_hyp_608, ⟨⟨J, hUV⟩, h', ?_, h_le_hyp_2900⟩, ?_⟩
  · obtain ⟨h_step_hyp_59684, hoff, C, hC⟩ := h_step_hyp_61928
    refine ⟨h_step_hyp_59684, hoff, max C 0, fun x hx => ?_⟩
    have hle : ((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x ≤ ((l : ℝ) • (φ + ε • U.α) - V.α) x := by
      have := mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_148 (hα0 x)
      simp only [hφ', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    calc ‖h' x‖ ^ 2 ≤ C * Real.exp (((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x) := hC x hx
      _ ≤ max C 0 * Real.exp (((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) (le_max_right _ _)
  · have hVs : V.IsMvpolyPolyAbsNeZeroPred2 := hUV.1
    have hdim : ∀ k : ℕ, 1 ≤ k → dim (U.core_arithmetic_eq_lem_244 ((k : ℝ) • (l : ℝ) • φ')) ≤ dim (V.core_arithmetic_eq_lem_244 ((k : ℝ) • V.α)) := by
      intro k hk
      have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast hk
      refine matrix_linear_le_of_mvpoly_poly_lem_48 hL hU hUV (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h_step_hyp_6222)) E k h_step_hyp_9368
        (fun x hx => (h_step_hyp_20942 x hx).1) fun σ hσ => ?_
      obtain ⟨C₁, hC₁⟩ := h_step_hyp_53544 k h_lt_hyp_660 σ hσ
      exact ⟨(max C₁ 0 * C₂) ^ k, fun x hx => matrix_linear_le_lem_1142 hk (norm_nonneg _) (norm_nonneg _)
        (polynomial_rings_le_lem_1180 _) (by have := polynomial_rings_le_lem_1180 (U.p x); linarith) (hC₁ x (hVU x hx)) (h_step_hyp_20942 x hx).2⟩
    have h_card_le_hyp_212 := key V.deg_ne_lem (Nat.cast_nonneg _) fun k hk => by
      have h1 := (hdim k hk).trans ((hL.val_fld_2340 (n + 1) X V hVs).1 k)
      exact_mod_cast h1
    exact_mod_cast h_card_le_hyp_212

end Arithmetic2.MilnorWood.CoreArithmeticNs56
