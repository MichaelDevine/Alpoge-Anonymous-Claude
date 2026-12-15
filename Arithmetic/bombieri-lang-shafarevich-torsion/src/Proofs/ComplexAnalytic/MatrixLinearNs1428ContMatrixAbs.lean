import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsNs994

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

variable {g : ℕ}

private lemma cont_matrix_abs_le_lem (i j : Fin g) : ∃ p : complexAnalyticDef_106 g, ∀ w : complexAnalyticDef_90 g, sym w i j = w p := by
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, fun w => by simp [sym, h]⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, fun w => by simp [sym, h]⟩

private lemma abs_prop_of_cont_matrix_lem {X : Type} [TopologicalSpace X] {n : Type} [Fintype n]
    (M : X → Matrix n n ℝ) (hM : Continuous M) (hS : ∀ x, (M x).IsHermitian) :
    IsOpen {x | (M x).PosDef} := by
  rw [isOpen_iff_mem_nhds]
  intro x0 hx0
  have hc : Continuous fun z : X × (n → ℝ) => z.2 ⬝ᵥ (M z.1 *ᵥ z.2) :=
    continuous_snd.dotProduct ((hM.comp continuous_fst).matrix_mulVec continuous_snd)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ x in 𝓝 x0, ∀ y ∈ sphere (0 : n → ℝ) 1, 0 < y ⬝ᵥ (M x *ᵥ y) := by
    apply (isCompact_sphere (0 : n → ℝ) 1).eventually_forall_of_forall_eventually
    intro y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    have hpos : 0 < y ⬝ᵥ (M x0 *ᵥ y) := by
      simpa using hx0.dotProduct_mulVec_pos hy0
    exact (hc.tendsto (x0, y)).eventually (lt_mem_nhds hpos)
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with x hx
  refine PosDef.of_dotProduct_mulVec_pos (hS x) fun y hy => ?_
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hu : ‖y‖⁻¹ • y ∈ sphere (0 : n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h := hx _ hu
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  have hi : 0 < ‖y‖⁻¹ := inv_pos.mpr hn
  simp only [star_trivial]
  by_contra hq
  replace hq := not_lt.mp hq
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hi hi).le hq]

private lemma complex_analytic_eq_of_matrix_lem_8 {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {l m n o : Type} {A : E → Matrix n l 𝕜} {B : E → Matrix n m 𝕜}
    {C : E → Matrix o l 𝕜} {D : E → Matrix o m 𝕜} (hA : IsAnalyticMatrixMatrixEqPred 𝕜 A s) (hB : IsAnalyticMatrixMatrixEqPred 𝕜 B s)
    (hC : IsAnalyticMatrixMatrixEqPred 𝕜 C s) (hD : IsAnalyticMatrixMatrixEqPred 𝕜 D s) :
    IsAnalyticMatrixMatrixEqPred 𝕜 (fun x => fromBlocks (A x) (B x) (C x) (D x)) s := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa using hA i j
  · simpa using hB i j
  · simpa using hC i j
  · simpa using hD i j

private lemma complex_analytic_eq_of_matrix_lem_32 {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} {A : E → Matrix m n 𝕜} (hA : IsAnalyticMatrixMatrixEqPred 𝕜 A s) :
    IsAnalyticMatrixMatrixEqPred 𝕜 (fun x => -A x) s := fun i j => fun x hx => (hA i j x hx).neg

private lemma complex_analytic_eq_of_matrix_lem_28 {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} {A B : E → Matrix m n 𝕜} (hA : IsAnalyticMatrixMatrixEqPred 𝕜 A s)
    (hB : IsAnalyticMatrixMatrixEqPred 𝕜 B s) : IsAnalyticMatrixMatrixEqPred 𝕜 (fun x => A x + B x) s := fun i j =>
  fun x hx => (hA i j x hx).add (hB i j x hx)

private lemma complex_analytic_eq_of_matrix_lem_36 {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} (A : Matrix m n 𝕜) : IsAnalyticMatrixMatrixEqPred 𝕜 (fun _ : E => A) s :=
  fun _ _ => analyticOnNhd_const

private lemma complex_analytic_eq_lem_256 (s : Set (complexAnalyticDef_90 g)) : IsAnalyticMatrixMatrixEqPred ℂ (fun v : complexAnalyticDef_90 g => sym v) s := by
  intro i j
  obtain ⟨p, hp⟩ := cont_matrix_abs_le_lem (g := g) i j
  simp only [hp]
  exact (ContinuousLinearMap.proj (R := ℂ) p).analyticOnNhd s

private lemma complex_analytic_eq_lem_744 (s : Set (complexAnalyticDef_90 g)) :
    IsAnalyticMatrixMatrixEqPred ℝ (fun v : complexAnalyticDef_90 g => (sym v).map re) s ∧ IsAnalyticMatrixMatrixEqPred ℝ (fun v : complexAnalyticDef_90 g => (sym v).map im) s := by
  constructor <;>
  · intro i j
    obtain ⟨p, hp⟩ := cont_matrix_abs_le_lem (g := g) i j
    simp only [map_apply, hp]
    first
    | exact (reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)).analyticOnNhd s
    | exact (imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)).analyticOnNhd s

private lemma complex_analytic_iff_lem_6 (hJ2 : CoreArithmeticNs820) (v : complexAnalyticDef_90 g) :
    v ∈ ArtinGaloisNs2080 g ↔ ((sym v).map im).PosDef := by
  have hs := ((hJ2 g).2.1 v).2
  exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩

private lemma complex_analytic_eq_lem_580 (γ : IsMultiplicativeSpectrumPoint g) (b : AbelianHeightsNs14 g ℝ) :
    (complexAnalyticDef_136 ℝ γ b).map ofReal = complexAnalyticDef_30 ℂ γ * b.map ofReal * complexAnalyticDef_30 ℂ γ⁻¹ := by
  have mvpoly_poly_submodule_exists_lem_6 : ∀ δ : IsMultiplicativeSpectrumPoint g, (complexAnalyticDef_30 ℝ δ).map ofReal = complexAnalyticDef_30 ℂ δ := fun δ => by
    ext i j
    simp [complexAnalyticDef_30]
  have hm : ∀ M N : AbelianHeightsNs14 g ℝ, (M * N).map ofReal = M.map ofReal * N.map ofReal :=
    fun M N => Matrix.map_mul (f := ofRealHom)
  simp only [complexAnalyticDef_136, hm, mvpoly_poly_submodule_exists_lem_6]

private lemma complex_analytic_eq_lem_456 (γ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_30 ℂ γ⁻¹ * complexAnalyticDef_30 ℂ γ = 1 := by
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have h2 : complexAnalyticDef_30 ℂ γ⁻¹ * complexAnalyticDef_30 ℂ γ = ((γ⁻¹).1 * γ.1).map (Int.castRingHom ℂ) :=
    (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  rw [h2, h1]
  simp

theorem abs_eq_lem_268 : core_arithmetic_eq_lem_11398 := by
  intro val_fld_4958 hJ1 hJ2 g
  refine ⟨?_, ?_, fun γ => ⟨?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩⟩
  ·
    have h_closed_hyp_32 : ArtinGaloisNs2080 g = {v : complexAnalyticDef_90 g | ((sym v).map im).PosDef} :=
      Set.ext fun v => complex_analytic_iff_lem_6 hJ2 v
    rw [h_closed_hyp_32]
    refine abs_prop_of_cont_matrix_lem _ ?_ fun v => ?_
    · refine continuous_pi fun i => continuous_pi fun j => ?_
      obtain ⟨p, hp⟩ := cont_matrix_abs_le_lem (g := g) i j
      simp only [map_apply, hp]
      exact continuous_im.comp (continuous_apply p)
    · refine IsHermitian.ext fun i j => ?_
      simp only [star_trivial, map_apply]
      rw [((hJ2 g).2.1 v).2.apply i j]
  ·
    obtain ⟨hmul, -, hinv⟩ := val_fld_4958 ℝ (complexAnalyticDef_90 g) (ArtinGaloisNs2080 g)
    obtain ⟨core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩ := complex_analytic_eq_lem_744 (g := g) (ArtinGaloisNs2080 g)
    have hY : IsAnalyticMatrixMatrixEqPred ℝ (fun v : complexAnalyticDef_90 g => ((sym v).map im)⁻¹) (ArtinGaloisNs2080 g) :=
      (hinv _ _ core_arithmetic_eq_of_has_deriv_lem).2.2 fun v core_arithmetic_eq_lem_15176 => ((complex_analytic_iff_lem_6 hJ2 v).1 core_arithmetic_eq_lem_15176).det_pos.ne'
    have hXY := (hmul _ _ _ _ _ core_arithmetic_eq_of_has_deriv_lem_2 hY).1
    have h_eq_hyp_8966 := (hmul _ _ _ _ _ hXY core_arithmetic_eq_of_has_deriv_lem_2).1
    have hYX := (hmul _ _ _ _ _ hY core_arithmetic_eq_of_has_deriv_lem_2).1
    exact complex_analytic_eq_of_matrix_lem_8 hXY (complex_analytic_eq_of_matrix_lem_32 (complex_analytic_eq_of_matrix_lem_28 core_arithmetic_eq_of_has_deriv_lem h_eq_hyp_8966)) hY (complex_analytic_eq_of_matrix_lem_32 hYX)
  ·
    obtain ⟨hmul, -, hinv⟩ := val_fld_4958 ℂ (complexAnalyticDef_90 g) (ArtinGaloisNs2080 g)
    have hs := complex_analytic_eq_lem_256 (g := g) (ArtinGaloisNs2080 g)
    have hden : IsAnalyticMatrixMatrixEqPred ℂ (fun v : complexAnalyticDef_90 g => den γ.1 (sym v)) (ArtinGaloisNs2080 g) :=
      complex_analytic_eq_of_matrix_lem_28 (hmul _ _ _ _ _ (complex_analytic_eq_of_matrix_lem_36 _) hs).1 (complex_analytic_eq_of_matrix_lem_36 _)
    have h_step_hyp_11768 : IsAnalyticMatrixMatrixEqPred ℂ (fun v : complexAnalyticDef_90 g => (den γ.1 (sym v))⁻¹) (ArtinGaloisNs2080 g) :=
      (hinv _ _ hden).2.2 fun v core_arithmetic_eq_lem_15176 => ((hJ2 g).2.2.2 γ v core_arithmetic_eq_lem_15176).1
    have hnum : IsAnalyticMatrixMatrixEqPred ℂ (fun v : complexAnalyticDef_90 g =>
        (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v + (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂)
        (ArtinGaloisNs2080 g) :=
      complex_analytic_eq_of_matrix_lem_28 (hmul _ _ _ _ _ (complex_analytic_eq_of_matrix_lem_36 _) hs).1 (complex_analytic_eq_of_matrix_lem_36 _)
    have hact := (hmul _ _ _ _ _ hnum h_step_hyp_11768).1
    exact AnalyticOnNhd.pi fun p => hact p.1.1 p.1.2
  ·
    obtain ⟨hd, hmem, heq, -⟩ := (hJ2 g).2.2.2 γ v core_arithmetic_eq_lem_15176
    have hτ : sym v ∈ absDef_314 g := core_arithmetic_eq_lem_15176
    have hτ' : sym (complexAnalyticDef_36 γ v) ∈ absDef_314 g := hmem
    have hcx := (hJ1 g _ hτ).1
    obtain ⟨h_eq_hyp_8606, -, hinj⟩ := hJ1 g _ hτ'
    set P := fromRows (sym v) (1 : ArtinGaloisNs1088 g)
    set P' := fromRows (sym (complexAnalyticDef_36 γ v)) (1 : ArtinGaloisNs1088 g)
    set d := den γ.1 (sym v)
    have h_diff_on_diff_hyp_6 : d * d⁻¹ = 1 := mul_nonsing_inv d (isUnit_iff_ne_zero.mpr hd)
    have hP' : P' = complexAnalyticDef_30 ℂ γ * P * d⁻¹ := by
      rw [heq, Matrix.mul_assoc, h_diff_on_diff_hyp_6, Matrix.mul_one]
    have combinatoricsGraphDef_90 : (complexAnalyticDef_136 ℝ γ (IsAbsExistsPred380 v)).map ofReal * P' = I • P' := by
      rw [complex_analytic_eq_lem_580, hP']
      calc complexAnalyticDef_30 ℂ γ * (IsAbsExistsPred380 v).map ofReal * complexAnalyticDef_30 ℂ γ⁻¹ * (complexAnalyticDef_30 ℂ γ * P * d⁻¹)
          = complexAnalyticDef_30 ℂ γ * ((MatrixLinearNs1444 (sym v)).map ofReal * P) * d⁻¹ := by
            simp only [IsAbsExistsPred380, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (complexAnalyticDef_30 ℂ γ⁻¹), complex_analytic_eq_lem_456, Matrix.one_mul]
        _ = I • (complexAnalyticDef_30 ℂ γ * P * d⁻¹) := by
            rw [hcx, Matrix.mul_smul, Matrix.smul_mul]
    symm
    rw [← sub_eq_zero]
    apply hinj
    have h_eq_hyp_2738 : (IsAbsExistsPred380 (complexAnalyticDef_36 γ v)).map ofReal * P' = I • P' := h_eq_hyp_8606
    rw [Matrix.map_sub, Matrix.sub_mul, combinatoricsGraphDef_90, h_eq_hyp_2738, sub_self]
    exact fun a b => ofReal_sub a b

end MatrixLinearNs2372.MatrixLinearNs1428
