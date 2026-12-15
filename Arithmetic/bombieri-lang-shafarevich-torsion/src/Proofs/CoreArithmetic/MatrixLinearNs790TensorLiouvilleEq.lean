import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs790CombinatoricsGraphNs6
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs790
open Matrix Complex

variable {ι : Type} [Fintype ι]

private lemma tensor_liouville_eq_lem_242 (s t : ℝ) : complexAnalyticDef_42 (s + t) = complexAnalyticDef_42 s * complexAnalyticDef_42 t := by
  unfold complexAnalyticDef_42; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma core_arithmetic_eq_lem_8002 (t : ℝ) (k : ℤ) : complexAnalyticDef_42 (t + k) = complexAnalyticDef_42 t := by
  rw [tensor_liouville_eq_lem_242]
  have : complexAnalyticDef_42 k = 1 := by
    unfold complexAnalyticDef_42
    rw [← Complex.exp_int_mul_two_pi_mul_I k]; congr 1; push_cast; ring
  rw [this, mul_one]

private lemma matrix_eq_lem_920 (t : ℝ) : complexAnalyticDef_42 (-t) * complexAnalyticDef_42 t = 1 := by
  rw [← tensor_liouville_eq_lem_242, neg_add_cancel]; unfold complexAnalyticDef_42; simp

private lemma matrix_linear_eq_of_matrix_lem_854 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    artinGaloisDef_26 E (x + y) z = artinGaloisDef_26 E x z + artinGaloisDef_26 E y z := by
  simp [artinGaloisDef_26, add_dotProduct]

private lemma matrix_linear_eq_of_matrix_lem_1306 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    artinGaloisDef_26 E x (y + z) = artinGaloisDef_26 E x y + artinGaloisDef_26 E x z := by
  simp [artinGaloisDef_26, mulVec_add, dotProduct_add]

private lemma core_arithmetic_eq_of_matrix_lem_778 (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    artinGaloisDef_26 E (c • x) y = c * artinGaloisDef_26 E x y := by
  simp [artinGaloisDef_26, smul_dotProduct]

private lemma core_arithmetic_eq_of_matrix_lem_320 (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    artinGaloisDef_26 E x (c • y) = c * artinGaloisDef_26 E x y := by
  simp [artinGaloisDef_26, mulVec_smul, dotProduct_smul]

private lemma matrix_linear_eq_of_matrix_lem_992 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : artinGaloisDef_26 E x y = -artinGaloisDef_26 E y x := by
  unfold artinGaloisDef_26
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, ← transpose_map, hE,
    Matrix.map_neg _ (fun a => Int.cast_neg a), neg_mulVec, dotProduct_neg]

private lemma core_arithmetic_eq_of_matrix_lem_220 (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    artinGaloisDef_26 E (artinGaloisDef_98 a) (artinGaloisDef_98 b) = ((a ⬝ᵥ (E *ᵥ b) : ℤ) : ℝ) := by
  simp [artinGaloisDef_26, artinGaloisDef_98, dotProduct, mulVec]

private lemma core_arithmetic_eq_of_matrix_lem_716 {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : SchemesCurvesNs116 E (artinGaloisDef_98 a) θ = s • θ) (q : ι → ℝ) :
    θ (q + artinGaloisDef_98 a) = s * complexAnalyticDef_42 (-artinGaloisDef_26 E (artinGaloisDef_98 a) q / 2) * θ q := by
  have h := congrFun hs q
  simp only [SchemesCurvesNs116, Pi.smul_apply, smul_eq_mul] at h
  rw [neg_div]
  linear_combination complexAnalyticDef_42 (-(artinGaloisDef_26 E (artinGaloisDef_98 a) q / 2)) * h - θ (q + artinGaloisDef_98 a) * matrix_eq_lem_920 (artinGaloisDef_26 E (artinGaloisDef_98 a) q / 2)

private lemma core_arithmetic_eq_of_matrix_lem_528 (hA : CombinatoricsGraphNs6) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : CoreArithmeticNs1748 E J θ) (μ : ι → ℤ) (p : ι → ℝ) :
    θ (p + (2 : ℝ) • artinGaloisDef_98 μ) = complexAnalyticDef_42 (-artinGaloisDef_26 E (artinGaloisDef_98 μ) p) * θ p := by
  have hT : SchemesCurvesNs116 E (artinGaloisDef_98 μ) (SchemesCurvesNs116 E (artinGaloisDef_98 μ) θ) = θ := by
    rcases hθ.convex_measure_exists_lem_240 μ with h | h <;> rw [h]
    · exact h
    · have : SchemesCurvesNs116 E (artinGaloisDef_98 μ) (-θ) = -SchemesCurvesNs116 E (artinGaloisDef_98 μ) θ := by funext x; simp [SchemesCurvesNs116]
      rw [this, h, neg_neg]
  have h1 := (hA ι E J).1 (artinGaloisDef_98 μ) (artinGaloisDef_98 μ) θ
  have h0 : artinGaloisDef_26 E (artinGaloisDef_98 μ) (artinGaloisDef_98 μ) = 0 := by
    have := matrix_linear_eq_of_matrix_lem_992 hθ.matrix_linear_eq_of_mvpoly_poly_lem_274.mvpolyPolySumDef_28 (artinGaloisDef_98 μ) (artinGaloisDef_98 μ); linarith
  rw [hT, h0, zero_div, show complexAnalyticDef_42 0 = 1 by unfold complexAnalyticDef_42; simp, one_smul] at h1
  have h3 := congrFun h1 p
  simp only [SchemesCurvesNs116] at h3
  rw [matrix_linear_eq_of_matrix_lem_854, show (artinGaloisDef_26 E (artinGaloisDef_98 μ) p + artinGaloisDef_26 E (artinGaloisDef_98 μ) p) / 2 = artinGaloisDef_26 E (artinGaloisDef_98 μ) p by ring] at h3
  rw [two_smul, h3, ← mul_assoc, matrix_eq_lem_920, one_mul]

omit [Fintype ι] in
private lemma zmod_eq_lem_336 (N : ℕ) (hN : 0 < N) (a : ι → ℤ) :
    ∃ c : ι → ℤ, ∀ i, (((zmodZmodDef N a i).val : ℕ) : ℤ) = a i + 2 * (N : ℤ) ^ 2 * c i := by
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  refine ⟨fun i => -(a i / (2 * (N : ℤ) ^ 2)), fun i => ?_⟩
  simp only [zmodZmodDef]
  rw [ZMod.val_intCast]
  push_cast
  linear_combination Int.emod_add_mul_ediv (a i) (2 * (N : ℤ) ^ 2)

private lemma core_arithmetic_eq_of_matrix_lem_346 (hA : CombinatoricsGraphNs6) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : CoreArithmeticNs1748 E J θ) (N : ℕ) (hN : 0 < N) (a b matrix_deriv_coeff_eq_lem IsCoreArithmeticLtPred24 : ι → ℤ) :
    SchemesCurvesNs116 E (matrix_linear_exists_lem N (a + (2 * (N : ℤ) ^ 2) • matrix_deriv_coeff_eq_lem)) θ (matrix_linear_exists_lem N (b + (2 * (N : ℤ) ^ 2) • IsCoreArithmeticLtPred24)) =
      SchemesCurvesNs116 E (matrix_linear_exists_lem N a) θ (matrix_linear_exists_lem N b) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hx : ∀ u c : ι → ℤ,
      matrix_linear_exists_lem N (u + (2 * (N : ℤ) ^ 2) • c) = (N : ℝ)⁻¹ • artinGaloisDef_98 u + (2 * N : ℝ) • artinGaloisDef_98 c := by
    intro u c; funext i; simp [matrix_linear_exists_lem, artinGaloisDef_98]; field_simp
  have hf : ∀ u : ι → ℤ, matrix_linear_exists_lem N u = (N : ℝ)⁻¹ • artinGaloisDef_98 u := by
    intro u; funext i; simp [matrix_linear_exists_lem, artinGaloisDef_98, div_eq_inv_mul]
  set μ : ι → ℤ := fun i => N * (matrix_deriv_coeff_eq_lem i + IsCoreArithmeticLtPred24 i)
  have hμ : artinGaloisDef_98 μ = (N : ℝ) • (artinGaloisDef_98 matrix_deriv_coeff_eq_lem + artinGaloisDef_98 IsCoreArithmeticLtPred24) := by funext i; simp [μ, artinGaloisDef_98]
  have h_step_hyp_24144 : (N : ℝ)⁻¹ • artinGaloisDef_98 b + (2 * N : ℝ) • artinGaloisDef_98 IsCoreArithmeticLtPred24 + ((N : ℝ)⁻¹ • artinGaloisDef_98 a + (2 * N : ℝ) • artinGaloisDef_98 matrix_deriv_coeff_eq_lem)
      = ((N : ℝ)⁻¹ • artinGaloisDef_98 b + (N : ℝ)⁻¹ • artinGaloisDef_98 a) + (2 : ℝ) • artinGaloisDef_98 μ := by
    rw [hμ]; funext i; simp; ring
  rw [hx, hx, hf, hf]
  simp only [SchemesCurvesNs116]
  rw [h_step_hyp_24144, core_arithmetic_eq_of_matrix_lem_528 hA hθ, ← mul_assoc]
  congr 1
  conv_rhs => rw [← core_arithmetic_eq_lem_8002 _ (a ⬝ᵥ (E *ᵥ IsCoreArithmeticLtPred24) + 2 * (N : ℤ) ^ 2 * (matrix_deriv_coeff_eq_lem ⬝ᵥ (E *ᵥ IsCoreArithmeticLtPred24))
    - matrix_deriv_coeff_eq_lem ⬝ᵥ (E *ᵥ a) - IsCoreArithmeticLtPred24 ⬝ᵥ (E *ᵥ b) - IsCoreArithmeticLtPred24 ⬝ᵥ (E *ᵥ a))]
  rw [← tensor_liouville_eq_lem_242, hμ]
  congr 1
  simp only [matrix_linear_eq_of_matrix_lem_854, matrix_linear_eq_of_matrix_lem_1306, core_arithmetic_eq_of_matrix_lem_778, core_arithmetic_eq_of_matrix_lem_320, core_arithmetic_eq_of_matrix_lem_220]
  push_cast
  field_simp
  ring

private lemma core_arithmetic_eq_of_matrix_lem_788 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : SchemesCurvesNs116 E (artinGaloisDef_98 a) θ = s • θ) (p y : ι → ℝ) (k : ℤ) (hk : artinGaloisDef_26 E y (artinGaloisDef_98 a) = k) :
    SchemesCurvesNs116 E y θ (p + artinGaloisDef_98 a) = s * complexAnalyticDef_42 (-artinGaloisDef_26 E (artinGaloisDef_98 a) p / 2) * SchemesCurvesNs116 E y θ p := by
  simp only [SchemesCurvesNs116]
  rw [add_right_comm, core_arithmetic_eq_of_matrix_lem_716 hs]
  have key : complexAnalyticDef_42 (artinGaloisDef_26 E y (p + artinGaloisDef_98 a) / 2) * complexAnalyticDef_42 (-artinGaloisDef_26 E (artinGaloisDef_98 a) (p + y) / 2)
      = complexAnalyticDef_42 (-artinGaloisDef_26 E (artinGaloisDef_98 a) p / 2) * complexAnalyticDef_42 (artinGaloisDef_26 E y p / 2) := by
    conv_rhs => rw [← tensor_liouville_eq_lem_242, ← core_arithmetic_eq_lem_8002 _ k]
    rw [← tensor_liouville_eq_lem_242]; congr 1
    rw [matrix_linear_eq_of_matrix_lem_1306, matrix_linear_eq_of_matrix_lem_1306, matrix_linear_eq_of_matrix_lem_992 hE (artinGaloisDef_98 a) y, hk]; ring
  linear_combination (s * θ (p + y)) * key

theorem IsComplexAnalyticEqPred178 : CombinatoricsGraphNs6 → MatrixStruct112 := by
  intro hA ι _ _ E J θ hθ
  refine ⟨fun N hN a b => ?_, fun L p a ha => ?_, fun L N' y hN' hL hy => ?_⟩
  · obtain ⟨matrix_deriv_coeff_eq_lem, hca⟩ := zmod_eq_lem_336 N hN a
    obtain ⟨IsCoreArithmeticLtPred24, hcb⟩ := zmod_eq_lem_336 N hN b
    have matrix_linear_eq_lem_13958 : (fun i => (((zmodZmodDef N a i).val : ℕ) : ℤ)) = a + (2 * (N : ℤ) ^ 2) • matrix_deriv_coeff_eq_lem := by
      funext i; simp [hca i]
    have artin_galois_le_lem_2990 : (fun i => (((zmodZmodDef N b i).val : ℕ) : ℤ)) = b + (2 * (N : ℤ) ^ 2) • IsCoreArithmeticLtPred24 := by
      funext i; simp [hcb i]
    simp only [MatrixLinearNs1182]
    rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990]
    exact core_arithmetic_eq_of_matrix_lem_346 hA hθ N hN a b matrix_deriv_coeff_eq_lem IsCoreArithmeticLtPred24
  · rcases hθ.convex_measure_exists_lem_240 a with h | h
    · refine ⟨1 * complexAnalyticDef_42 (-artinGaloisDef_26 E (artinGaloisDef_98 a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact core_arithmetic_eq_of_matrix_lem_788 hθ.matrix_linear_eq_of_mvpoly_poly_lem_274.mvpolyPolySumDef_28 (by rw [h, one_smul]) p y k hk
    · refine ⟨-1 * complexAnalyticDef_42 (-artinGaloisDef_26 E (artinGaloisDef_98 a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact core_arithmetic_eq_of_matrix_lem_788 hθ.matrix_linear_eq_of_mvpoly_poly_lem_274.mvpolyPolySumDef_28 (by rw [h, neg_one_smul]) p y k hk
  · have h_step_hyp_336 : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hθ.matrix_linear_eq_of_mvpoly_poly_lem_274.threeSiteGhzOrWittVar
    have hR : E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ) = 1 := by
      have h := congrArg (Int.castRingHom ℝ).mapMatrix h_step_hyp_336
      rwa [map_mul, map_one] at h
    have hz : ∀ j, ∃ z : ℤ, artinGaloisDef_26 E y (artinGaloisDef_98 (N' • Pi.single j 1)) = z := fun j => hy _ (hL _)
    choose z hz using hz
    have core_arithmetic_eq_lem_15176 : (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ)) = artinGaloisDef_98 z := by
      funext j
      have hs : artinGaloisDef_98 (N' • Pi.single j 1 : ι → ℤ) = (N' : ℝ) • Pi.single j 1 := by
        funext i; simp [artinGaloisDef_98, Pi.single_apply]
      rw [Pi.smul_apply, smul_eq_mul]
      simp only [artinGaloisDef_98] at hz ⊢
      rw [← hz j]
      change _ = artinGaloisDef_26 E y (artinGaloisDef_98 (N' • Pi.single j 1 : ι → ℤ))
      rw [hs, core_arithmetic_eq_of_matrix_lem_320]
      unfold artinGaloisDef_26
      rw [dotProduct_mulVec, dotProduct_single, mul_one]
    refine ⟨vecMul z E⁻¹, ?_⟩
    have hy' : (N' : ℝ) • y = artinGaloisDef_98 (vecMul z E⁻¹) := by
      calc (N' : ℝ) • y
          = (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [hR, vecMul_one]
        _ = vecMul ((N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ))) ((E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [← vecMul_vecMul, smul_vecMul]
        _ = artinGaloisDef_98 (vecMul z E⁻¹) := by
            rw [core_arithmetic_eq_lem_15176]; funext k; simp [artinGaloisDef_98, vecMul, dotProduct]
    have h_ne_zero_hyp_1820 : (N' : ℝ) ≠ 0 := by positivity
    funext i
    have := congrFun hy' i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp only [matrix_linear_exists_lem]
    rw [← show (artinGaloisDef_98 (vecMul z E⁻¹)) i = ((vecMul z E⁻¹ i : ℤ) : ℝ) from rfl, ← this]
    field_simp

end MatrixLinearNs790
