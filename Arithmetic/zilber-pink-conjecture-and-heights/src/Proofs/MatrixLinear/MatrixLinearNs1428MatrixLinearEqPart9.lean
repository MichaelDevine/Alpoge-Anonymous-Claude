import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsNs994

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

variable {g : ℕ}

private lemma matrix_linear_eq_of_matrix_lem_1016 {n : Type} [Fintype n] (Y : Matrix n n ℝ) (w : n → ℂ) :
    (star w ⬝ᵥ (Y.map ofReal *ᵥ w)).re =
      (fun i => (w i).re) ⬝ᵥ (Y *ᵥ fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ (Y *ᵥ fun i => (w i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, map_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

private lemma matrix_linear_lt_of_matrix_lem_18 {n : Type} [Fintype n] {Y : Matrix n n ℝ} (hY : Y.PosDef) {w : n → ℂ}
    (hw : w ≠ 0) : 0 < (star w ⬝ᵥ (Y.map ofReal *ᵥ w)).re := by
  rw [matrix_linear_eq_of_matrix_lem_1016]
  have key : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (Y *ᵥ x) ∧ (x ≠ 0 → 0 < x ⬝ᵥ (Y *ᵥ x)) := fun x => by
    have h := hY.dotProduct_mulVec_pos (x := x)
    simp only [star_trivial] at h
    refine ⟨?_, h⟩
    by_cases hx : x = 0
    · simp [hx]
    · exact (h hx).le
  by_cases ha : (fun i => (w i).re) = 0
  · have hb : (fun i => (w i).im) ≠ 0 := by
      intro hb
      apply hw
      funext i
      exact Complex.ext (congrFun ha i) (congrFun hb i)
    exact add_pos_of_nonneg_of_pos (key _).1 ((key _).2 hb)
  · exact add_pos_of_pos_of_nonneg ((key _).2 ha) (key _).1

private lemma matrix_linear_prop_of_matrix_lem_146 {n : Type} [Fintype n] {Z : Matrix n n ℝ} (IsConvexMeasureExistsPred82 : Zᵀ = Z)
    (h : ∀ w : n → ℂ, w ≠ 0 → 0 < (star w ⬝ᵥ (Z.map ofReal *ᵥ w)).re) : Z.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, IsConvexMeasureExistsPred82]
  · have hw : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0
      apply hx
      funext i
      simpa using congrFun h0 i
    have := h _ hw
    rw [matrix_linear_eq_of_matrix_lem_1016] at this
    simpa using this

private lemma matrix_linear_eq_lem_4532 (γ : AbelianHeightsNs14 g ℤ) (τ : ArtinGaloisNs1088 g) :
    γ.map (Int.cast : ℤ → ℂ) * fromRows τ (1 : ArtinGaloisNs1088 g) =
      fromRows ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂)
        (den γ τ) := by
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map (Int.cast : ℤ → ℂ))]
  rw [fromBlocks_mul_fromRows, mul_one, mul_one, den]

private lemma matrix_linear_eq_lem_3178 (γ : IsMultiplicativeSpectrumPoint g) :
    (complexAnalyticDef_30 ℂ γ).toBlocks₂₁ᵀ * (complexAnalyticDef_30 ℂ γ).toBlocks₁₁ = (complexAnalyticDef_30 ℂ γ).toBlocks₁₁ᵀ * (complexAnalyticDef_30 ℂ γ).toBlocks₂₁ ∧
    (complexAnalyticDef_30 ℂ γ).toBlocks₁₁ᵀ * (complexAnalyticDef_30 ℂ γ).toBlocks₂₂ - (complexAnalyticDef_30 ℂ γ).toBlocks₂₁ᵀ * (complexAnalyticDef_30 ℂ γ).toBlocks₁₂ = 1 ∧
    (complexAnalyticDef_30 ℂ γ).toBlocks₂₂ᵀ * (complexAnalyticDef_30 ℂ γ).toBlocks₁₂ = (complexAnalyticDef_30 ℂ γ).toBlocks₁₂ᵀ * (complexAnalyticDef_30 ℂ γ).toBlocks₂₂ := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, transpose_map] at h
  have matrix_eq_zero_lem_168 : (J (Fin g) ℤ).map (Int.castRingHom ℂ) = fromBlocks 0 (-1) 1 0 := by
    simp only [J, fromBlocks_map]
    congr 1 <;> ext i j <;> simp [one_apply, apply_ite]
  have hM : γ.1.map (Int.castRingHom ℂ) = fromBlocks (complexAnalyticDef_30 ℂ γ).toBlocks₁₁ (complexAnalyticDef_30 ℂ γ).toBlocks₁₂
      (complexAnalyticDef_30 ℂ γ).toBlocks₂₁ (complexAnalyticDef_30 ℂ γ).toBlocks₂₂ := (fromBlocks_toBlocks _).symm
  rw [matrix_eq_zero_lem_168, hM, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj] at h
  obtain ⟨h1, h2, -, h4⟩ := h
  simp only [mul_zero, mul_one, zero_add, add_zero, mul_neg, neg_mul, ← sub_eq_add_neg] at h1 h2 h4
  exact ⟨sub_eq_zero.mp h1, by rw [← neg_sub, h2, neg_neg], sub_eq_zero.mp h4⟩

private lemma matrix_linear_eq_of_matrix_lem_1052 {m n : Type} (N : Matrix m n ℂ) (h : ∀ i k, star (N i k) = N i k) :
    Nᴴ = Nᵀ := by
  ext i k
  simp [conjTranspose_apply, h]

private lemma matrix_linear_eq_of_matrix_lem_142 {σ : ArtinGaloisNs1088 g} (hσ : σᵀ = σ) :
    σ - σᴴ = (2 * I) • (σ.map im).map ofReal := by
  ext i k
  have hik : σ k i = σ i k := by simpa using congrFun (congrFun hσ i) k
  apply Complex.ext
  · simp [conjTranspose_apply, hik]
  · simp [conjTranspose_apply, hik]
    ring

private lemma det_ne_zero_lem_158 (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    (den γ.1 τ).det ≠ 0 ∧ arithmeticAction γ.1 τ ∈ absDef_314 g ∧
      complexAnalyticDef_30 ℂ γ * fromRows τ (1 : ArtinGaloisNs1088 g) = fromRows (arithmeticAction γ.1 τ) (1 : ArtinGaloisNs1088 g) * den γ.1 τ := by
  obtain ⟨hCA, hAD, h_step_hyp_40508⟩ := matrix_linear_eq_lem_3178 γ
  have hDA : (complexAnalyticDef_30 ℂ γ).toBlocks₂₂ᵀ * (complexAnalyticDef_30 ℂ γ).toBlocks₁₁ -
      (complexAnalyticDef_30 ℂ γ).toBlocks₁₂ᵀ * (complexAnalyticDef_30 ℂ γ).toBlocks₂₁ = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have h_eq_hyp_6764 : ∀ i k, star (complexAnalyticDef_30 ℂ γ i k) = complexAnalyticDef_30 ℂ γ i k := fun i k => by simp [complexAnalyticDef_30]
  have ha := matrix_linear_eq_of_matrix_lem_1052 (complexAnalyticDef_30 ℂ γ).toBlocks₁₁ fun i k => h_eq_hyp_6764 _ _
  have hb := matrix_linear_eq_of_matrix_lem_1052 (complexAnalyticDef_30 ℂ γ).toBlocks₁₂ fun i k => h_eq_hyp_6764 _ _
  have hc := matrix_linear_eq_of_matrix_lem_1052 (complexAnalyticDef_30 ℂ γ).toBlocks₂₁ fun i k => h_eq_hyp_6764 _ _
  have hd := matrix_linear_eq_of_matrix_lem_1052 (complexAnalyticDef_30 ℂ γ).toBlocks₂₂ fun i k => h_eq_hyp_6764 _ _
  set a := (complexAnalyticDef_30 ℂ γ).toBlocks₁₁
  set b := (complexAnalyticDef_30 ℂ γ).toBlocks₁₂
  set c := (complexAnalyticDef_30 ℂ γ).toBlocks₂₁
  set d := (complexAnalyticDef_30 ℂ γ).toBlocks₂₂
  have hj : den γ.1 τ = c * τ + d := rfl
  have hact : arithmeticAction γ.1 τ = (a * τ + b) * (den γ.1 τ)⁻¹ := rfl
  set X := a * τ + b with hX
  set j := den γ.1 τ
  have h_step_hyp_60502 : τᵀ = τ := hτ.1
  have hY : (τ.map im).PosDef := hτ.2
  have CoreArithmeticNs3744 : jᵀ * X = Xᵀ * j := by
    have e : jᵀ * X - Xᵀ * j = τ * (cᵀ * a - aᵀ * c) * τ + τ * (cᵀ * b - aᵀ * d) +
        (dᵀ * a - bᵀ * c) * τ + (dᵀ * b - bᵀ * d) := by
      rw [hj, hX]
      simp only [transpose_add, transpose_mul, h_step_hyp_60502]
      noncomm_ring
    rw [hCA, sub_self, ← neg_sub (aᵀ * d), hAD, hDA, h_step_hyp_40508, sub_self] at e
    simpa [sub_eq_zero] using e
  have E2 : jᴴ * X - Xᴴ * j = (2 * I) • (τ.map im).map ofReal := by
    have e : jᴴ * X - Xᴴ * j = τᴴ * (cᵀ * a - aᵀ * c) * τ + τᴴ * (cᵀ * b - aᵀ * d) +
        (dᵀ * a - bᵀ * c) * τ + (dᵀ * b - bᵀ * d) := by
      rw [hj, hX]
      simp only [conjTranspose_add, conjTranspose_mul, ha, hb, hc, hd]
      noncomm_ring
    rw [hCA, sub_self, ← neg_sub (aᵀ * d), hAD, hDA, h_step_hyp_40508, sub_self] at e
    rw [e, ← matrix_linear_eq_of_matrix_lem_142 h_step_hyp_60502]
    noncomm_ring
  have hinj : ∀ w, j *ᵥ w = 0 → w = 0 := by
    intro w hw
    by_contra coeff_ne_zero_of_val_lem
    have hpos := matrix_linear_lt_of_matrix_lem_18 hY coeff_ne_zero_of_val_lem
    have h0 : star w ⬝ᵥ ((jᴴ * X - Xᴴ * j) *ᵥ w) = 0 := by
      rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, hw, mulVec_zero,
        dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, hw, star_zero, zero_dotProduct]
    rw [E2, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · simp at h
    · rw [h] at hpos
      simp at hpos
  have diff_det_eq_of_matrix_lem_6 : j.det ≠ 0 := by
    intro h
    obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩ := exists_mulVec_eq_zero_iff.mpr h
    exact core_arithmetic_eq_lem_15176 (hinj v abs_sum_le_lem_246)
  have hu : IsUnit j.det := isUnit_iff_ne_zero.mpr diff_det_eq_of_matrix_lem_6
  have h_step_hyp_45132 : j * j⁻¹ = 1 := mul_nonsing_inv j hu
  have hKj : j⁻¹ * j = 1 := nonsing_inv_mul j hu
  have hsym : (X * j⁻¹)ᵀ = X * j⁻¹ := by
    calc (X * j⁻¹)ᵀ = (j⁻¹)ᵀ * (Xᵀ * j) * j⁻¹ := by
          rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, h_step_hyp_45132, mul_one]
      _ = (j * j⁻¹)ᵀ * X * j⁻¹ := by
          rw [← CoreArithmeticNs3744, transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = X * j⁻¹ := by rw [h_step_hyp_45132, transpose_one, one_mul]
  have e1 : (j⁻¹)ᴴ * (jᴴ * X) * j⁻¹ = X * j⁻¹ := by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, h_step_hyp_45132, conjTranspose_one, one_mul]
  have e2 : (j⁻¹)ᴴ * (Xᴴ * j) * j⁻¹ = (X * j⁻¹)ᴴ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h_step_hyp_45132, mul_one, conjTranspose_mul]
  have IsConvexMeasureExistsPred82 : ((X * j⁻¹).map im).map ofReal = (j⁻¹)ᴴ * (τ.map im).map ofReal * j⁻¹ := by
    have h2 : (2 * I : ℂ) ≠ 0 := by simp
    apply smul_right_injective _ h2
    simp only
    rw [← matrix_linear_eq_of_matrix_lem_142 hsym, ← e2, ← e1, ← Matrix.sub_mul, ← Matrix.mul_sub, E2,
      Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨diff_det_eq_of_matrix_lem_6, ⟨?_, ?_⟩, ?_⟩
  · rw [hact]
    exact hsym
  · rw [hact]
    refine matrix_linear_prop_of_matrix_lem_146 (by rw [← transpose_map, hsym]) fun w hw => ?_
    have h_le_hyp_13050 : j⁻¹ *ᵥ w ≠ 0 := by
      intro h0
      apply hw
      rw [← one_mulVec w, ← h_step_hyp_45132, ← mulVec_mulVec, h0, mulVec_zero]
    rw [IsConvexMeasureExistsPred82, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    exact matrix_linear_lt_of_matrix_lem_18 hY h_le_hyp_13050
  · rw [hact, fromRows_mul, Matrix.mul_assoc, hKj, mul_one, one_mul]
    exact matrix_linear_eq_lem_4532 γ.1 τ

private lemma core_arithmetic_eq_lem_24950 (γ γ' : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (γ' * γ).1 τ = arithmeticAction γ'.1 (arithmeticAction γ.1 τ) := by
  obtain ⟨core_arithmetic_eq_lem_3242, hs1, he1⟩ := det_ne_zero_lem_158 γ hτ
  obtain ⟨has_deriv_eq_lem_62, -, matrix_linear_eq_lem_6442⟩ := det_ne_zero_lem_158 γ' hs1
  have hmul : complexAnalyticDef_30 ℂ (γ' * γ) = complexAnalyticDef_30 ℂ γ' * complexAnalyticDef_30 ℂ γ :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  have key : complexAnalyticDef_30 ℂ (γ' * γ) * fromRows τ (1 : ArtinGaloisNs1088 g) =
      fromRows (arithmeticAction γ'.1 (arithmeticAction γ.1 τ) * (den γ'.1 (arithmeticAction γ.1 τ) * den γ.1 τ))
        (den γ'.1 (arithmeticAction γ.1 τ) * den γ.1 τ) := by
    rw [hmul, Matrix.mul_assoc, he1, ← Matrix.mul_assoc, matrix_linear_eq_lem_6442, Matrix.mul_assoc, fromRows_mul,
      one_mul]
  obtain ⟨hN, hD⟩ := fromRows_inj ((matrix_linear_eq_lem_4532 (γ' * γ).1 τ).symm.trans key)
  have hu : IsUnit (den γ'.1 (arithmeticAction γ.1 τ) * den γ.1 τ).det := by
    rw [det_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero has_deriv_eq_lem_62 core_arithmetic_eq_lem_3242)
  rw [arithmeticAction, hN, hD, Matrix.mul_assoc, mul_nonsing_inv _ hu, mul_one]

theorem matrix_linear_mem_lem_374 : CoreArithmeticNs820 := by
  intro g
  have mvpoly_poly_supp_mem_lem_114 : ∀ τ ∈ absDef_314 g, sym (mvpolyPolySuppDef_10 τ) = τ := fun τ hτ => by
    ext i k
    simp only [sym, mvpolyPolySuppDef_10, of_apply]
    split_ifs with h
    · rfl
    · exact hτ.1.apply i k
  have hcs : ∀ v : complexAnalyticDef_90 g, mvpolyPolySuppDef_10 (sym v) = v ∧ (sym v).IsSymm := fun v => by
    refine ⟨funext fun p => by simp [mvpolyPolySuppDef_10, sym, p.2], IsSymm.ext fun i k => ?_⟩
    simp only [sym, of_apply]
    split_ifs with h1 h2 h2
    · obtain rfl := le_antisymm h2 h1
      rfl
    · rfl
    · rfl
    · exact absurd (le_total i k) (by tauto)
  refine ⟨mvpoly_poly_supp_mem_lem_114, hcs, fun v _ => ?_, fun γ v core_arithmetic_eq_lem_15176 => ?_⟩
  · have h1 : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 (sym v) = sym v := by
      have h1 : (1 : AbelianHeightsNs14 g ℂ) = fromBlocks 1 0 0 1 := fromBlocks_one.symm
      simp only [arithmeticAction, den, OneMemClass.coe_one, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]
      rw [h1]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, one_mul, add_zero, zero_mul, zero_add, inv_one, mul_one]
    rw [complexAnalyticDef_36, h1, (hcs v).1]
  · have hτ : sym v ∈ absDef_314 g := core_arithmetic_eq_lem_15176
    obtain ⟨hd, hs, he⟩ := det_ne_zero_lem_158 γ hτ
    have hsa : sym (complexAnalyticDef_36 γ v) = arithmeticAction γ.1 (sym v) := mvpoly_poly_supp_mem_lem_114 _ hs
    refine ⟨hd, ?_, ?_, fun γ' => ?_⟩
    · show sym (complexAnalyticDef_36 γ v) ∈ absDef_314 g
      rw [hsa]
      exact hs
    · rw [hsa]
      exact he
    · show mvpolyPolySuppDef_10 (arithmeticAction (γ' * γ).1 (sym v)) = mvpolyPolySuppDef_10 (arithmeticAction γ'.1 (sym (complexAnalyticDef_36 γ v)))
      rw [hsa, core_arithmetic_eq_lem_24950 γ γ' hτ]

end MatrixLinearNs2372.MatrixLinearNs1428
