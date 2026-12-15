import Proofs.MatrixLinear.PolynomialRingsNs58NormLePred22

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372

namespace CoreArithmeticNs814
variable {g : ℕ}

def coreArithmeticDef_2754 (v : artinGaloisDef_1040 g → ℝ) : Fin g → ℂ := fun i => (v (.inl i) : ℂ)
def artinGaloisDef_152 (v : artinGaloisDef_1040 g → ℝ) : Fin g → ℂ := fun i => (v (.inr i) : ℂ)

theorem polynomial_rings_eq_of_matrix_lem_168 (τ : ArtinGaloisNs1088 g) (v : artinGaloisDef_1040 g → ℝ) : convex_measure_exists_lem_240 τ v = coreArithmeticDef_2754 v - τ *ᵥ artinGaloisDef_152 v := by
  funext i
  simp [convex_measure_exists_lem_240, coreArithmeticDef_2754, artinGaloisDef_152, mulVec, dotProduct, fromCols, Fintype.sum_sum_type, one_apply, sub_eq_add_neg]

theorem core_arithmetic_eq_lem_6982 (τ : ArtinGaloisNs1088 g) (v : artinGaloisDef_1040 g → ℝ) : matrixLinearDef_44 τ v = artinGaloisDef_152 v ⬝ᵥ convex_measure_exists_lem_240 τ v := rfl

theorem core_arithmetic_eq_lem_21058 (τ : ArtinGaloisNs1088 g) (a : Fin g → ℝ) (i : Fin g) :
    ((τ *ᵥ fun j => (a j : ℂ)) i).re = (τ.map re *ᵥ a) i := by
  simp [mulVec, dotProduct, Complex.re_sum]

theorem core_arithmetic_eq_lem_6216 (τ : ArtinGaloisNs1088 g) (a : Fin g → ℝ) (i : Fin g) :
    ((τ *ᵥ fun j => (a j : ℂ)) i).im = (τ.map im *ᵥ a) i := by
  simp [mulVec, dotProduct, Complex.im_sum]

theorem det_surj_mem_lem {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : IsUnit (τ.map im).det :=
  isUnit_iff_ne_zero.2 h.2.det_pos.ne'

theorem surj_eq_lem_52 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : Function.Surjective (convex_measure_exists_lem_240 τ) := by
  intro z
  let a : Fin g → ℝ := -((τ.map im)⁻¹ *ᵥ fun i => (z i).im)
  let b : Fin g → ℝ := fun i => (z i).re + (τ.map re *ᵥ a) i
  have ha : τ.map im *ᵥ a = -fun i => (z i).im := by
    simp only [a, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (det_surj_mem_lem h), one_mulVec]
  refine ⟨Sum.elim b a, ?_⟩
  funext i
  rw [polynomial_rings_eq_of_matrix_lem_168]
  have e : artinGaloisDef_152 (Sum.elim b a) = fun j => (a j : ℂ) := rfl
  apply Complex.ext
  · rw [Pi.sub_apply, sub_re, e, core_arithmetic_eq_lem_21058]
    simp [coreArithmeticDef_2754, b]
  · rw [Pi.sub_apply, sub_im, e, core_arithmetic_eq_lem_6216, ha]
    simp [coreArithmeticDef_2754]

theorem schemes_curves_eq_of_matrix_lem_28 (γ : AbelianHeightsNs14 g ℤ) (v : artinGaloisDef_1040 g → ℝ) :
    (fun i => ((toR (combinatoricsGraphDef_32 γ) *ᵥ v) i : ℂ)) = γ.map (Int.cast : ℤ → ℂ) *ᵥ fun i => (v i : ℂ) := by
  funext i
  simp [toR, combinatoricsGraphDef_32, mulVec, dotProduct]

theorem core_arithmetic_eq_zero_lem_1004 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = J (Fin g) ℂ := by
  simp [J, fromBlocks_map]
  ext i j
  by_cases h : i = j <;> simp [h, one_apply]

theorem core_arithmetic_eq_zero_lem_138 (γ : IsMultiplicativeSpectrumPoint g) {A B C D : ArtinGaloisNs1088 g} (e : γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D) :
    Cᵀ * A - Aᵀ * C = 0 ∧ Cᵀ * B - Aᵀ * D = -1 ∧ Dᵀ * A - Bᵀ * C = 1 ∧ Dᵀ * B - Bᵀ * D = 0 := by
  have mvpoly_poly_submodule_exists_lem_6 : γ.1ᵀ * J (Fin g) ℤ * γ.1 = J (Fin g) ℤ := SymplecticGroup.mem_iff'.1 γ.2
  have h := congrArg (Int.castRingHom ℂ).mapMatrix mvpoly_poly_submodule_exists_lem_6
  simp only [map_mul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [transpose_map, e, core_arithmetic_eq_zero_lem_1004, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h1]; noncomm_ring
  · rw [← h2]; noncomm_ring
  · rw [← h3]; noncomm_ring
  · rw [← h4]; noncomm_ring

theorem det_mem_lem_2 (h2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : arithmeticAction γ.1 τ ∈ absDef_314 g := by
  rw [(h2 g).1]
  exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).1

theorem det_mem_lem_26 (h2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : IsUnit (den γ.1 τ).det :=
  isUnit_iff_ne_zero.2 (((h2 g).2.1 γ).2 τ h).1

theorem sum_eq_lem_20 (h2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) :
    ((den γ.1 τ)⁻¹)ᵀ * fromCols (1 : ArtinGaloisNs1088 g) (-τ) =
      fromCols (1 : ArtinGaloisNs1088 g) (-arithmeticAction γ.1 τ) * γ.1.map (Int.cast : ℤ → ℂ) := by
  have hd := det_mem_lem_26 h2 γ h
  have hs : (arithmeticAction γ.1 τ)ᵀ = arithmeticAction γ.1 τ := (det_mem_lem_2 h2 γ h).1
  obtain ⟨A, B, C, D, e⟩ : ∃ A B C D : ArtinGaloisNs1088 g, γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := core_arithmetic_eq_zero_lem_138 γ e
  have hden : den γ.1 τ = C * τ + D := by
    rw [den, e, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have hact : arithmeticAction γ.1 τ * den γ.1 τ = A * τ + B := by
    rw [arithmeticAction, e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, nonsing_inv_mul_cancel_right _ _ hd]
  rw [e]
  generalize arithmeticAction γ.1 τ = t at hs hact ⊢
  generalize den γ.1 τ = d at hd hden hact ⊢
  subst hden
  have hτ : τᵀ = τ := h.1
  have hdt : IsUnit (C * τ + D)ᵀ.det := by rwa [det_transpose]
  have linear_recurrence_eq_lem_486 : (C * τ + D)ᵀ * t = (A * τ + B)ᵀ := by rw [← hact, transpose_mul, hs]
  have witt_subspace_eq_lem_336 : (C * τ + D)ᵀ * (A - t * C) = 1 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, linear_recurrence_eq_lem_486, transpose_add, transpose_add, transpose_mul, transpose_mul]
    calc _ = τᵀ * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C) := by noncomm_ring
      _ = 1 := by rw [e1, matrix_linear_eq_lem_9940]; simp
  have core_arithmetic_exists_lem_182 : (C * τ + D)ᵀ * (B - t * D) = -τ := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, linear_recurrence_eq_lem_486, transpose_add, transpose_add, transpose_mul, transpose_mul]
    calc _ = τᵀ * (Cᵀ * B - Aᵀ * D) + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
      _ = -τ := by rw [e2, matrix_linear_eq_lem_662, hτ]; simp
  rw [fromCols_mul_fromBlocks, mul_fromCols, transpose_nonsing_inv]
  congr 1
  · rw [Matrix.mul_one, inv_eq_right_inv witt_subspace_eq_lem_336]; noncomm_ring
  · rw [← core_arithmetic_exists_lem_182, ← Matrix.mul_assoc, nonsing_inv_mul _ hdt, Matrix.one_mul]; noncomm_ring

theorem core_arithmetic_eq_lem_14952 (h2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (v : artinGaloisDef_1040 g → ℝ) :
    matrixLinearDef_470 γ.1 τ (convex_measure_exists_lem_240 τ v) = convex_measure_exists_lem_240 (arithmeticAction γ.1 τ) (toR (combinatoricsGraphDef_32 γ.1) *ᵥ v) := by
  rw [matrixLinearDef_470, convex_measure_exists_lem_240, convex_measure_exists_lem_240, mulVec_mulVec, sum_eq_lem_20 h2 γ h, ← mulVec_mulVec, ← schemes_curves_eq_of_matrix_lem_28]


theorem tensor_liouville_eq_lem_242 (x y : ℂ) : complexAnalyticDef_42 (x + y) = complexAnalyticDef_42 x * complexAnalyticDef_42 y := by
  rw [complexAnalyticDef_42, complexAnalyticDef_42, complexAnalyticDef_42, ← Complex.exp_add]; ring_nf

theorem exp_norm_eq_lem_52 : complexAnalyticDef_42 0 = 1 := by simp [complexAnalyticDef_42]

theorem cont_eq_lem_68 (n : ℤ) : complexAnalyticDef_42 n = 1 := by
  rw [complexAnalyticDef_42]; convert Complex.exp_int_mul_two_pi_mul_I n using 2; ring

theorem exp_norm_eq_lem_12 (w : ℂ) : ‖complexAnalyticDef_42 w‖ = Real.exp (-2 * Real.pi * w.im) := by
  rw [complexAnalyticDef_42, Complex.norm_exp]; congr 1; simp [mul_re]

theorem mvpoly_poly_coeff_eventually_lem (m : ℕ) (f : ArtinGaloisNs1088 g → (Fin g → ℂ) → ℂ) (τ : ArtinGaloisNs1088 g) (v : artinGaloisDef_1040 g → ℝ) :
    f τ (convex_measure_exists_lem_240 τ v) = artinGaloisDef_1574 m f τ v * complexAnalyticDef_42 (m * matrixLinearDef_44 τ v) := by
  rw [artinGaloisDef_1574, mul_assoc, ← tensor_liouville_eq_lem_242, neg_add_cancel, exp_norm_eq_lem_52, mul_one]

theorem core_arithmetic_eq_lem_4146 (h2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (v : artinGaloisDef_1040 g → ℝ) :
    matrixLinearDef_44 (arithmeticAction γ.1 τ) (toR (combinatoricsGraphDef_32 γ.1) *ᵥ v) =
      convex_measure_exists_lem_240 τ v ⬝ᵥ ((den γ.1 τ)⁻¹ * (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) *ᵥ convex_measure_exists_lem_240 τ v + matrixLinearDef_44 τ v := by
  have hd := det_mem_lem_26 h2 γ h
  obtain ⟨A, B, C, D, e⟩ : ∃ A B C D : ArtinGaloisNs1088 g, γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have hden : den γ.1 τ = C * τ + D := by
    rw [den, e, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have hA : artinGaloisDef_152 (toR (combinatoricsGraphDef_32 γ.1) *ᵥ v) = C *ᵥ coreArithmeticDef_2754 v + D *ᵥ artinGaloisDef_152 v := by
    funext j
    have := congrFun (schemes_curves_eq_of_matrix_lem_28 γ.1 v) (.inr j)
    rw [artinGaloisDef_152, this, e, fromBlocks_mulVec]
    rfl
  have hz : C *ᵥ coreArithmeticDef_2754 v + D *ᵥ artinGaloisDef_152 v = C *ᵥ convex_measure_exists_lem_240 τ v + den γ.1 τ *ᵥ artinGaloisDef_152 v := by
    rw [polynomial_rings_eq_of_matrix_lem_168, hden, mulVec_sub, add_mulVec, ← mulVec_mulVec]; abel
  rw [core_arithmetic_eq_lem_6982, core_arithmetic_eq_lem_6982, ← core_arithmetic_eq_lem_14952 h2 γ h, matrixLinearDef_470, hA, dotProduct_mulVec, vecMul_transpose, hz, mulVec_add,
    mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec, add_dotProduct, e, toBlocks_fromBlocks₂₁,
    dotProduct_comm (((den γ.1 τ)⁻¹ * C) *ᵥ convex_measure_exists_lem_240 τ v)]

theorem core_arithmetic_eq_lem_13536 (v : artinGaloisDef_1040 g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    artinGaloisDef_152 (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) = artinGaloisDef_152 v - fun i => (a₀ i : ℂ) := by
  funext i; simp [artinGaloisDef_152, sub_eq_add_neg]

theorem core_arithmetic_eq_lem_7318 (v : artinGaloisDef_1040 g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    coreArithmeticDef_2754 (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) = coreArithmeticDef_2754 v + fun i => (b₀ i : ℂ) := by
  funext i; simp [coreArithmeticDef_2754]

theorem matrix_eq_lem_798 (τ : ArtinGaloisNs1088 g) (v : artinGaloisDef_1040 g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    convex_measure_exists_lem_240 τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) =
      convex_measure_exists_lem_240 τ v + τ *ᵥ (fun i => (a₀ i : ℂ)) + fun i => (b₀ i : ℂ) := by
  rw [polynomial_rings_eq_of_matrix_lem_168, polynomial_rings_eq_of_matrix_lem_168, core_arithmetic_eq_lem_13536, core_arithmetic_eq_lem_7318, mulVec_sub]; abel

theorem core_arithmetic_eq_lem_16158 (l v : artinGaloisDef_1040 g → ℝ) : l ⬝ᵥ J (Fin g) ℝ *ᵥ v =
    -((fun i => l (.inl i)) ⬝ᵥ fun i => v (.inr i)) + (fun i => l (.inr i)) ⬝ᵥ fun i => v (.inl i) := by
  rw [J, fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, Function.comp_def, Finset.sum_neg_distrib, neg_mulVec, one_mulVec]

theorem sum_eq_lem_1772 {τ : ArtinGaloisNs1088 g} (hτ : τᵀ = τ) (m : ℕ) (v : artinGaloisDef_1040 g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    -((m : ℂ) * ((fun i => (a₀ i : ℂ)) ⬝ᵥ (τ *ᵥ (fun i => (a₀ i : ℂ)) + (2 : ℂ) • convex_measure_exists_lem_240 τ v))) +
      -((m : ℂ) * matrixLinearDef_44 τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ))) =
    (m : ℂ) * (((fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ) : ℂ) + -((m : ℂ) * matrixLinearDef_44 τ v) +
      ((m * ∑ i, a₀ i * b₀ i : ℤ) : ℂ) := by
  have hs : (fun i => (a₀ i : ℂ)) ⬝ᵥ (τ *ᵥ artinGaloisDef_152 v) = artinGaloisDef_152 v ⬝ᵥ (τ *ᵥ fun i => (a₀ i : ℂ)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ, dotProduct_comm]
  have hj : (((fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ) : ℂ) =
      -((fun i => (b₀ i : ℂ)) ⬝ᵥ artinGaloisDef_152 v) - (fun i => (a₀ i : ℂ)) ⬝ᵥ coreArithmeticDef_2754 v := by
    rw [core_arithmetic_eq_lem_16158]; simp [dotProduct, artinGaloisDef_152, coreArithmeticDef_2754, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hn : ((m * ∑ i, a₀ i * b₀ i : ℤ) : ℂ) = (m : ℂ) * ((fun i => (a₀ i : ℂ)) ⬝ᵥ fun i => (b₀ i : ℂ)) := by
    simp [dotProduct]
  rw [core_arithmetic_eq_lem_6982, core_arithmetic_eq_lem_6982, polynomial_rings_eq_of_matrix_lem_168, polynomial_rings_eq_of_matrix_lem_168, core_arithmetic_eq_lem_13536, core_arithmetic_eq_lem_7318, hj, hn]
  simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
    dotProduct_smul, smul_eq_mul]
  linear_combination (m : ℂ) * hs - (m : ℂ) * dotProduct_comm (artinGaloisDef_152 v) (fun i => (b₀ i : ℂ))

theorem core_arithmetic_eq_lem_16640 (m X Y F d : ℂ) : d * complexAnalyticDef_42 (m * X) * F * complexAnalyticDef_42 (-(m * (X + Y))) = d * (F * complexAnalyticDef_42 (-(m * Y))) := by
  rw [show -(m * (X + Y)) = -(m * X) + -(m * Y) by ring, tensor_liouville_eq_lem_242]
  have := tensor_liouville_eq_lem_242 (m * X) (-(m * X))
  rw [add_neg_cancel, exp_norm_eq_lem_52] at this
  linear_combination (-(d * F * complexAnalyticDef_42 (-(m * Y)))) * this

theorem core_arithmetic_eq_lem_11826 {P Q R S : ℂ} (F : ℂ) (n : ℤ) (h : P + Q = R + S + n) : complexAnalyticDef_42 P * F * complexAnalyticDef_42 Q = complexAnalyticDef_42 R * (F * complexAnalyticDef_42 S) := by
  have : complexAnalyticDef_42 P * complexAnalyticDef_42 Q = complexAnalyticDef_42 R * complexAnalyticDef_42 S := by rw [← tensor_liouville_eq_lem_242, ← tensor_liouville_eq_lem_242, h, tensor_liouville_eq_lem_242 (R + S), cont_eq_lem_68, mul_one]
  linear_combination F * this

theorem core_arithmetic_eq_lem_21858 {P Q R S : ℂ} (F : ℂ) (n : ℤ) (h : P + -Q = R + -S + n) : complexAnalyticDef_42 R * F * complexAnalyticDef_42 Q = complexAnalyticDef_42 P * (F * complexAnalyticDef_42 S) := by
  have : complexAnalyticDef_42 R * complexAnalyticDef_42 Q = complexAnalyticDef_42 P * complexAnalyticDef_42 S := by
    rw [← tensor_liouville_eq_lem_242, ← tensor_liouville_eq_lem_242, show P + S = R + Q + n by linear_combination h, tensor_liouville_eq_lem_242 (R + Q), cont_eq_lem_68, mul_one]
  linear_combination F * this

theorem complex_analytic_eq_lem_928 (τ : ArtinGaloisNs1088 g) (v : artinGaloisDef_1040 g → ℝ) :
    (fun i => (convex_measure_exists_lem_240 τ v i).im) = -(τ.map im *ᵥ fun j => v (.inr j)) := by
  funext i
  rw [polynomial_rings_eq_of_matrix_lem_168, Pi.sub_apply, sub_im, show artinGaloisDef_152 v = fun j => ((v (.inr j) : ℝ) : ℂ) from rfl, core_arithmetic_eq_lem_6216]
  simp [coreArithmeticDef_2754]

theorem core_arithmetic_mem_lem_142 (τ : ArtinGaloisNs1088 g) (v : artinGaloisDef_1040 g → ℝ) : (matrixLinearDef_44 τ v).im = (fun j => v (.inr j)) ⬝ᵥ fun i => (convex_measure_exists_lem_240 τ v i).im := by
  simp [core_arithmetic_eq_lem_6982, artinGaloisDef_152, dotProduct, Complex.im_sum]

theorem core_arithmetic_eq_lem_15410 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (v : artinGaloisDef_1040 g → ℝ) :
    (fun i => (convex_measure_exists_lem_240 τ v i).im) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (fun i => (convex_measure_exists_lem_240 τ v i).im) = -(matrixLinearDef_44 τ v).im := by
  rw [core_arithmetic_mem_lem_142, complex_analytic_eq_lem_928, mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ (det_surj_mem_lem h), one_mulVec, neg_dotProduct,
    dotProduct_neg, neg_neg, dotProduct_neg, dotProduct_comm, neg_neg]

theorem matrix_linear_eq_lem_128 (h2 : ArtinGaloisNs94) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (k m : ℕ) (f : ArtinGaloisNs1088 g → (Fin g → ℂ) → ℂ) :
    DiffOnDiffStruct2 Γ k m f ↔ DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
      {p | Matrix.of p.1 ∈ absDef_314 g} ∧ IsMatrixDetNormExistsPred8 Γ k m (artinGaloisDef_1574 m f) := by
  constructor
  · intro hf
    refine ⟨hf.holo, fun γ hγ τ h v => ?_, fun τ h v l => ?_, fun γ c hc => ?_⟩
    · rw [artinGaloisDef_1574, artinGaloisDef_1574, ← core_arithmetic_eq_lem_14952 h2 γ h, hf.inv γ hγ τ h, core_arithmetic_eq_lem_4146 h2 γ h v, core_arithmetic_eq_lem_16640]
    · obtain ⟨a₀, b₀, rfl⟩ : ∃ a₀ b₀ : Fin g → ℤ, l = Sum.elim b₀ (-a₀) :=
        ⟨fun i => -l (.inr i), fun i => l (.inl i), by funext i; cases i <;> simp⟩
      rw [artinGaloisDef_1574, artinGaloisDef_1574, matrix_eq_lem_798, hf.coeffAbsSumDef τ h (convex_measure_exists_lem_240 τ v) a₀ b₀]
      exact core_arithmetic_eq_lem_11826 _ _ (sum_eq_lem_1772 h.1 m v a₀ b₀)
    · obtain ⟨C, hC⟩ := hf.bdd γ c hc
      refine ⟨C, fun τ h hp v => ?_⟩
      have hb := hC τ h hp (convex_measure_exists_lem_240 (arithmeticAction γ.1 τ) v)
      rw [core_arithmetic_eq_lem_15410 (det_mem_lem_2 h2 γ h)] at hb
      rw [artinGaloisDef_1574, norm_mul, exp_norm_eq_lem_12]
      have e1 : (-((m : ℂ) * matrixLinearDef_44 (arithmeticAction γ.1 τ) v)).im = -(m * (matrixLinearDef_44 (arithmeticAction γ.1 τ) v).im) := by simp
      rw [e1]
      generalize (matrixLinearDef_44 (arithmeticAction γ.1 τ) v).im = R at hb ⊢
      calc _ ≤ C * ‖(den γ.1 τ).det‖ ^ k * Real.exp (2 * Real.pi * m * -R) *
            Real.exp (-2 * Real.pi * -(m * R)) := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
        _ = C * ‖(den γ.1 τ).det‖ ^ k := by
          rw [mul_assoc, ← Real.exp_add, show 2 * Real.pi * m * -R + -2 * Real.pi * -(m * R) = 0 by ring,
            Real.exp_zero, mul_one]
  · rintro ⟨hh, hi, he, hb⟩
    refine ⟨hh, fun γ hγ τ h z => ?_, fun τ h z a₀ b₀ => ?_, fun γ c hc => ?_⟩
    · obtain ⟨v, rfl⟩ := surj_eq_lem_52 h z
      rw [core_arithmetic_eq_lem_14952 h2 γ h v, mvpoly_poly_coeff_eventually_lem m f (arithmeticAction γ.1 τ) (toR (combinatoricsGraphDef_32 γ.1) *ᵥ v), hi γ hγ τ h v, mvpoly_poly_coeff_eventually_lem m f τ v, core_arithmetic_eq_lem_4146 h2 γ h v,
        mul_add, tensor_liouville_eq_lem_242]
      ring
    · obtain ⟨v, rfl⟩ := surj_eq_lem_52 h z
      rw [← matrix_eq_lem_798 τ v a₀ b₀, mvpoly_poly_coeff_eventually_lem m f τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)), he τ h v (Sum.elim b₀ (-a₀)),
        mvpoly_poly_coeff_eventually_lem m f τ v]
      exact core_arithmetic_eq_lem_21858 _ _ (sum_eq_lem_1772 h.1 m v a₀ b₀)
    · obtain ⟨C, hC⟩ := hb γ c hc
      refine ⟨C, fun τ h hp z => ?_⟩
      obtain ⟨v, rfl⟩ := surj_eq_lem_52 (det_mem_lem_2 h2 γ h) z
      have core_arithmetic_eq_lem_15176 := hC τ h hp v
      rw [core_arithmetic_eq_lem_15410 (det_mem_lem_2 h2 γ h), mvpoly_poly_coeff_eventually_lem m f (arithmeticAction γ.1 τ) v, norm_mul, exp_norm_eq_lem_12]
      have e1 : ((m : ℂ) * matrixLinearDef_44 (arithmeticAction γ.1 τ) v).im = m * (matrixLinearDef_44 (arithmeticAction γ.1 τ) v).im := by simp
      rw [e1]
      generalize (matrixLinearDef_44 (arithmeticAction γ.1 τ) v).im = R
      refine (mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_15176 (Real.exp_pos _).le).trans_eq ?_
      congr 2; ring

end CoreArithmeticNs814

theorem core_arithmetic_eq_lem_10906 (h2 : ArtinGaloisNs94) : IsDiffOnDiffMatrixIffPred := fun _ =>
  ⟨fun _ h => ⟨CoreArithmeticNs814.surj_eq_lem_52 h, fun γ v => CoreArithmeticNs814.core_arithmetic_eq_lem_14952 h2 γ h v⟩, fun Γ k m f => CoreArithmeticNs814.matrix_linear_eq_lem_128 h2 Γ k m f⟩

end OptimalSubvarieties.PolynomialRingsNs58
