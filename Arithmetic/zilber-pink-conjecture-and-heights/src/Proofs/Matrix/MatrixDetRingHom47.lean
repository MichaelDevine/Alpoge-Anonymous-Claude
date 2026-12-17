import Proofs.MvPolynomial.MvpolyMatrixDet195

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open Matrix Complex aux_sym_9078

namespace MatrixDetNs13
variable {g : ℕ}

def aux_sym_10347 (v : aux_sym_6975 g → ℝ) : Fin g → ℂ := fun i => (v (.inl i) : ℂ)
def aux_sym_905 (v : aux_sym_6975 g → ℝ) : Fin g → ℂ := fun i => (v (.inr i) : ℂ)

theorem aux_sym_9714 (τ : aux_sym_3628 g) (v : aux_sym_6975 g → ℝ) : aux_sym_5201 τ v = aux_sym_10347 v - τ *ᵥ aux_sym_905 v := by
  funext i
  simp [aux_sym_5201, aux_sym_10347, aux_sym_905, mulVec, dotProduct, fromCols, Fintype.sum_sum_type, one_apply, sub_eq_add_neg]

theorem aux_eq_lem_4537 (τ : aux_sym_3628 g) (v : aux_sym_6975 g → ℝ) : aux_decl_318 τ v = aux_sym_905 v ⬝ᵥ aux_sym_5201 τ v := rfl

theorem complex_eq_lem_618 (τ : aux_sym_3628 g) (a : Fin g → ℝ) (i : Fin g) :
    ((τ *ᵥ fun j => (a j : ℂ)) i).re = (τ.map re *ᵥ a) i := by
  simp [mulVec, dotProduct, Complex.re_sum]

theorem complex_eq_lem_200 (τ : aux_sym_3628 g) (a : Fin g → ℝ) (i : Fin g) :
    ((τ *ᵥ fun j => (a j : ℂ)) i).im = (τ.map im *ᵥ a) i := by
  simp [mulVec, dotProduct, Complex.im_sum]

theorem det_lem_15 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : IsUnit (τ.map im).det :=
  isUnit_iff_ne_zero.2 h.2.det_pos.ne'

theorem aux_surjective_lem_49 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : Function.Surjective (aux_sym_5201 τ) := by
  intro z
  let a : Fin g → ℝ := -((τ.map im)⁻¹ *ᵥ fun i => (z i).im)
  let b : Fin g → ℝ := fun i => (z i).re + (τ.map re *ᵥ a) i
  have ha : τ.map im *ᵥ a = -fun i => (z i).im := by
    simp only [a, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (det_lem_15 h), one_mulVec]
  refine ⟨Sum.elim b a, ?_⟩
  funext i
  rw [aux_sym_9714]
  have e : aux_sym_905 (Sum.elim b a) = fun j => (a j : ℂ) := rfl
  apply Complex.ext
  · rw [Pi.sub_apply, sub_re, e, complex_eq_lem_618]
    simp [aux_sym_10347, b]
  · rw [Pi.sub_apply, sub_im, e, complex_eq_lem_200, ha]
    simp [aux_sym_10347]

theorem aux_sym_6487 (γ : AuxNs196 g ℤ) (v : aux_sym_6975 g → ℝ) :
    (fun i => ((toR (aux_sym_345 γ) *ᵥ v) i : ℂ)) = γ.map (Int.cast : ℤ → ℂ) *ᵥ fun i => (v i : ℂ) := by
  funext i
  simp [toR, aux_sym_345, mulVec, dotProduct]

theorem aux_sym_10279 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = J (Fin g) ℂ := by
  simp [J, fromBlocks_map]
  ext i j
  by_cases h : i = j <;> simp [h, one_apply]

theorem eq_zero_of_complex_lem_18 (γ : aux_sym_5458 g) {A B C D : aux_sym_3628 g} (e : γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D) :
    Cᵀ * A - Aᵀ * C = 0 ∧ Cᵀ * B - Aᵀ * D = -1 ∧ Dᵀ * A - Bᵀ * C = 1 ∧ Dᵀ * B - Bᵀ * D = 0 := by
  have aux_sym_2720 : γ.1ᵀ * J (Fin g) ℤ * γ.1 = J (Fin g) ℤ := SymplecticGroup.mem_iff'.1 γ.2
  have h := congrArg (Int.castRingHom ℂ).mapMatrix aux_sym_2720
  simp only [map_mul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [transpose_map, e, aux_sym_10279, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h1]; noncomm_ring
  · rw [← h2]; noncomm_ring
  · rw [← h3]; noncomm_ring
  · rw [← h4]; noncomm_ring

theorem aux_mem_lem_226 (h2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := by
  rw [(h2 g).1]
  exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).1

theorem det_lem_49 (h2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : IsUnit (den γ.1 τ).det :=
  isUnit_iff_ne_zero.2 (((h2 g).2.1 γ).2 τ h).1

theorem aux_sym_110 (h2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) :
    ((den γ.1 τ)⁻¹)ᵀ * fromCols (1 : aux_sym_3628 g) (-τ) =
      fromCols (1 : aux_sym_3628 g) (-aux_sym_47 γ.1 τ) * γ.1.map (Int.cast : ℤ → ℂ) := by
  have hd := det_lem_49 h2 γ h
  have hs : (aux_sym_47 γ.1 τ)ᵀ = aux_sym_47 γ.1 τ := (aux_mem_lem_226 h2 γ h).1
  obtain ⟨A, B, C, D, e⟩ : ∃ A B C D : aux_sym_3628 g, γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  obtain ⟨e1, e2, aux_sym_7858, aux_sym_755⟩ := eq_zero_of_complex_lem_18 γ e
  have hden : den γ.1 τ = C * τ + D := by
    rw [den, e, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have hact : aux_sym_47 γ.1 τ * den γ.1 τ = A * τ + B := by
    rw [aux_sym_47, e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, nonsing_inv_mul_cancel_right _ _ hd]
  rw [e]
  generalize aux_sym_47 γ.1 τ = t at hs hact ⊢
  generalize den γ.1 τ = d at hd hden hact ⊢
  subst hden
  have hτ : τᵀ = τ := h.1
  have hdt : IsUnit (C * τ + D)ᵀ.det := by rwa [det_transpose]
  have aux_sym_5336 : (C * τ + D)ᵀ * t = (A * τ + B)ᵀ := by rw [← hact, transpose_mul, hs]
  have aux_sym_1323 : (C * τ + D)ᵀ * (A - t * C) = 1 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, aux_sym_5336, transpose_add, transpose_add, transpose_mul, transpose_mul]
    calc _ = τᵀ * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C) := by noncomm_ring
      _ = 1 := by rw [e1, aux_sym_7858]; simp
  have aux_sym_1492 : (C * τ + D)ᵀ * (B - t * D) = -τ := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, aux_sym_5336, transpose_add, transpose_add, transpose_mul, transpose_mul]
    calc _ = τᵀ * (Cᵀ * B - Aᵀ * D) + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
      _ = -τ := by rw [e2, aux_sym_755, hτ]; simp
  rw [fromCols_mul_fromBlocks, mul_fromCols, transpose_nonsing_inv]
  congr 1
  · rw [Matrix.mul_one, inv_eq_right_inv aux_sym_1323]; noncomm_ring
  · rw [← aux_sym_1492, ← Matrix.mul_assoc, nonsing_inv_mul _ hdt, Matrix.one_mul]; noncomm_ring

theorem aux_eq_lem_9615 (h2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (v : aux_sym_6975 g → ℝ) :
    complexDef_180 γ.1 τ (aux_sym_5201 τ v) = aux_sym_5201 (aux_sym_47 γ.1 τ) (toR (aux_sym_345 γ.1) *ᵥ v) := by
  rw [complexDef_180, aux_sym_5201, aux_sym_5201, mulVec_mulVec, aux_sym_110 h2 γ h, ← mulVec_mulVec, ← aux_sym_6487]


theorem aux_eq_lem_4171 (x y : ℂ) : aux_sym_2758 (x + y) = aux_sym_2758 x * aux_sym_2758 y := by
  rw [aux_sym_2758, aux_sym_2758, aux_sym_2758, ← Complex.exp_add]; ring_nf

theorem aux_eq_lem_14222 : aux_sym_2758 0 = 1 := by simp [aux_sym_2758]

theorem aux_eq_lem_2297 (n : ℤ) : aux_sym_2758 n = 1 := by
  rw [aux_sym_2758]; convert Complex.exp_int_mul_two_pi_mul_I n using 2; ring

theorem norm_exp_eq_of_complex_lem_2 (w : ℂ) : ‖aux_sym_2758 w‖ = Real.exp (-2 * Real.pi * w.im) := by
  rw [aux_sym_2758, Complex.norm_exp]; congr 1; simp [mul_re]

theorem aux_eq_lem_105 (m : ℕ) (f : aux_sym_3628 g → (Fin g → ℂ) → ℂ) (τ : aux_sym_3628 g) (v : aux_sym_6975 g → ℝ) :
    f τ (aux_sym_5201 τ v) = aux_sym_10603 m f τ v * aux_sym_2758 (m * aux_decl_318 τ v) := by
  rw [aux_sym_10603, mul_assoc, ← aux_eq_lem_4171, neg_add_cancel, aux_eq_lem_14222, mul_one]

theorem complex_lem_61 (h2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (v : aux_sym_6975 g → ℝ) :
    aux_decl_318 (aux_sym_47 γ.1 τ) (toR (aux_sym_345 γ.1) *ᵥ v) =
      aux_sym_5201 τ v ⬝ᵥ ((den γ.1 τ)⁻¹ * (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) *ᵥ aux_sym_5201 τ v + aux_decl_318 τ v := by
  have hd := det_lem_49 h2 γ h
  obtain ⟨A, B, C, D, e⟩ : ∃ A B C D : aux_sym_3628 g, γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have hden : den γ.1 τ = C * τ + D := by
    rw [den, e, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have hA : aux_sym_905 (toR (aux_sym_345 γ.1) *ᵥ v) = C *ᵥ aux_sym_10347 v + D *ᵥ aux_sym_905 v := by
    funext j
    have := congrFun (aux_sym_6487 γ.1 v) (.inr j)
    rw [aux_sym_905, this, e, fromBlocks_mulVec]
    rfl
  have hz : C *ᵥ aux_sym_10347 v + D *ᵥ aux_sym_905 v = C *ᵥ aux_sym_5201 τ v + den γ.1 τ *ᵥ aux_sym_905 v := by
    rw [aux_sym_9714, hden, mulVec_sub, add_mulVec, ← mulVec_mulVec]; abel
  rw [aux_eq_lem_4537, aux_eq_lem_4537, ← aux_eq_lem_9615 h2 γ h, complexDef_180, hA, dotProduct_mulVec, vecMul_transpose, hz, mulVec_add,
    mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec, add_dotProduct, e, toBlocks_fromBlocks₂₁,
    dotProduct_comm (((den γ.1 τ)⁻¹ * C) *ᵥ aux_sym_5201 τ v)]

theorem complex_eq_lem_396 (v : aux_sym_6975 g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    aux_sym_905 (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) = aux_sym_905 v - fun i => (a₀ i : ℂ) := by
  funext i; simp [aux_sym_905, sub_eq_add_neg]

theorem complex_eq_lem_229 (v : aux_sym_6975 g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    aux_sym_10347 (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) = aux_sym_10347 v + fun i => (b₀ i : ℂ) := by
  funext i; simp [aux_sym_10347]

theorem aux_lem_8407 (τ : aux_sym_3628 g) (v : aux_sym_6975 g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    aux_sym_5201 τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) =
      aux_sym_5201 τ v + τ *ᵥ (fun i => (a₀ i : ℂ)) + fun i => (b₀ i : ℂ) := by
  rw [aux_sym_9714, aux_sym_9714, complex_eq_lem_396, complex_eq_lem_229, mulVec_sub]; abel

theorem aux_lem_20927 (l v : aux_sym_6975 g → ℝ) : l ⬝ᵥ J (Fin g) ℝ *ᵥ v =
    -((fun i => l (.inl i)) ⬝ᵥ fun i => v (.inr i)) + (fun i => l (.inr i)) ⬝ᵥ fun i => v (.inl i) := by
  rw [J, fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, Function.comp_def, Finset.sum_neg_distrib, neg_mulVec, one_mulVec]

theorem complex_sum_lem_29 {τ : aux_sym_3628 g} (hτ : τᵀ = τ) (m : ℕ) (v : aux_sym_6975 g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    -((m : ℂ) * ((fun i => (a₀ i : ℂ)) ⬝ᵥ (τ *ᵥ (fun i => (a₀ i : ℂ)) + (2 : ℂ) • aux_sym_5201 τ v))) +
      -((m : ℂ) * aux_decl_318 τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ))) =
    (m : ℂ) * (((fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ) : ℂ) + -((m : ℂ) * aux_decl_318 τ v) +
      ((m * ∑ i, a₀ i * b₀ i : ℤ) : ℂ) := by
  have hs : (fun i => (a₀ i : ℂ)) ⬝ᵥ (τ *ᵥ aux_sym_905 v) = aux_sym_905 v ⬝ᵥ (τ *ᵥ fun i => (a₀ i : ℂ)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ, dotProduct_comm]
  have hj : (((fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ) : ℂ) =
      -((fun i => (b₀ i : ℂ)) ⬝ᵥ aux_sym_905 v) - (fun i => (a₀ i : ℂ)) ⬝ᵥ aux_sym_10347 v := by
    rw [aux_lem_20927]; simp [dotProduct, aux_sym_905, aux_sym_10347, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hn : ((m * ∑ i, a₀ i * b₀ i : ℤ) : ℂ) = (m : ℂ) * ((fun i => (a₀ i : ℂ)) ⬝ᵥ fun i => (b₀ i : ℂ)) := by
    simp [dotProduct]
  rw [aux_eq_lem_4537, aux_eq_lem_4537, aux_sym_9714, aux_sym_9714, complex_eq_lem_396, complex_eq_lem_229, hj, hn]
  simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
    dotProduct_smul, smul_eq_mul]
  linear_combination (m : ℂ) * hs - (m : ℂ) * dotProduct_comm (aux_sym_905 v) (fun i => (b₀ i : ℂ))

theorem eq_of_complex_lem_709 (m X Y F d : ℂ) : d * aux_sym_2758 (m * X) * F * aux_sym_2758 (-(m * (X + Y))) = d * (F * aux_sym_2758 (-(m * Y))) := by
  rw [show -(m * (X + Y)) = -(m * X) + -(m * Y) by ring, aux_eq_lem_4171]
  have := aux_eq_lem_4171 (m * X) (-(m * X))
  rw [add_neg_cancel, aux_eq_lem_14222] at this
  linear_combination (-(d * F * aux_sym_2758 (-(m * Y)))) * this

theorem eq_of_complex_lem_496 {P Q R S : ℂ} (F : ℂ) (n : ℤ) (h : P + Q = R + S + n) : aux_sym_2758 P * F * aux_sym_2758 Q = aux_sym_2758 R * (F * aux_sym_2758 S) := by
  have : aux_sym_2758 P * aux_sym_2758 Q = aux_sym_2758 R * aux_sym_2758 S := by rw [← aux_eq_lem_4171, ← aux_eq_lem_4171, h, aux_eq_lem_4171 (R + S), aux_eq_lem_2297, mul_one]
  linear_combination F * this

theorem eq_of_complex_lem_958 {P Q R S : ℂ} (F : ℂ) (n : ℤ) (h : P + -Q = R + -S + n) : aux_sym_2758 R * F * aux_sym_2758 Q = aux_sym_2758 P * (F * aux_sym_2758 S) := by
  have : aux_sym_2758 R * aux_sym_2758 Q = aux_sym_2758 P * aux_sym_2758 S := by
    rw [← aux_eq_lem_4171, ← aux_eq_lem_4171, show P + S = R + Q + n by linear_combination h, aux_eq_lem_4171 (R + Q), aux_eq_lem_2297, mul_one]
  linear_combination F * this

theorem aux_eq_lem_15019 (τ : aux_sym_3628 g) (v : aux_sym_6975 g → ℝ) :
    (fun i => (aux_sym_5201 τ v i).im) = -(τ.map im *ᵥ fun j => v (.inr j)) := by
  funext i
  rw [aux_sym_9714, Pi.sub_apply, sub_im, show aux_sym_905 v = fun j => ((v (.inr j) : ℝ) : ℂ) from rfl, complex_eq_lem_200]
  simp [aux_sym_10347]

theorem aux_eq_lem_1572 (τ : aux_sym_3628 g) (v : aux_sym_6975 g → ℝ) : (aux_decl_318 τ v).im = (fun j => v (.inr j)) ⬝ᵥ fun i => (aux_sym_5201 τ v i).im := by
  simp [aux_eq_lem_4537, aux_sym_905, dotProduct, Complex.im_sum]

theorem aux_eq_lem_9933 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (v : aux_sym_6975 g → ℝ) :
    (fun i => (aux_sym_5201 τ v i).im) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (fun i => (aux_sym_5201 τ v i).im) = -(aux_decl_318 τ v).im := by
  rw [aux_eq_lem_1572, aux_eq_lem_15019, mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ (det_lem_15 h), one_mulVec, neg_dotProduct,
    dotProduct_neg, neg_neg, dotProduct_neg, dotProduct_comm, neg_neg]

theorem aux_sym_211 (h2 : AuxNs459) (Γ : Subgroup (aux_sym_5458 g)) (k m : ℕ) (f : aux_sym_3628 g → (Fin g → ℂ) → ℂ) :
    MatrixDetSubgroupStruct Γ k m f ↔ DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
      {p | Matrix.of p.1 ∈ aux_sym_5808 g} ∧ matrixDetSubgroupDef_3 Γ k m (aux_sym_10603 m f) := by
  constructor
  · intro hf
    refine ⟨hf.holo, fun γ hγ τ h v => ?_, fun τ h v l => ?_, fun γ c hc => ?_⟩
    · rw [aux_sym_10603, aux_sym_10603, ← aux_eq_lem_9615 h2 γ h, hf.inv γ hγ τ h, complex_lem_61 h2 γ h v, eq_of_complex_lem_709]
    · obtain ⟨a₀, b₀, rfl⟩ : ∃ a₀ b₀ : Fin g → ℤ, l = Sum.elim b₀ (-a₀) :=
        ⟨fun i => -l (.inr i), fun i => l (.inl i), by funext i; cases i <;> simp⟩
      rw [aux_sym_10603, aux_sym_10603, aux_lem_8407, hf.aux_sym_3447 τ h (aux_sym_5201 τ v) a₀ b₀]
      exact eq_of_complex_lem_496 _ _ (complex_sum_lem_29 h.1 m v a₀ b₀)
    · obtain ⟨C, hC⟩ := hf.bdd γ c hc
      refine ⟨C, fun τ h hp v => ?_⟩
      have hb := hC τ h hp (aux_sym_5201 (aux_sym_47 γ.1 τ) v)
      rw [aux_eq_lem_9933 (aux_mem_lem_226 h2 γ h)] at hb
      rw [aux_sym_10603, norm_mul, norm_exp_eq_of_complex_lem_2]
      have e1 : (-((m : ℂ) * aux_decl_318 (aux_sym_47 γ.1 τ) v)).im = -(m * (aux_decl_318 (aux_sym_47 γ.1 τ) v).im) := by simp
      rw [e1]
      generalize (aux_decl_318 (aux_sym_47 γ.1 τ) v).im = R at hb ⊢
      calc _ ≤ C * ‖(den γ.1 τ).det‖ ^ k * Real.exp (2 * Real.pi * m * -R) *
            Real.exp (-2 * Real.pi * -(m * R)) := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
        _ = C * ‖(den γ.1 τ).det‖ ^ k := by
          rw [mul_assoc, ← Real.exp_add, show 2 * Real.pi * m * -R + -2 * Real.pi * -(m * R) = 0 by ring,
            Real.exp_zero, mul_one]
  · rintro ⟨hh, hi, he, hb⟩
    refine ⟨hh, fun γ hγ τ h z => ?_, fun τ h z a₀ b₀ => ?_, fun γ c hc => ?_⟩
    · obtain ⟨v, rfl⟩ := aux_surjective_lem_49 h z
      rw [aux_eq_lem_9615 h2 γ h v, aux_eq_lem_105 m f (aux_sym_47 γ.1 τ) (toR (aux_sym_345 γ.1) *ᵥ v), hi γ hγ τ h v, aux_eq_lem_105 m f τ v, complex_lem_61 h2 γ h v,
        mul_add, aux_eq_lem_4171]
      ring
    · obtain ⟨v, rfl⟩ := aux_surjective_lem_49 h z
      rw [← aux_lem_8407 τ v a₀ b₀, aux_eq_lem_105 m f τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)), he τ h v (Sum.elim b₀ (-a₀)),
        aux_eq_lem_105 m f τ v]
      exact eq_of_complex_lem_958 _ _ (complex_sum_lem_29 h.1 m v a₀ b₀)
    · obtain ⟨C, hC⟩ := hb γ c hc
      refine ⟨C, fun τ h hp z => ?_⟩
      obtain ⟨v, rfl⟩ := aux_surjective_lem_49 (aux_mem_lem_226 h2 γ h) z
      have aux_sym_6589 := hC τ h hp v
      rw [aux_eq_lem_9933 (aux_mem_lem_226 h2 γ h), aux_eq_lem_105 m f (aux_sym_47 γ.1 τ) v, norm_mul, norm_exp_eq_of_complex_lem_2]
      have e1 : ((m : ℂ) * aux_decl_318 (aux_sym_47 γ.1 τ) v).im = m * (aux_decl_318 (aux_sym_47 γ.1 τ) v).im := by simp
      rw [e1]
      generalize (aux_decl_318 (aux_sym_47 γ.1 τ) v).im = R
      refine (mul_le_mul_of_nonneg_right aux_sym_6589 (Real.exp_pos _).le).trans_eq ?_
      congr 2; ring

end MatrixDetNs13

theorem aux_lem_14128 (h2 : AuxNs459) : matrixSubgroupComplexDef_3 := fun _ =>
  ⟨fun _ h => ⟨MatrixDetNs13.aux_surjective_lem_49 h, fun γ v => MatrixDetNs13.aux_eq_lem_9615 h2 γ h v⟩, fun Γ k m f => MatrixDetNs13.aux_sym_211 h2 Γ k m f⟩

end aux_sym_2832.aux_sym_220
