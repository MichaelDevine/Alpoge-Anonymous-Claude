import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix Complex
open scoped ComplexOrder

variable {g : ℕ}

private def aux_sym_1845 (a : AuxNs196 g ℂ) (τ : aux_sym_3628 g) : aux_sym_3628 g := a.toBlocks₁₁ * τ + a.toBlocks₁₂

private def aux_decl_84 (a : AuxNs196 g ℂ) (τ : aux_sym_3628 g) : aux_sym_3628 g := a.toBlocks₂₁ * τ + a.toBlocks₂₂

private def complexDef_30 (a : AuxNs196 g ℂ) : Prop :=
  a ∈ symplecticGroup (Fin g) ℂ ∧ a.map (starRingEnd ℂ) = a

private theorem eq_of_ring_hom_lem_8 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

private theorem mem_of_ring_hom_lem_3 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {a : AuxNs196 g R} (h : a ∈ symplecticGroup (Fin g) R) : a.map f ∈ symplecticGroup (Fin g) S := by
  rw [SymplecticGroup.mem_iff] at h ⊢
  have := congrArg (fun M => M.map f) h
  simpa [Matrix.map_mul, transpose_map, eq_of_ring_hom_lem_8] using this

private theorem complex_lem_228 {α : AuxNs196 g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) :
    complexDef_30 (α.map (Rat.cast : ℚ → ℂ)) := by
  refine ⟨mem_of_ring_hom_lem_3 (Rat.castHom ℂ) h, ?_⟩
  ext i j
  simp

private theorem complex_lem_258 (γ : aux_sym_5458 g) : complexDef_30 (γ.1.map (Int.cast : ℤ → ℂ)) := by
  refine ⟨mem_of_ring_hom_lem_3 (Int.castRingHom ℂ) γ.2, ?_⟩
  ext i j
  simp

private theorem aux_eq_zero_lem_68 {R : Type} [CommRing R] {a : AuxNs196 g R}
    (h : a ∈ symplecticGroup (Fin g) R) :
    a.toBlocks₂₁ᵀ * a.toBlocks₁₁ - a.toBlocks₁₁ᵀ * a.toBlocks₂₁ = 0 ∧
    a.toBlocks₂₁ᵀ * a.toBlocks₁₂ - a.toBlocks₁₁ᵀ * a.toBlocks₂₂ = -1 ∧
    a.toBlocks₂₂ᵀ * a.toBlocks₁₁ - a.toBlocks₁₂ᵀ * a.toBlocks₂₁ = 1 ∧
    a.toBlocks₂₂ᵀ * a.toBlocks₁₂ - a.toBlocks₁₂ᵀ * a.toBlocks₂₂ = 0 := by
  rw [SymplecticGroup.mem_iff'] at h
  rw [← fromBlocks_toBlocks a] at h
  simp only [fromBlocks_transpose, J, fromBlocks_multiply, fromBlocks_inj] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero, neg_mul,
    ← sub_eq_add_neg] at h
  exact h

private theorem aux_eq_lem_7767 {A B C D τ X : aux_sym_3628 g} (h₁ : Cᵀ * A - Aᵀ * C = 0)
    (h₂ : Cᵀ * B - Aᵀ * D = -1) (h₃ : Dᵀ * A - Bᵀ * C = 1) (h₄ : Dᵀ * B - Bᵀ * D = 0) :
    (X * Cᵀ + Dᵀ) * (A * τ + B) - (X * Aᵀ + Bᵀ) * (C * τ + D) = τ - X := by
  have e : (X * Cᵀ + Dᵀ) * (A * τ + B) - (X * Aᵀ + Bᵀ) * (C * τ + D) =
      X * (Cᵀ * A - Aᵀ * C) * τ + X * (Cᵀ * B - Aᵀ * D) + (Dᵀ * A - Bᵀ * C) * τ +
        (Dᵀ * B - Bᵀ * D) := by noncomm_ring
  rw [e, h₁, h₂, h₃, h₄]
  noncomm_ring

private theorem eq_of_complex_lem_594 {a : AuxNs196 g ℂ} (ha : a ∈ symplecticGroup (Fin g) ℂ) {τ : aux_sym_3628 g}
    (hτ : τ.IsSymm) : (aux_decl_84 a τ)ᵀ * aux_sym_1845 a τ = (aux_sym_1845 a τ)ᵀ * aux_decl_84 a τ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := aux_eq_zero_lem_68 ha
  have e := aux_eq_lem_7767 (X := τ) (τ := τ) h₁ h₂ h₃ h₄
  rw [sub_self, sub_eq_zero] at e
  have hT : τᵀ = τ := hτ
  simp only [aux_decl_84, aux_sym_1845, transpose_add, transpose_mul, hT]
  exact e

private theorem eq_of_matrix_complex_lem_232 {m n : Type} {M : Matrix m n ℂ}
    (h : M.map (starRingEnd ℂ) = M) : Mᴴ = Mᵀ := by
  ext i j
  simpa using congrFun (congrFun h j) i

private theorem eq_of_complex_lem_310 {a : AuxNs196 g ℂ} (ha : complexDef_30 a) (τ : aux_sym_3628 g) :
    (aux_decl_84 a τ)ᴴ * aux_sym_1845 a τ - (aux_sym_1845 a τ)ᴴ * aux_decl_84 a τ = τ - τᴴ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := aux_eq_zero_lem_68 ha.1
  have hb : ∀ M : aux_sym_3628 g, (M = a.toBlocks₁₁ ∨ M = a.toBlocks₁₂ ∨ M = a.toBlocks₂₁ ∨
      M = a.toBlocks₂₂) → Mᴴ = Mᵀ := by
    intro M hM
    apply eq_of_matrix_complex_lem_232
    rcases hM with rfl | rfl | rfl | rfl <;> (conv_rhs => rw [← ha.2]) <;> rfl
  simp only [aux_decl_84, aux_sym_1845, conjTranspose_add, conjTranspose_mul, hb _ (Or.inl rfl),
    hb _ (Or.inr (Or.inl rfl)), hb _ (Or.inr (Or.inr (Or.inl rfl))),
    hb _ (Or.inr (Or.inr (Or.inr rfl)))]
  exact aux_eq_lem_7767 h₁ h₂ h₃ h₄

private theorem aux_eq_lem_1650 {τ : aux_sym_3628 g} (hτ : τ.IsSymm) :
    τ - τᴴ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  have e : τ j i = τ i j := by simpa using congrFun (congrFun hτ i) j
  simp [conjTranspose_apply, e, Complex.ext_iff]
  ring

private theorem complex_of_matrix_lem_10 (Y : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) :
    star (fun i => (x i : ℂ)) ⬝ᵥ (Y.map ofReal *ᵥ fun i => (x i : ℂ)) =
      ((x ⬝ᵥ (Y *ᵥ x) : ℝ) : ℂ) := by
  simp [dotProduct, mulVec]

private theorem complex_of_matrix_lem_72 (Y : Matrix (Fin g) (Fin g) ℝ) (hY : Y.IsHermitian)
    (v : Fin g → ℂ) : star v ⬝ᵥ (Y.map ofReal *ᵥ v) =
      (((fun i => (v i).re) ⬝ᵥ (Y *ᵥ fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ (Y *ᵥ fun i => (v i).im) : ℝ) : ℂ) := by
  have hs : ∀ i j, Y i j = Y j i := fun i j => by simpa using congrFun (congrFun hY j) i
  apply Complex.ext
  · simp [dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib]
  · simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, map_apply, mul_im, mul_re,
      conj_re, conj_im, ofReal_re, ofReal_im, RCLike.star_def, Complex.im_sum]
    simp only [Finset.sum_add_distrib, zero_mul, sub_zero, add_zero, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm (f := fun x y => (v x).im * (Y x y * (v y).re)), add_neg_eq_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs]
    ring

private theorem of_matrix_lem_306 {Y : Matrix (Fin g) (Fin g) ℝ} (h : (Y.map ofReal).PosDef) :
    Y.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    have := congrFun (congrFun h.1 i) j
    simpa [conjTranspose_apply] using this
  · have hx' : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0; apply hx; ext i; simpa using congrFun h0 i
    have := h.dotProduct_mulVec_pos hx'
    rw [complex_of_matrix_lem_10] at this
    simpa using (Complex.zero_lt_real.mp this)

private theorem of_matrix_lem_264 {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    (Y.map ofReal).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (h.1.map _ fun r => by simp) fun v aux_sym_6589 => ?_
  rw [complex_of_matrix_lem_72 Y h.1 v]
  have nonneg : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ (Y *ᵥ x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · simpa using (h.dotProduct_mulVec_pos hx).le
  apply Complex.zero_lt_real.mpr
  by_cases ha : (fun i => (v i).re) = 0
  · have hb : (fun i => (v i).im) ≠ 0 := by
      intro hb; apply aux_sym_6589; funext i
      exact Complex.ext (by simpa using congrFun ha i) (by simpa using congrFun hb i)
    have := h.dotProduct_mulVec_pos hb
    simp only [star_trivial] at this
    linarith [nonneg fun i => (v i).re]
  · have := h.dotProduct_mulVec_pos ha
    simp only [star_trivial] at this
    linarith [nonneg fun i => (v i).im]

private theorem det_ne_zero_of_complex_lem_3 {a : AuxNs196 g ℂ} (ha : complexDef_30 a) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    (aux_decl_84 a τ).det ≠ 0 := by
  intro h0
  obtain ⟨v, aux_sym_6589, h_step_54861⟩ := exists_mulVec_eq_zero_iff.mpr h0
  have hpos := (of_matrix_lem_264 hτ.2).dotProduct_mulVec_pos aux_sym_6589
  have e := eq_of_complex_lem_310 ha τ
  rw [aux_eq_lem_1650 hτ.1] at e
  have h : star v ⬝ᵥ (((aux_decl_84 a τ)ᴴ * aux_sym_1845 a τ - (aux_sym_1845 a τ)ᴴ * aux_decl_84 a τ) *ᵥ v) = 0 := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h_step_54861, mulVec_zero, sub_zero,
      dotProduct_mulVec, ← star_mulVec, h_step_54861, star_zero, zero_dotProduct]
  rw [e, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h
  rcases h with h | h
  · simp [Complex.ext_iff] at h
  · exact hpos.ne' h

private theorem mem_of_complex_lem_80 {a : AuxNs196 g ℂ} (ha : complexDef_30 a) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_1845 a τ * (aux_decl_84 a τ)⁻¹ ∈ aux_sym_5808 g := by
  set P := aux_sym_1845 a τ with hP
  set M := aux_decl_84 a τ with hM
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_complex_lem_3 ha hτ)
  have h_step_24407 : M * M⁻¹ = 1 := mul_nonsing_inv M hu
  have hsym : (P * M⁻¹).IsSymm := by
    have e := eq_of_complex_lem_594 ha.1 hτ.1
    show (P * M⁻¹)ᵀ = P * M⁻¹
    calc (P * M⁻¹)ᵀ = (M⁻¹)ᵀ * (Pᵀ * M) * M⁻¹ := by
          rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, h_step_24407, mul_one]
      _ = (M⁻¹)ᵀ * (Mᵀ * P) * M⁻¹ := by rw [e]
      _ = (M * M⁻¹)ᵀ * P * M⁻¹ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = P * M⁻¹ := by rw [h_step_24407, transpose_one, Matrix.one_mul]
  refine ⟨hsym, of_matrix_lem_306 ?_⟩
  have hIm : ((P * M⁻¹).map im).map ofReal = (M⁻¹)ᴴ * (τ.map im).map ofReal * M⁻¹ := by
    have h2 : (2 * I : ℂ) ≠ 0 := by simp
    apply smul_right_injective _ h2
    simp only
    have hMM' : (M⁻¹)ᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, h_step_24407, conjTranspose_one]
    rw [← aux_eq_lem_1650 hsym, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← aux_eq_lem_1650 hτ.1, ← eq_of_complex_lem_310 ha τ, conjTranspose_mul,
      Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hMM', Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [← hP, ← hM, h_step_24407, Matrix.mul_one]
  rw [hIm]
  exact (of_matrix_lem_264 hτ.2).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_nonsing_inv_det _ hu)))

private theorem eq_of_complex_lem_68 (b a : AuxNs196 g ℂ) :
    (b * a).toBlocks₁₁ = b.toBlocks₁₁ * a.toBlocks₁₁ + b.toBlocks₁₂ * a.toBlocks₂₁ ∧
    (b * a).toBlocks₁₂ = b.toBlocks₁₁ * a.toBlocks₁₂ + b.toBlocks₁₂ * a.toBlocks₂₂ ∧
    (b * a).toBlocks₂₁ = b.toBlocks₂₁ * a.toBlocks₁₁ + b.toBlocks₂₂ * a.toBlocks₂₁ ∧
    (b * a).toBlocks₂₂ = b.toBlocks₂₁ * a.toBlocks₁₂ + b.toBlocks₂₂ * a.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, mul_apply, Fintype.sum_sum_type]

private theorem eq_of_det_complex_lem_9 (b a : AuxNs196 g ℂ) (τ : aux_sym_3628 g) (hu : IsUnit (aux_decl_84 a τ).det) :
    aux_sym_1845 (b * a) τ = aux_sym_1845 b (aux_sym_1845 a τ * (aux_decl_84 a τ)⁻¹) * aux_decl_84 a τ ∧
    aux_decl_84 (b * a) τ = aux_decl_84 b (aux_sym_1845 a τ * (aux_decl_84 a τ)⁻¹) * aux_decl_84 a τ := by
  have h := nonsing_inv_mul (aux_decl_84 a τ) hu
  obtain ⟨h_step_38993, e₁₂, h_step_26983, h_step_39641⟩ := eq_of_complex_lem_68 b a
  simp only [aux_sym_1845, aux_decl_84] at h ⊢
  rw [h_step_38993, e₁₂, h_step_26983, h_step_39641]
  constructor <;>
  · simp only [add_mul, Matrix.mul_assoc, h, Matrix.mul_one]
    noncomm_ring

private theorem of_complex_lem_307 (b a : AuxNs196 g ℂ) (τ : aux_sym_3628 g) (hu : IsUnit (aux_decl_84 a τ).det) :
    aux_sym_1845 (b * a) τ * (aux_decl_84 (b * a) τ)⁻¹ =
      aux_sym_1845 b (aux_sym_1845 a τ * (aux_decl_84 a τ)⁻¹) * (aux_decl_84 b (aux_sym_1845 a τ * (aux_decl_84 a τ)⁻¹))⁻¹ := by
  obtain ⟨h₁, h₂⟩ := eq_of_det_complex_lem_9 b a τ hu
  rw [h₁, h₂, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (aux_decl_84 a τ),
    mul_nonsing_inv _ hu, Matrix.one_mul]

private theorem eq_of_det_complex_lem_2 (a : AuxNs196 g ℂ) (τ : aux_sym_3628 g) (hu : IsUnit (aux_decl_84 a τ).det) :
    fromRows (aux_sym_1845 a τ * (aux_decl_84 a τ)⁻¹) (1 : aux_sym_3628 g) = a * fromRows τ (1 : aux_sym_3628 g) * (aux_decl_84 a τ)⁻¹ := by
  have e : a * fromRows τ (1 : aux_sym_3628 g) = fromRows (aux_sym_1845 a τ) (aux_decl_84 a τ) := by
    conv_lhs => rw [← fromBlocks_toBlocks a]
    rw [fromBlocks_mul_fromRows]
    simp [aux_sym_1845, aux_decl_84]
  rw [e, fromRows_mul, mul_nonsing_inv _ hu]

private theorem aux_eq_lem_1040 (aux_sym_9303 : AuxNs382) {α : AuxNs196 g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) {τ : aux_sym_3628 g}
    (hτ : τ ∈ aux_sym_5808 g) : aux_sym_822 (complexDef_601 α τ) = toR α * aux_sym_822 τ * (toR α)⁻¹ := by
  set a := α.map (Rat.cast : ℚ → ℂ)
  have ha := complex_lem_228 hα
  have hu : IsUnit (aux_decl_84 a τ).det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_complex_lem_3 ha hτ)
  have hτ' : complexDef_601 α τ ∈ aux_sym_5808 g := mem_of_complex_lem_80 ha hτ
  have hR : toR α ∈ symplecticGroup (Fin g) ℝ := mem_of_ring_hom_lem_3 (Rat.castHom ℝ) hα
  have h_step_22021 : (toR α).map ofReal = a := by ext i j; simp [toR, a]
  have hmul : ∀ M N : AuxNs196 g ℝ, (M * N).map ofReal = M.map ofReal * N.map ofReal :=
    fun M N => Matrix.map_mul (f := ofRealHom)
  have h_step_39345 : ((toR α)⁻¹).map ofReal = a⁻¹ := by
    refine (inv_eq_left_inv ?_).symm
    rw [← h_step_22021, ← hmul, nonsing_inv_mul _ (SymplecticGroup.symplectic_det hR)]
    simp
  have aux_sym_9233 : a⁻¹ * a = 1 := nonsing_inv_mul _ (SymplecticGroup.symplectic_det ha.1)
  have hcx : auxDef_6068 τ (aux_sym_822 τ) := (((aux_sym_9303 g).1 τ hτ).2.2.2.2 (aux_sym_822 τ)).mpr rfl
  refine ((((aux_sym_9303 g).1 _ hτ').2.2.2.2 _).mp ?_).symm
  show (toR α * aux_sym_822 τ * (toR α)⁻¹).map ofReal * fromRows (complexDef_601 α τ) (1 : aux_sym_3628 g) =
    I • fromRows (complexDef_601 α τ) (1 : aux_sym_3628 g)
  have aux_sym_10077 : fromRows (complexDef_601 α τ) (1 : aux_sym_3628 g) = a * fromRows τ (1 : aux_sym_3628 g) * (aux_decl_84 a τ)⁻¹ :=
    eq_of_det_complex_lem_2 a τ hu
  rw [hmul, hmul, h_step_22021, h_step_39345, aux_sym_10077]
  calc a * (aux_sym_822 τ).map ofReal * a⁻¹ * (a * fromRows τ (1 : aux_sym_3628 g) * (aux_decl_84 a τ)⁻¹)
      = a * ((aux_sym_822 τ).map ofReal * fromRows τ (1 : aux_sym_3628 g)) * (aux_decl_84 a τ)⁻¹ := by
        rw [show ∀ (X : AuxNs196 g ℂ) (Ω : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ) (N : aux_sym_3628 g),
            a * X * a⁻¹ * (a * Ω * N) = a * X * (a⁻¹ * a) * Ω * N from
            fun X Ω N => by simp only [Matrix.mul_assoc], aux_sym_9233, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = I • (a * fromRows τ (1 : aux_sym_3628 g) * (aux_decl_84 a τ)⁻¹) := by
        rw [hcx, Matrix.mul_smul, Matrix.smul_mul]

private theorem continuous_of_complex_lem_43 {a : AuxNs196 g ℂ} (ha : complexDef_30 a) :
    ContinuousOn (fun τ => aux_sym_1845 a τ * (aux_decl_84 a τ)⁻¹) (aux_sym_5808 g) := by
  intro τ hτ
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
  · exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt
  · refine ContinuousAt.comp (continuousAt_matrix_inv _ ?_)
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (det_ne_zero_of_complex_lem_3 ha hτ)

theorem aux_lem_15994 : AuxNs459 := by
  intro g
  have h_step_27192 : ∀ (α : AuxNs196 g ℚ) (τ : aux_sym_3628 g),
      complexDef_601 α τ = aux_sym_1845 (α.map (Rat.cast : ℚ → ℂ)) τ * (aux_decl_84 (α.map (Rat.cast : ℚ → ℂ)) τ)⁻¹ :=
    fun _ _ => rfl
  refine ⟨fun γ τ => ?_, fun γ => ?_, fun τ => ?_, fun α hα => ?_⟩
  · have e : (aux_sym_345 γ).map (Rat.cast : ℚ → ℂ) = γ.map (Int.cast : ℤ → ℂ) := by
      ext i j
      simp [aux_sym_345]
    rw [h_step_27192, e]
    rfl
  · refine ⟨mem_of_ring_hom_lem_3 (Int.castRingHom ℚ) γ.2, fun τ hτ => ?_⟩
    have aux_sym_8036 : (den γ.1 τ).det ≠ 0 := det_ne_zero_of_complex_lem_3 (complex_lem_258 γ) hτ
    refine ⟨aux_sym_8036, fun δ => ?_⟩
    have e : ((δ * γ).1).map (Int.cast : ℤ → ℂ) =
        δ.1.map (Int.cast : ℤ → ℂ) * γ.1.map (Int.cast : ℤ → ℂ) :=
      Matrix.map_mul (f := Int.castRingHom ℂ)
    exact (e ▸ (eq_of_det_complex_lem_9 (δ.1.map (Int.cast : ℤ → ℂ)) (γ.1.map (Int.cast : ℤ → ℂ)) τ
      (isUnit_iff_ne_zero.mpr aux_sym_8036)).2 :)
  · have e₁ : (1 : AuxNs196 g ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks 1 0 0 1 := by
      rw [fromBlocks_one]
      simp
    have e₂ : (-1 : AuxNs196 g ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks (-1) 0 0 (-1) := by
      ext (i | i) (j | j) <;> simp [one_apply, apply_ite]
    have hneg : (-1 : aux_sym_3628 g)⁻¹ = -1 := inv_eq_left_inv (by simp)
    refine ⟨?_, ?_⟩
    · rw [h_step_27192, e₁]
      simp only [aux_sym_1845, aux_decl_84, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, inv_one,
        Matrix.mul_one]
    · simp [h_step_27192, e₂, aux_sym_1845, aux_decl_84, hneg]
  · have ha := complex_lem_228 hα
    refine ⟨continuous_of_complex_lem_43 ha, fun τ hτ => ⟨mem_of_complex_lem_80 ha hτ, aux_eq_lem_1040 aux_lem_18853 hα hτ,
      fun β _ => ?_⟩⟩
    have e : (β * α).map (Rat.cast : ℚ → ℂ) = β.map (Rat.cast : ℚ → ℂ) * α.map (Rat.cast : ℚ → ℂ) :=
      Matrix.map_mul (f := Rat.castHom ℂ)
    rw [h_step_27192, h_step_27192 β, h_step_27192 α, e]
    exact of_complex_lem_307 _ _ τ (isUnit_iff_ne_zero.mpr (det_ne_zero_of_complex_lem_3 ha hτ))

end aux_sym_9078
