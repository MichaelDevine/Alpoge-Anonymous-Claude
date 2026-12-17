import Mathlib
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma aux_eq_lem_4539 (t u : aux_sym_3628 g) : aux_sym_9036 t * aux_sym_1179 u = u - t := by
  simp [aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows, sub_eq_add_neg]

private lemma aux_eq_lem_12795 (u D : aux_sym_3628 g) (h₁ : D * D⁻¹ = 1) (h₂ : D⁻¹ * D = 1) :
    aux_sym_1179 (u + D) * D⁻¹ * aux_sym_9036 u - aux_sym_1179 u * D⁻¹ * aux_sym_9036 (u + D) = 1 := by
  have hl : ∀ X : aux_sym_3628 g, D * (D⁻¹ * X) = X := fun X => by rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  simp only [aux_sym_1179, aux_sym_9036]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_fromCols D⁻¹, mul_fromCols D⁻¹, fromRows_mul_fromCols,
    fromRows_mul_fromCols, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, h₁, h₂, hl]
    abel

private lemma aux_eq_lem_1549 (u D W s : aux_sym_3628 g) (hD : D⁻¹ * D = 1) (hW : W * (D⁻¹ + s) = 1) :
    (1 + aux_sym_1179 u * s * aux_sym_9036 u) * aux_sym_1179 (u + D) = aux_sym_1179 (u + W) * (1 + s * D) := by
  have h_step_15989 : W + W * s * D = D := by
    calc W + W * s * D = W * (D⁻¹ + s) * D := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc W D⁻¹ D, hD, Matrix.mul_one]
      _ = D := by rw [hW, Matrix.one_mul]
  have h_step_2030 : (u + W) * (1 + s * D) = u + D + u * s * D := by
    have h : (u + W) * (1 + s * D) = u + u * s * D + (W + W * s * D) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [h, h_step_15989]; abel
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (aux_sym_1179 u * s), aux_eq_lem_4539, add_sub_cancel_left]
  simp only [aux_sym_1179, fromRows_mul, h_step_2030, Matrix.one_mul]
  ext (i | i) j <;> simp [add_assoc]

private lemma aux_eq_lem_8111 (u D W s : aux_sym_3628 g) (hD : D * D⁻¹ = 1) (hW : (D⁻¹ + s) * W = 1) :
    aux_sym_9036 (u + D) * (1 - aux_sym_1179 u * s * aux_sym_9036 u) = (1 + D * s) * aux_sym_9036 (u + W) := by
  have h_step_5674 : W + D * s * W = D := by
    calc W + D * s * W = D * (D⁻¹ + s) * W := by
          rw [Matrix.mul_add, Matrix.add_mul, hD, Matrix.one_mul]
      _ = D := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have h_step_2030 : (1 + D * s) * (-(u + W)) = -(u + D) + D * s * (-u) := by
    have h : (1 + D * s) * (-(u + W)) = -(u + D * s * u) - (W + D * s * W) := by
      simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    rw [h, h_step_5674, Matrix.mul_neg]; abel
  have h1 : aux_sym_9036 (u + D) * (aux_sym_1179 u * s * aux_sym_9036 u) = -(D * s * aux_sym_9036 u) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_eq_lem_4539, sub_add_cancel_left, Matrix.neg_mul,
      Matrix.neg_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, h1, sub_neg_eq_add]
  simp only [aux_sym_9036, mul_fromCols, h_step_2030, Matrix.mul_one]
  ext i (j | j) <;> simp

private lemma aux_eq_lem_11459 (u D W s : aux_sym_3628 g) (hD : D * D⁻¹ = 1) (hW : (D⁻¹ + s) * W = 1) :
    (1 - aux_sym_1179 u * s * aux_sym_9036 u) * aux_sym_1179 (u + W) = aux_sym_1179 (u + D) * (1 - s * W) := by
  have h_step_5674 : W + D * s * W = D := by
    calc W + D * s * W = D * (D⁻¹ + s) * W := by
          rw [Matrix.mul_add, Matrix.add_mul, hD, Matrix.one_mul]
      _ = D := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have h_step_2030 : (u + D) * (1 - s * W) = u + W - u * s * W := by
    have h : (u + D) * (1 - s * W) = u - u * s * W + (D - D * s * W) := by
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [h, sub_eq_of_eq_add h_step_5674.symm]; abel
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (aux_sym_1179 u * s), aux_eq_lem_4539, add_sub_cancel_left]
  simp only [aux_sym_1179, fromRows_mul, h_step_2030, Matrix.one_mul]
  ext (i | i) j <;> simp [sub_eq_add_neg]

private lemma aux_eq_zero_lem_427 (τ₀ s : aux_sym_3628 g) : aux_sym_6817 τ₀ s * aux_sym_6817 τ₀ s = 0 := by
  simp only [aux_sym_6817, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (aux_sym_9036 (aux_sym_2528 τ₀)) (aux_sym_1179 (aux_sym_2528 τ₀)), aux_eq_lem_4539, sub_self]
  simp

private lemma eq_of_complex_lem_851 (τ : aux_sym_3628 g) (hτ : (τ.map im).PosDef) (c : ℂ) (hc : c * c = -1) (z : aux_sym_3628 g)
    (hz : z = (τ.map re).map ofReal + c • (τ.map im).map ofReal) :
    toC (aux_sym_822 τ) * aux_sym_1179 z = c • aux_sym_1179 z ∧ aux_sym_9036 z * toC (aux_sym_822 τ) = -c • aux_sym_9036 z := by
  set F : Matrix (Fin g) (Fin g) ℝ →+* aux_sym_3628 g := (ofRealHom : ℝ →+* ℂ).mapMatrix
  have hF : ∀ A : Matrix (Fin g) (Fin g) ℝ, A.map ofReal = F A := fun _ => rfl
  have aux_sym_6395 : IsUnit (τ.map im).det := (Matrix.isUnit_iff_isUnit_det _).1 hτ.isUnit
  have h₁ : F (τ.map im) * F (τ.map im)⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ aux_sym_6395, map_one]
  have h₂ : F (τ.map im)⁻¹ * F (τ.map im) = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ aux_sym_6395, map_one]
  have h₁' : ∀ M : aux_sym_3628 g, F (τ.map im) * (F (τ.map im)⁻¹ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have h₂' : ∀ M : aux_sym_3628 g, F (τ.map im)⁻¹ * (F (τ.map im) * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h₂, Matrix.one_mul]
  have hcx : toC (aux_sym_822 τ) = fromBlocks (F (τ.map re) * F (τ.map im)⁻¹)
      (-(F (τ.map im) + F (τ.map re) * F (τ.map im)⁻¹ * F (τ.map re))) (F (τ.map im)⁻¹)
      (-(F (τ.map im)⁻¹ * F (τ.map re))) := by
    rw [toC, aux_sym_822, fromBlocks_map]
    simp only [hF, map_mul, map_add, map_neg]
  rw [hF, hF] at hz
  subst hz
  have hr : ∀ (A B : aux_sym_3628 g), c • fromRows A B = fromRows (c • A) (c • B) := fun A B => by
    ext (i | i) j <;> simp
  have hl : ∀ (A B : aux_sym_3628 g), -c • fromCols A B = fromCols (-c • A) (-c • B) := fun A B => by
    ext i (j | j) <;> simp
  refine ⟨?_, ?_⟩
  · rw [hcx, aux_sym_1179, fromBlocks_mul_fromRows, hr]
    congr 1
    · simp only [mul_add, Matrix.mul_smul, Matrix.mul_assoc, h₂, Matrix.mul_one, smul_add, smul_smul,
        hc, neg_one_smul, neg_add]
      abel
    · simp only [mul_add, Matrix.mul_smul, h₂, Matrix.mul_one]
      abel
  · rw [hcx, aux_sym_9036, fromCols_mul_fromBlocks, hl]
    congr 1
    · simp only [Matrix.one_mul, Matrix.neg_mul, add_mul, Matrix.smul_mul, h₁, neg_add, neg_smul]
      abel
    · simp only [Matrix.one_mul, Matrix.mul_neg, add_mul, Matrix.smul_mul, Matrix.mul_assoc,
        h₁', neg_neg, smul_add, smul_neg, smul_smul, hc, neg_smul, one_smul, neg_add, neg_mul]
      abel

private lemma aux_eq_lem_13786 (τ : aux_sym_3628 g) : τ = (τ.map re).map ofReal + I • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp

private lemma aux_lem_29184 (τ : aux_sym_3628 g) : aux_sym_2528 τ = (τ.map re).map ofReal + (-I) • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp [aux_sym_2528]

private lemma aux_eq_lem_4462 {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_255 τ * aux_sym_1179 τ = aux_sym_1179 τ := by
  rw [aux_sym_255, Matrix.smul_mul, (eq_of_complex_lem_851 τ hτ.2 I I_mul_I τ (aux_eq_lem_13786 τ)).1, smul_smul]
  simp

private lemma aux_eq_lem_6189 {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_255 τ * aux_sym_1179 (aux_sym_2528 τ) = -aux_sym_1179 (aux_sym_2528 τ) := by
  rw [aux_sym_255, Matrix.smul_mul, (eq_of_complex_lem_851 τ hτ.2 (-I) (by simp) (aux_sym_2528 τ) (aux_lem_29184 τ)).1, smul_smul]
  simp

private lemma aux_eq_lem_3725 {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_9036 (aux_sym_2528 τ) * aux_sym_255 τ = aux_sym_9036 (aux_sym_2528 τ) := by
  rw [aux_sym_255, Matrix.mul_smul, (eq_of_complex_lem_851 τ hτ.2 (-I) (by simp) (aux_sym_2528 τ) (aux_lem_29184 τ)).2, smul_smul]
  simp

private lemma aux_eq_lem_6619 {τ₀ : aux_sym_3628 g} (h_step_13602 : τ₀ ∈ aux_sym_5808 g) (s : aux_sym_3628 g) :
    aux_sym_6817 τ₀ s * aux_sym_255 τ₀ = aux_sym_6817 τ₀ s ∧ aux_sym_255 τ₀ * aux_sym_6817 τ₀ s = -aux_sym_6817 τ₀ s := by
  refine ⟨?_, ?_⟩
  · rw [aux_sym_6817, Matrix.mul_assoc, aux_eq_lem_3725 h_step_13602]
  · simp only [aux_sym_6817, ← Matrix.mul_assoc, aux_eq_lem_6189 h_step_13602, Matrix.neg_mul]

private lemma complex_eq_zero_of_det_lem_2 {τ₀ : aux_sym_3628 g} (h_step_13602 : τ₀ ∈ aux_sym_5808 g) (hD : IsUnit (τ₀ - aux_sym_2528 τ₀).det)
    (s : aux_sym_3628 g) (hs : IsUnit ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s).det) (w : aux_decl_822 g ℂ) (hw : AuxNs5301 w (auxDef_12087 τ₀ s)) :
    aux_sym_9036 τ₀ * (1 - aux_sym_6817 τ₀ s) * aux_sym_387 w (aux_sym_255 τ₀ + (2 : ℂ) • aux_sym_6817 τ₀ s) * (1 + aux_sym_6817 τ₀ s) * aux_sym_1179 τ₀ = 0 := by
  have hD1 : (τ₀ - aux_sym_2528 τ₀) * (τ₀ - aux_sym_2528 τ₀)⁻¹ = 1 := mul_nonsing_inv _ hD
  have aux_sym_8433 : (τ₀ - aux_sym_2528 τ₀)⁻¹ * (τ₀ - aux_sym_2528 τ₀) = 1 := nonsing_inv_mul _ hD
  have aux_sym_6200 : ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s) * ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s)⁻¹ = 1 := mul_nonsing_inv _ hs
  have aux_sym_4620 : ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s)⁻¹ * ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s) = 1 := nonsing_inv_mul _ hs
  have h_step_53595 : aux_sym_2528 τ₀ + (τ₀ - aux_sym_2528 τ₀) = τ₀ := add_sub_cancel _ _
  have hξ : aux_sym_6817 τ₀ s = aux_sym_1179 (aux_sym_2528 τ₀) * s * aux_sym_9036 (aux_sym_2528 τ₀) := rfl
  have hτ : auxDef_12087 τ₀ s = aux_sym_2528 τ₀ + ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s)⁻¹ := rfl
  have hR := aux_eq_lem_1549 (aux_sym_2528 τ₀) (τ₀ - aux_sym_2528 τ₀) _ s aux_sym_8433 aux_sym_4620
  have hL := aux_eq_lem_8111 (aux_sym_2528 τ₀) (τ₀ - aux_sym_2528 τ₀) _ s hD1 aux_sym_6200
  have hR' := aux_eq_lem_11459 (aux_sym_2528 τ₀) (τ₀ - aux_sym_2528 τ₀) _ s hD1 aux_sym_6200
  rw [h_step_53595, ← hξ, ← hτ] at hR hL hR'
  have aux_sym_5944 : aux_sym_255 τ₀ + (2 : ℂ) • aux_sym_6817 τ₀ s = (1 + aux_sym_6817 τ₀ s) * aux_sym_255 τ₀ * (1 - aux_sym_6817 τ₀ s) := by
    obtain ⟨h₁, h₂⟩ := aux_eq_lem_6619 h_step_13602 s
    rw [add_mul, Matrix.one_mul, h₁, mul_sub, Matrix.mul_one, add_mul, h₂, aux_eq_zero_lem_427, add_zero, two_smul]
    abel
  have hk : aux_sym_9036 (auxDef_12087 τ₀ s) * (aux_sym_255 τ₀ + (2 : ℂ) • aux_sym_6817 τ₀ s) * aux_sym_1179 (auxDef_12087 τ₀ s) = 0 := by
    rw [aux_sym_5944]
    simp only [Matrix.mul_assoc]
    rw [hR', ← Matrix.mul_assoc (aux_sym_255 τ₀), aux_eq_lem_4462 h_step_13602, ← Matrix.mul_assoc (1 + aux_sym_6817 τ₀ s), hR]
    simp only [← Matrix.mul_assoc, aux_eq_lem_4539, sub_self, Matrix.zero_mul]
  have hk' := (hw _).1 hk
  rw [Matrix.mul_assoc _ (1 + aux_sym_6817 τ₀ s), hR, hL]
  calc _ = (1 + (τ₀ - aux_sym_2528 τ₀) * s) * (aux_sym_9036 (auxDef_12087 τ₀ s) * aux_sym_387 w (aux_sym_255 τ₀ + (2 : ℂ) • aux_sym_6817 τ₀ s) *
        aux_sym_1179 (auxDef_12087 τ₀ s)) * (1 + s * (τ₀ - aux_sym_2528 τ₀)) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hk', Matrix.mul_zero, Matrix.zero_mul]

private lemma aux_eq_lem_5425 (v : aux_decl_822 g ℂ) (Y Z : AuxNs196 g ℂ) : aux_sym_387 v (Y + Z) = aux_sym_387 v Y + aux_sym_387 v Z := by
  ext i j
  simp [aux_sym_387, mul_add, Finset.sum_add_distrib]

private lemma aux_eq_lem_140 (v : aux_decl_822 g ℂ) (c : ℂ) (Y : AuxNs196 g ℂ) : aux_sym_387 v (c • Y) = c • aux_sym_387 v Y := by
  ext i j
  simp [aux_sym_387, Finset.mul_sum, mul_left_comm]

private lemma aux_eq_lem_4098 (v : aux_decl_822 g ℂ) (Y Z : AuxNs196 g ℂ) : aux_sym_387 v (Y - Z) = aux_sym_387 v Y - aux_sym_387 v Z := by
  ext i j
  simp [aux_sym_387, mul_sub, Finset.sum_sub_distrib]

private lemma complex_eq_lem_537 (v : aux_decl_822 g ℤ) (Y : AuxNs196 g ℝ) :
    aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (toC Y) = toC (aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) Y) := by
  ext i j
  simp [aux_sym_387, toC]

private lemma aux_sym_1751 (A B : AuxNs196 g ℝ) : toC (A * B) = toC A * toC B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma aux_sym_10480 (A B : AuxNs196 g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j
  simp [toC]

private lemma complex_eq_lem_73 (r : ℝ) (A : AuxNs196 g ℝ) : toC (r • A) = (r : ℂ) • toC A := by
  ext i j
  simp [toC]

private lemma eq_of_complex_lem_80 (Y : AuxNs196 g ℂ) : Y = toC (Y.map re) + I • toC (Y.map im) := by
  ext i j
  simp [toC, Complex.ext_iff]

private lemma eq_zero_of_matrix_complex_lem_19 {μ Q : AuxNs196 g ℂ} {a b : Matrix (aux_sym_6975 g) (Fin g) ℂ} {a' b' : Matrix (Fin g) (aux_sym_6975 g) ℂ}
    {E : aux_sym_3628 g} (hμ : μ * μ = 1) (hQ : μ * Q - Q * μ = -((2 : ℂ) • Q)) (hb : μ * b = -b) (hb' : b' * μ = b')
    (h1 : a * E * b' - b * E * a' = 1) (ha : a' * Q * a = 0) : Q = 0 := by
  have h_step_1772 : μ * Q = Q * μ - (2 : ℂ) • Q := by rw [← sub_eq_zero, ← sub_add, hQ]; simp
  have h_step_11976 : Q * μ = μ * Q + (2 : ℂ) • Q := by rw [h_step_1772]; abel
  have e1 : μ * (Q * b) = (-3 : ℂ) • (Q * b) := by
    rw [← Matrix.mul_assoc, h_step_1772, Matrix.sub_mul, Matrix.mul_assoc, hb, Matrix.smul_mul, Matrix.mul_neg]
    module
  have hQb : Q * b = 0 := by
    have h_step_256 : Q * b = (9 : ℂ) • (Q * b) := by
      calc Q * b = (μ * μ) * (Q * b) := by rw [hμ, Matrix.one_mul]
        _ = (9 : ℂ) • (Q * b) := by
          rw [Matrix.mul_assoc, e1, Matrix.mul_smul, e1, smul_smul]; norm_num
    have h_step_21241 : (8 : ℂ) • (Q * b) = 0 := by
      rw [show (8 : ℂ) = 9 - 1 by norm_num, sub_smul, ← h_step_256, one_smul, sub_self]
    exact (smul_eq_zero.1 h_step_21241).resolve_left (by norm_num)
  have e2 : b' * Q * μ = (3 : ℂ) • (b' * Q) := by
    rw [Matrix.mul_assoc, h_step_11976, Matrix.mul_add, ← Matrix.mul_assoc, hb', Matrix.mul_smul]
    module
  have h_step_53993 : b' * Q = 0 := by
    have h_step_256 : b' * Q = (9 : ℂ) • (b' * Q) := by
      calc b' * Q = b' * Q * (μ * μ) := by rw [hμ, Matrix.mul_one]
        _ = (9 : ℂ) • (b' * Q) := by
          rw [← Matrix.mul_assoc, e2, Matrix.smul_mul, e2, smul_smul]; norm_num
    have h_step_21241 : (8 : ℂ) • (b' * Q) = 0 := by
      rw [show (8 : ℂ) = 9 - 1 by norm_num, sub_smul, ← h_step_256, one_smul, sub_self]
    exact (smul_eq_zero.1 h_step_21241).resolve_left (by norm_num)
  have aux_sym_5336 : ∀ X : AuxNs196 g ℂ, b' * (Q * X) = 0 := fun X => by rw [← Matrix.mul_assoc, h_step_53993, Matrix.zero_mul]
  have aux_sym_5555 : ∀ X : Matrix (Fin g) (aux_sym_6975 g) ℂ, Q * (b * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, hQb, Matrix.zero_mul]
  have aux_sym_3657 : ∀ X : Matrix (Fin g) (aux_sym_6975 g) ℂ, a' * (Q * (a * X)) = 0 := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, Matrix.zero_mul]
  calc Q = (a * E * b' - b * E * a') * Q * (a * E * b' - b * E * a') := by
        rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = 0 := by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, aux_sym_5336, aux_sym_5555, aux_sym_3657, Matrix.mul_zero,
        sub_self]

private lemma complex_eq_zero_of_det_lem (h1 : AuxNs382) (h3 : aux_sym_6390) (h5 : aux_sym_3740) (h7 : aux_sym_5162) {τ₀ : aux_sym_3628 g}
    (h_step_13602 : τ₀ ∈ aux_sym_5808 g) (hD : IsUnit (τ₀ - aux_sym_2528 τ₀).det) {𝔥 : Lie g} {N : ℕ} {v : aux_decl_822 g ℤ}
    (hN : aux_sym_5787 𝔥 τ₀) (hA : aux_sym_7570 𝔥 τ₀) (hP : AuxNs244 𝔥 N v) :
    aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_255 τ₀) = (N : ℂ) • aux_sym_255 τ₀ ∧ ∀ s : aux_sym_3628 g, s.IsSymm →
      aux_sym_9036 τ₀ * (aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_6817 τ₀ s) - (N : ℂ) • aux_sym_6817 τ₀ s) * aux_sym_1179 τ₀ = 0 →
        s ∈ slice 𝔥 τ₀ := by
  obtain ⟨-, -, -, -, -, h_step_23906⟩ := h5 g 𝔥 τ₀ hN
  obtain ⟨heR, heN, -, h_step_22189⟩ := h_step_23906 N v hP
  have hK : ∀ A : AuxNs196 g ℝ, aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (toC (aux_sym_822 τ₀) * toC A - toC A * toC (aux_sym_822 τ₀)) =
      toC (aux_sym_822 τ₀) * aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (toC A) -
        aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (toC A) * toC (aux_sym_822 τ₀) := by
    intro A
    rw [← aux_sym_1751, ← aux_sym_1751, ← aux_sym_10480, complex_eq_lem_537, h_step_22189, complex_eq_lem_537, aux_sym_10480, aux_sym_1751, aux_sym_1751]
  have h_step_50760 : ∀ Y : AuxNs196 g ℂ, aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_255 τ₀ * Y - Y * aux_sym_255 τ₀) =
      aux_sym_255 τ₀ * aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) Y - aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) Y * aux_sym_255 τ₀ := by
    intro Y
    have hY := eq_of_complex_lem_80 Y
    have key : toC (aux_sym_822 τ₀) * Y - Y * toC (aux_sym_822 τ₀) =
        (toC (aux_sym_822 τ₀) * toC (Y.map re) - toC (Y.map re) * toC (aux_sym_822 τ₀)) +
          I • (toC (aux_sym_822 τ₀) * toC (Y.map im) - toC (Y.map im) * toC (aux_sym_822 τ₀)) := by
      conv_lhs => rw [hY]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    have h_step_16222 : aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (toC (aux_sym_822 τ₀) * Y - Y * toC (aux_sym_822 τ₀)) =
        toC (aux_sym_822 τ₀) * aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) Y - aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) Y * toC (aux_sym_822 τ₀) := by
      rw [key, aux_eq_lem_5425, aux_eq_lem_140, hK, hK]
      conv_rhs => rw [hY, aux_eq_lem_5425, aux_eq_lem_140]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    simp only [aux_sym_255, Matrix.smul_mul, Matrix.mul_smul]
    rw [← smul_sub, aux_eq_lem_140, h_step_16222, smul_sub]
  have h_step_53620 : aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_255 τ₀) = (N : ℂ) • aux_sym_255 τ₀ := by
    rw [aux_sym_255, aux_eq_lem_140, complex_eq_lem_537, heN _ hA.2.2, complex_eq_lem_73, smul_comm, Complex.ofReal_natCast]
  refine ⟨h_step_53620, fun s hs h => ?_⟩
  have h_step_14381 : aux_sym_255 τ₀ * aux_sym_255 τ₀ = 1 := by
    have hm1 : toC (-1 : AuxNs196 g ℝ) = -1 := by ext i j; simp [toC, Matrix.one_apply, apply_ite]
    rw [aux_sym_255, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← aux_sym_1751, ((h1 g).1 τ₀ h_step_13602).1, hm1]
    simp
  obtain ⟨hξμ, h_step_25422⟩ := aux_eq_lem_6619 h_step_13602 s
  have aux_sym_5150 : aux_sym_255 τ₀ * aux_sym_6817 τ₀ s - aux_sym_6817 τ₀ s * aux_sym_255 τ₀ = (-2 : ℂ) • aux_sym_6817 τ₀ s := by
    rw [h_step_25422, hξμ]; module
  have h_step_4128 : aux_sym_255 τ₀ * aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_6817 τ₀ s) - aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_6817 τ₀ s) * aux_sym_255 τ₀ =
      (-2 : ℂ) • aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_6817 τ₀ s) := by
    rw [← h_step_50760, aux_sym_5150, aux_eq_lem_140]
  have hQ : aux_sym_255 τ₀ * (aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_6817 τ₀ s) - (N : ℂ) • aux_sym_6817 τ₀ s) -
      (aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_6817 τ₀ s) - (N : ℂ) • aux_sym_6817 τ₀ s) * aux_sym_255 τ₀ =
        -((2 : ℂ) • (aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_6817 τ₀ s) - (N : ℂ) • aux_sym_6817 τ₀ s)) := by
    have e : aux_sym_255 τ₀ * (aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_6817 τ₀ s) - (N : ℂ) • aux_sym_6817 τ₀ s) -
        (aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_6817 τ₀ s) - (N : ℂ) • aux_sym_6817 τ₀ s) * aux_sym_255 τ₀ =
        (aux_sym_255 τ₀ * aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_6817 τ₀ s) - aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_6817 τ₀ s) * aux_sym_255 τ₀) -
          (N : ℂ) • (aux_sym_255 τ₀ * aux_sym_6817 τ₀ s - aux_sym_6817 τ₀ s * aux_sym_255 τ₀) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    rw [e, h_step_4128, aux_sym_5150]
    module
  have hsplit : aux_sym_1179 τ₀ * (τ₀ - aux_sym_2528 τ₀)⁻¹ * aux_sym_9036 (aux_sym_2528 τ₀) - aux_sym_1179 (aux_sym_2528 τ₀) * (τ₀ - aux_sym_2528 τ₀)⁻¹ * aux_sym_9036 τ₀ = 1 := by
    have := aux_eq_lem_12795 (aux_sym_2528 τ₀) (τ₀ - aux_sym_2528 τ₀) (Matrix.mul_nonsing_inv _ hD) (Matrix.nonsing_inv_mul _ hD)
    have hb : aux_sym_2528 τ₀ + (τ₀ - aux_sym_2528 τ₀) = τ₀ := by abel
    rwa [hb] at this
  have h_step_32574 : aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_6817 τ₀ s) = (N : ℂ) • aux_sym_6817 τ₀ s :=
    sub_eq_zero.1 (eq_zero_of_matrix_complex_lem_19 h_step_14381 hQ (aux_eq_lem_6189 h_step_13602) (aux_eq_lem_3725 h_step_13602) hsplit h)
  have happ : aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_6817 τ₀ s) =
      toC (aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) ((aux_sym_6817 τ₀ s).map re)) +
        I • toC (aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) ((aux_sym_6817 τ₀ s).map im)) := by
    conv_lhs => rw [eq_of_complex_lem_80 (aux_sym_6817 τ₀ s)]
    rw [aux_eq_lem_5425, aux_eq_lem_140, complex_eq_lem_537, complex_eq_lem_537]
  have h_step_1308 : ∀ i j, aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) ((aux_sym_6817 τ₀ s).map re) i j = N * (aux_sym_6817 τ₀ s).map re i j ∧
      aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) ((aux_sym_6817 τ₀ s).map im) i j = N * (aux_sym_6817 τ₀ s).map im i j := by
    intro i j
    have := congrFun (congrFun (happ.symm.trans h_step_32574) i) j
    simp only [toC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.ext_iff] at this
    simpa using this
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast hP.1.ne'
  have hmem : ∀ X : AuxNs196 g ℝ, (∀ i j, aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) X i j = N * X i j) → X ∈ aux_sym_4713 𝔥 := by
    intro X hX
    have hX' : X = (N : ℝ)⁻¹ • aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) X := by
      ext i j
      rw [Matrix.smul_apply, hX, smul_eq_mul, inv_mul_cancel_left₀ hpos]
    rw [hX']
    exact Submodule.smul_mem _ _ (heR X)
  have hcs : aux_sym_6817 τ₀ s ∈ aux_sym_13 𝔥 := by
    rw [eq_of_complex_lem_80 (aux_sym_6817 τ₀ s)]
    exact (((h3 g).2.2 𝔥).1 _ _).2 ⟨hmem _ fun i j => (h_step_1308 i j).1, hmem _ fun i j => (h_step_1308 i j).2⟩
  exact (((h7 g τ₀ h_step_13602).2.2.2 𝔥 hN).2.1 s).2 ⟨hs, hcs⟩


theorem AuxNs2023.aux_lem_10926 : AuxNs382 → aux_sym_6390 → aux_sym_3740 → aux_sym_10416 → aux_sym_5162 → AuxNs5361 → complex_aux_4 := by
  intro h1 h3 h5 aux_sym_10106 h7 h_step_11541 g τ₀ h_step_13602
  obtain ⟨aux_sym_8282, h_step_2046, h_step_25274, -⟩ := aux_sym_10106 g τ₀ h_step_13602
  have hD : IsUnit (τ₀ - aux_sym_2528 τ₀).det := by
    have h0 : (0 : aux_sym_3628 g) ∈ aux_sym_8326 τ₀ := by rw [← h_step_25274]; exact (aux_sym_8282 τ₀ h_step_13602).1
    have h := (h_step_2046 0 h0).2.2
    rw [add_zero] at h
    exact isUnit_nonsing_inv_det_iff.1 (isUnit_iff_ne_zero.2 h)
  refine ⟨aux_eq_lem_6619 h_step_13602, fun s hs w hw =>
    complex_eq_zero_of_det_lem_2 h_step_13602 hD s (isUnit_iff_ne_zero.2 (h_step_2046 s hs).2.2) w hw, ?_⟩
  intro 𝔥 N v hA hP
  exact complex_eq_zero_of_det_lem h1 h3 h5 h7 h_step_13602 hD ((h_step_11541 g τ₀).2.1 𝔥 hA).1 hA hP

end aux_sym_9078
