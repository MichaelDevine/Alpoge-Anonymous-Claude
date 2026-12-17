import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixTraceSubmoduleMem
import Proofs.Matrix.MatrixFinrankSubmoduleMem2
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix Complex

variable {g : ℕ}

private lemma aux_sym_1751 (A B : AuxNs196 g ℝ) : toC (A * B) = toC A * toC B := by
  ext i j; simp [toC, Matrix.mul_apply]

private abbrev aux_sym_9116 (g : ℕ) : AuxNs196 g ℂ →+* AuxNs196 g ℂ := (starRingEnd ℂ).mapMatrix

private lemma aux_sym_7202 {A B : AuxNs196 g ℂ} (h : A + A = B + B) : A = B := by
  have h2 : (2 : ℂ) • A = (2 : ℂ) • B := by rw [two_smul, two_smul, h]
  exact smul_right_injective _ two_ne_zero h2

private lemma eq_of_complex_lem_162 {A B : AuxNs196 g ℂ} (h : A + A + A + A = B + B + B + B) : A = B :=
  aux_sym_7202 (aux_sym_7202 (by rw [show A + A + (A + A) = A + A + A + A by abel, h]; abel))

private lemma eq_zero_of_complex_lem_132 (L : AuxNs196 g ℂ) (hL : L * L = L + L) :
    L + (1 + 1 - L) = 1 + 1 ∧ (1 + 1 - L) * (1 + 1 - L) = (1 + 1 - L) + (1 + 1 - L) ∧
      L * (1 + 1 - L) = 0 ∧ (1 + 1 - L) * L = 0 := by
  refine ⟨by abel, ?_, by rw [mul_sub, mul_add, mul_one, hL, sub_self],
    by rw [sub_mul, add_mul, one_mul, hL, sub_self]⟩
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hL]
  abel

private lemma eq_zero_of_linear_map_complex_lem_5 (L : AuxNs196 g ℂ) (E : AuxNs196 g ℂ →ₗ[ℂ] AuxNs196 g ℂ) (hL : L * L = L + L)
    (hE : ∀ X, E (L * X - X * L) = L * E X - E X * L) :
    (∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0) ∧
    (∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) := by
  obtain ⟨-, -, h_step_36402, -⟩ := eq_zero_of_complex_lem_132 L hL
  have hL' : ∀ Z : AuxNs196 g ℂ, L * (L * Z) = L * Z + L * Z := fun Z => by rw [← mul_assoc, hL, add_mul]
  set R : AuxNs196 g ℂ := 1 + 1 - L with h_step_40938
  have hA : ∀ Y : AuxNs196 g ℂ, L * Y * R + L * Y * R =
      (L * (L * Y - Y * L) - (L * Y - Y * L) * L) + (L * Y - Y * L) + (L * Y - Y * L) := by
    intro Y; rw [h_step_40938]
    simp only [mul_sub, sub_mul, mul_add, mul_one, mul_assoc, hL, hL']
    abel
  have hB : ∀ Y : AuxNs196 g ℂ, R * Y * L + R * Y * L =
      (L * (L * Y - Y * L) - (L * Y - Y * L) * L) - (L * Y - Y * L) - (L * Y - Y * L) := by
    intro Y; rw [h_step_40938]
    simp only [mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_assoc, hL, hL']
    abel
  have h_step_7257 : ∀ X, E (L * X * R) = L * E X * R := by
    intro X; apply aux_sym_7202
    rw [← map_add, hA]
    simp only [map_add, hE]
    rw [hA]
  have h_step_21099 : ∀ X, E (R * X * L) = R * E X * L := by
    intro X; apply aux_sym_7202
    rw [← map_add, hB]
    simp only [map_sub, hE]
    rw [hB]
  refine ⟨fun X hX => by rw [← h_step_7257, hX, map_zero], fun X hX1 hX2 => ?_⟩
  have h_step_24291 : X * L = X + X := by
    have h := hX2
    rw [h_step_40938, mul_sub, mul_add, mul_one] at h
    exact (sub_eq_zero.1 h).symm
  have h4 : R * X * L = X + X + X + X := by
    rw [h_step_40938, mul_assoc, h_step_24291]
    simp only [sub_mul, add_mul, one_mul, mul_add, hX1]
    abel
  have aux_sym_4384 : E X + E X + E X + E X = R * E X * L := by
    rw [← h_step_21099, h4, map_add, map_add, map_add]
  constructor
  · apply eq_of_complex_lem_162
    rw [add_zero, add_zero, add_zero, ← mul_add, ← mul_add, ← mul_add, aux_sym_4384, ← mul_assoc,
      ← mul_assoc, h_step_36402, zero_mul, zero_mul]
  · apply eq_of_complex_lem_162
    rw [add_zero, add_zero, add_zero, ← add_mul, ← add_mul, ← add_mul, aux_sym_4384, mul_assoc, h_step_36402, mul_zero]

private lemma eq_of_linear_map_complex_lem_16 (L : AuxNs196 g ℂ) (E : AuxNs196 g ℂ →ₗ[ℂ] AuxNs196 g ℂ) (hL : L * L = L + L)
    (h_step_29290 : aux_sym_9116 g L = 1 + 1 - L) (h_step_25623 : ∀ X, aux_sym_9116 g (E X) = E (aux_sym_9116 g X))
    (h0 : ∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0)
    (h1 : ∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) :
    ∀ X, E (L * X - X * L) = L * E X - E X * L := by
  obtain ⟨hsum, h_step_10213, h_step_36402, h_step_18731⟩ := eq_zero_of_complex_lem_132 L hL
  have hL' : ∀ Z : AuxNs196 g ℂ, L * (L * Z) = L * Z + L * Z := fun Z => by rw [← mul_assoc, hL, add_mul]
  set R : AuxNs196 g ℂ := 1 + 1 - L with h_step_40938
  have hR' : ∀ Z : AuxNs196 g ℂ, R * (R * Z) = R * Z + R * Z := fun Z => by rw [← mul_assoc, h_step_10213, add_mul]
  have h_step_21555 : ∀ Z : AuxNs196 g ℂ, L * (R * Z) = 0 := fun Z => by rw [← mul_assoc, h_step_36402, zero_mul]
  have h_step_34673 : ∀ Z : AuxNs196 g ℂ, R * (L * Z) = 0 := fun Z => by rw [← mul_assoc, h_step_18731, zero_mul]
  have h_step_26281 : ∀ X, aux_sym_9116 g (aux_sym_9116 g X) = X := fun X => by ext i j; simp [aux_sym_9116]
  have h_step_16227 : aux_sym_9116 g R = L := by rw [h_step_40938, map_sub, map_add, map_one, h_step_29290, h_step_40938]; abel
  intro X
  have hp := h1 (R * X * L) (by rw [← mul_assoc, ← mul_assoc, h_step_36402, zero_mul, zero_mul])
    (by rw [mul_assoc, h_step_36402, mul_zero])
  have hS := h1 (R * aux_sym_9116 g X * L) (by rw [← mul_assoc, ← mul_assoc, h_step_36402, zero_mul, zero_mul])
    (by rw [mul_assoc, h_step_36402, mul_zero])
  have hT : E (L * X * R) = aux_sym_9116 g (E (R * aux_sym_9116 g X * L)) := by
    rw [h_step_25623, map_mul (aux_sym_9116 g), map_mul (aux_sym_9116 g), h_step_16227, h_step_29290, h_step_26281]
  have hn1 : R * E (L * X * R) = 0 := by
    have h := congrArg (aux_sym_9116 g) hS.1
    rw [map_mul, map_zero, h_step_29290] at h
    rw [hT, h]
  have hn2 : E (L * X * R) * L = 0 := by
    have h := congrArg (aux_sym_9116 g) hS.2
    rw [map_mul, map_zero, h_step_16227] at h
    rw [hT, h]
  obtain ⟨X₀, h_step_36059⟩ : ∃ X₀ : AuxNs196 g ℂ, X₀ = X + X + X + X - R * X * L - L * X * R := ⟨_, rfl⟩
  have h_step_49174 : L * X₀ * R = 0 := by
    rw [h_step_36059]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, h_step_10213, h_step_21555, hL', zero_mul]
    abel
  have h_step_33167 : R * X₀ * L = 0 := by
    rw [h_step_36059]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hL, h_step_34673, hR', zero_mul]
    abel
  have aux_sym_10234 : L * E X₀ * R = 0 := h0 X₀ h_step_49174
  have hz2 : R * E X₀ * L = 0 := by
    have hc : aux_sym_9116 g (R * X₀ * L) = L * aux_sym_9116 g X₀ * R := by rw [map_mul, map_mul, h_step_16227, h_step_29290]
    have h := h0 (aux_sym_9116 g X₀) (by rw [← hc, h_step_33167, map_zero])
    rw [← h_step_25623] at h
    have h' := congrArg (aux_sym_9116 g) h
    rwa [map_mul, map_mul, h_step_29290, h_step_16227, h_step_26281, map_zero] at h'
  have hz : L * E X₀ = E X₀ * L := by
    apply aux_sym_7202
    calc L * E X₀ + L * E X₀ = L * E X₀ * (L + R) := by rw [hsum, mul_add, mul_one]
      _ = (L + R) * E X₀ * L := by rw [mul_add, aux_sym_10234, add_zero, add_mul, add_mul, hz2, add_zero]
      _ = E X₀ * L + E X₀ * L := by rw [hsum, add_mul, add_mul, one_mul]
  have hpL : E (R * X * L) * L = E (R * X * L) + E (R * X * L) := by
    calc E (R * X * L) * L = E (R * X * L) * (L + R) - E (R * X * L) * R := by rw [mul_add]; abel
      _ = _ := by rw [hsum, hp.2, mul_add, mul_one, sub_zero]
  have aux_sym_6924 : L * E (L * X * R) = E (L * X * R) + E (L * X * R) := by
    calc L * E (L * X * R) = (L + R) * E (L * X * R) - R * E (L * X * R) := by rw [add_mul]; abel
      _ = _ := by rw [hsum, hn1, add_mul, one_mul, sub_zero]
  have hsplit : R * X * L + L * X * R + X₀ = X + X + X + X := by rw [h_step_36059]; abel
  have h4 : E X + E X + E X + E X = E (R * X * L) + E (L * X * R) + E X₀ := by
    have aux_sym_4384 : E (X + X + X + X) = E X + E X + E X + E X := by simp only [map_add]
    rw [← aux_sym_4384, ← hsplit, map_add, map_add]
  have hI : E (L * X - X * L) + E (L * X - X * L) = E (L * X * R) - E (R * X * L) := by
    rw [← map_add, ← map_sub]
    congr 1
    rw [h_step_40938]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc]
    abel
  have step : L * (E X + E X + E X + E X) - (E X + E X + E X + E X) * L =
      (L * E X - E X * L) + (L * E X - E X * L) + (L * E X - E X * L) + (L * E X - E X * L) := by
    simp only [mul_add, add_mul]; abel
  apply eq_of_complex_lem_162
  rw [← step, h4, show E (L * X - X * L) + E (L * X - X * L) + E (L * X - X * L) +
      E (L * X - X * L) = (E (L * X - X * L) + E (L * X - X * L)) +
      (E (L * X - X * L) + E (L * X - X * L)) by abel, hI]
  simp only [mul_add, add_mul, hp.1, hpL, aux_sym_6924, hn2, hz]
  abel

private lemma eq_of_matrix_complex_lem_11 (c : ℂ) (A B : Matrix (Fin g) (Fin g) ℂ) :
    c • fromCols A B = fromCols (c • A) (c • B) := by
  ext i (j | j) <;> simp

private lemma eq_of_matrix_complex_lem_6 (c : ℂ) (A B : Matrix (Fin g) (Fin g) ℂ) :
    c • fromRows A B = fromRows (c • A) (c • B) := by
  ext (i | i) j <;> simp

private lemma of_matrix_complex_lem_72 (X Y h_step_24135 : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Y * h_step_24135 = 1) :
    fromCols 1 (-(X + s • Y)) * fromBlocks (X * h_step_24135) (-(Y + X * h_step_24135 * X)) h_step_24135 (-(h_step_24135 * X)) =
      -s • fromCols 1 (-(X + s • Y)) := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Y * (h_step_24135 * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  refine (fromCols_mul_fromBlocks _ _ _ _ _ _).trans ?_
  rw [eq_of_matrix_complex_lem_11]
  refine (fromCols_ext_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    simp only [one_mul, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_assoc, h, h',
      neg_add_rev, smul_neg, neg_smul, neg_neg, smul_add, smul_smul, hs] <;>
    module

private lemma of_matrix_complex_lem_74 (X Y h_step_24135 : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : h_step_24135 * Y = 1) :
    fromBlocks (X * h_step_24135) (-(Y + X * h_step_24135 * X)) h_step_24135 (-(h_step_24135 * X)) * fromRows (X + s • Y) 1 =
      s • fromRows (X + s • Y) 1 := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, h_step_24135 * (Y * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  refine (fromBlocks_mul_fromRows _ _ _ _ _ _).trans ?_
  rw [eq_of_matrix_complex_lem_6]
  refine (fromRows_ext_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    simp only [mul_one, mul_add, mul_smul_comm, mul_assoc, h, neg_add_rev, smul_add,
      smul_smul, hs] <;>
    module

private lemma of_matrix_complex_lem_20 (X Y h_step_24135 : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Y * h_step_24135 = 1) (h₂ : h_step_24135 * Y = 1) :
    1 + s • fromBlocks (X * h_step_24135) (-(Y + X * h_step_24135 * X)) h_step_24135 (-(h_step_24135 * X)) =
      fromRows (X - s • Y) 1 * (fromCols (s • h_step_24135) (-(s • (h_step_24135 * (X + s • Y))))) := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Y * (h_step_24135 * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
  congr 1 <;>
    simp only [one_mul, mul_one, mul_add, sub_mul, mul_neg, smul_mul_assoc,
      mul_smul_comm, mul_assoc, h, h', h₂, neg_add_rev, smul_neg, neg_smul, neg_neg, smul_add,
      smul_sub, smul_smul, hs] <;>
    module

private lemma matrix_complex_eq_lem_28 (τ : aux_sym_3628 g) (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_9036 τ * toC (aux_sym_822 τ) = -I • aux_sym_9036 τ ∧ toC (aux_sym_822 τ) * aux_sym_1179 τ = I • aux_sym_1179 τ ∧
    (∃ M : Matrix (aux_sym_6975 g) (Fin g) ℂ, 1 + I • toC (aux_sym_822 τ) = M * aux_sym_9036 τ) ∧
    (∃ K : Matrix (Fin g) (aux_sym_6975 g) ℂ, 1 - I • toC (aux_sym_822 τ) = aux_sym_1179 τ * K) := by
  set x := τ.map re
  set y := τ.map im
  have aux_sym_6395 : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det _).1 hτ.2.isUnit
  have hC : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    fun A B => Matrix.map_mul (f := ofRealHom)
  have h₁ : y.map ofReal * y⁻¹.map ofReal = 1 := by
    rw [← hC, mul_nonsing_inv _ aux_sym_6395, Matrix.map_one _ ofReal_zero ofReal_one]
  have h₂ : y⁻¹.map ofReal * y.map ofReal = 1 := by
    rw [← hC, nonsing_inv_mul _ aux_sym_6395, Matrix.map_one _ ofReal_zero ofReal_one]
  have h_step_48064 : τ = x.map ofReal + I • y.map ofReal := by
    ext i j; apply Complex.ext <;> simp [x, y]
  have aux_sym_5952 : toC (aux_sym_822 τ) = fromBlocks (x.map ofReal * y⁻¹.map ofReal)
      (-(y.map ofReal + x.map ofReal * y⁻¹.map ofReal * x.map ofReal)) (y⁻¹.map ofReal)
      (-(y⁻¹.map ofReal * x.map ofReal)) := by
    have hN : ∀ A : Matrix (Fin g) (Fin g) ℝ, (-A).map ofReal = -(A.map ofReal) := fun A => by
      ext; simp
    have hA : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A + B).map ofReal = A.map ofReal + B.map ofReal :=
      fun A B => by ext; simp
    simp only [toC, aux_sym_822, Matrix.fromBlocks_map, hN, hA, hC]
    rfl
  have hQ : aux_sym_9036 τ = fromCols 1 (-(x.map ofReal + I • y.map ofReal)) := by rw [aux_sym_9036, ← h_step_48064]
  have hP : aux_sym_1179 τ = fromRows (x.map ofReal + I • y.map ofReal) 1 := by rw [aux_sym_1179, ← h_step_48064]
  have h_step_41930 : I * I = -1 := I_mul_I
  have h_step_37483 : -I * -I = -1 := by rw [neg_mul_neg, I_mul_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [aux_sym_5952, hQ]; exact of_matrix_complex_lem_72 _ _ _ I h_step_41930 h₁
  · rw [aux_sym_5952, hP]; exact of_matrix_complex_lem_74 _ _ _ I h_step_41930 h₂
  · refine ⟨fromRows (x.map ofReal - I • y.map ofReal) 1 * (I • y⁻¹.map ofReal), ?_⟩
    rw [aux_sym_5952, of_matrix_complex_lem_20 _ _ _ I h_step_41930 h₁ h₂, hQ, Matrix.mul_assoc]
    congr 1
    rw [mul_fromCols, mul_one, mul_neg, smul_mul_assoc]
  · refine ⟨fromCols (-I • y⁻¹.map ofReal)
      (-(-I • (y⁻¹.map ofReal * (x.map ofReal + -I • y.map ofReal)))), ?_⟩
    have := of_matrix_complex_lem_20 (x.map ofReal) (y.map ofReal) (y⁻¹.map ofReal) (-I) h_step_37483 h₁ h₂
    rw [neg_smul, ← sub_eq_add_neg, neg_smul, sub_neg_eq_add] at this
    rw [aux_sym_5952, this, hP]
    simp only [neg_smul]

private lemma aux_iff_lem_1697 (Q : Matrix (Fin g) (aux_sym_6975 g) ℂ) (P : Matrix (aux_sym_6975 g) (Fin g) ℂ) (aux_sym_1681 : AuxNs196 g ℂ)
    (h_step_38694 : Q * aux_sym_1681 = -I • Q) (hJP : aux_sym_1681 * P = I • P)
    (hL : ∃ M : Matrix (aux_sym_6975 g) (Fin g) ℂ, 1 + I • aux_sym_1681 = M * Q)
    (hR : ∃ K : Matrix (Fin g) (aux_sym_6975 g) ℂ, 1 - I • aux_sym_1681 = P * K) (W : AuxNs196 g ℂ) :
    (Q * W * P = 0 ↔ (1 + I • aux_sym_1681) * W * (1 - I • aux_sym_1681) = 0) ∧
    (Q * W = 0 ↔ (1 + I • aux_sym_1681) * W = 0) ∧ (W * P = 0 ↔ W * (1 - I • aux_sym_1681) = 0) := by
  obtain ⟨M, hM⟩ := hL
  obtain ⟨K, hK⟩ := hR
  have h_step_52295 : Q * (1 + I • aux_sym_1681) = (2 : ℂ) • Q := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h_step_38694, smul_smul, mul_neg, I_mul_I, neg_neg,
      one_smul, two_smul]
  have h_step_33053 : (1 - I • aux_sym_1681) * P = (2 : ℂ) • P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJP, smul_smul, I_mul_I, neg_smul, one_smul,
      sub_neg_eq_add, two_smul]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hM, hK, show M * Q * W * (P * K) = M * (Q * W * P) * K by simp only [Matrix.mul_assoc], h,
      Matrix.mul_zero, Matrix.zero_mul]
  · have e : Q * ((1 + I • aux_sym_1681) * W * (1 - I • aux_sym_1681)) * P = (2 : ℂ) • (2 : ℂ) • (Q * W * P) := by
      rw [show Q * ((1 + I • aux_sym_1681) * W * (1 - I • aux_sym_1681)) * P = Q * (1 + I • aux_sym_1681) * W * ((1 - I • aux_sym_1681) * P) by
        simp only [Matrix.mul_assoc], h_step_52295, h_step_33053]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [h, Matrix.mul_zero, Matrix.zero_mul] at e
    simpa [h2] using e.symm
  · rw [hM, Matrix.mul_assoc, h, Matrix.mul_zero]
  · have e : Q * ((1 + I • aux_sym_1681) * W) = (2 : ℂ) • (Q * W) := by
      rw [← Matrix.mul_assoc, h_step_52295, Matrix.smul_mul]
    rw [h, Matrix.mul_zero] at e
    simpa [h2] using e.symm
  · rw [hK, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  · have e : W * (1 - I • aux_sym_1681) * P = (2 : ℂ) • (W * P) := by
      rw [Matrix.mul_assoc, h_step_33053, Matrix.mul_smul]
    rw [h, Matrix.zero_mul] at e
    simpa [h2] using e.symm

private def aux_sym_3647 (v : aux_decl_822 g ℂ) : AuxNs196 g ℂ →ₗ[ℂ] AuxNs196 g ℂ where
  toFun := aux_sym_387 v
  map_add' A B := by ext i j; simp [aux_sym_387, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by ext i j; simp [aux_sym_387, Finset.mul_sum, mul_left_comm]

private lemma aux_sym_10480 (A B : AuxNs196 g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

private lemma complex_injective_lem_3 : Function.Injective (toC : AuxNs196 g ℝ → AuxNs196 g ℂ) :=
  Matrix.map_injective ofReal_injective

private lemma eq_of_complex_lem_796 (X : AuxNs196 g ℂ) : X = toC (X.map re) + I • toC (X.map im) := by
  ext i j; apply Complex.ext <;> simp [toC]

private lemma complex_eq_lem_537 (v : aux_decl_822 g ℤ) (U : AuxNs196 g ℝ) :
    aux_sym_3647 (v.map (Int.cast : ℤ → ℂ)) (toC U) = toC (aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) U) := by
  ext i j; simp [aux_sym_3647, aux_sym_387, toC]

private lemma complex_iff_lem_47 (v : aux_decl_822 g ℤ) (J : AuxNs196 g ℝ) :
    (∀ X, aux_sym_3647 (v.map (Int.cast : ℤ → ℂ)) ((1 + I • toC J) * X - X * (1 + I • toC J)) =
      (1 + I • toC J) * aux_sym_3647 (v.map (Int.cast : ℤ → ℂ)) X -
        aux_sym_3647 (v.map (Int.cast : ℤ → ℂ)) X * (1 + I • toC J)) ↔
    ∀ Y, aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) (J * Y - Y * J) =
      J * aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) Y - aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) Y * J := by
  have h_step_50614 : ∀ X : AuxNs196 g ℂ,
      (1 + I • toC J) * X - X * (1 + I • toC J) = I • (toC J * X - X * toC J) := by
    intro X
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have hD : ∀ U : AuxNs196 g ℝ, toC J * toC U - toC U * toC J = toC (J * U - U * J) := by
    intro U; rw [aux_sym_10480, aux_sym_1751, aux_sym_1751]
  have hsplit : ∀ A B : AuxNs196 g ℂ,
      toC J * (A + I • B) - (A + I • B) * toC J = (toC J * A - A * toC J) + I • (toC J * B - B * toC J) := by
    intro A B
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  simp only [h_step_50614, map_smul]
  constructor
  · intro h Y
    have h' := smul_right_injective (AuxNs196 g ℂ) I_ne_zero (h (toC Y))
    simp only [hD, complex_eq_lem_537] at h'
    exact complex_injective_lem_3 h'
  · intro h X
    congr 1
    rw [eq_of_complex_lem_796 X, hsplit, map_add, map_smul, map_add, map_smul, hD, hD, complex_eq_lem_537, complex_eq_lem_537,
      complex_eq_lem_537, complex_eq_lem_537, hsplit, hD, hD, h, h]

theorem aux_lem_32334 : aux_sym_5844 := by
  intro g 𝔩 N v τ₀ h₀ hP τ hτ
  set J := aux_sym_822 τ with h_step_5234
  set E := aux_sym_3647 (v.map (Int.cast : ℤ → ℂ)) with h_step_41183
  set L : AuxNs196 g ℂ := 1 + I • toC J with h_step_47527
  have h_step_16957 : J * J = -1 := ((aux_lem_18853 g).1 τ hτ).1
  have h_step_21458 : toC J * toC J = -1 := by
    rw [← aux_sym_1751, h_step_16957]; ext i j; simp [toC, Matrix.one_apply]; split_ifs <;> simp
  have hL2 : L * L = L + L := by
    simp only [h_step_47527, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h_step_21458,
      smul_add, smul_smul, I_mul_I]
    module
  have hR : (1 + 1 - L : AuxNs196 g ℂ) = 1 - I • toC J := by rw [h_step_47527]; abel
  have h_step_29290 : aux_sym_9116 g L = 1 + 1 - L := by
    rw [hR]; ext i j; simp [h_step_47527, toC, aux_sym_9116, Matrix.one_apply]; ring
  have h_step_25623 : ∀ X, aux_sym_9116 g (E X) = E (aux_sym_9116 g X) := by
    intro X; ext i j; simp [h_step_41183, aux_sym_3647, aux_sym_387, aux_sym_9116]
  obtain ⟨h_step_38694, hJP, hM, hK⟩ := matrix_complex_eq_lem_28 τ hτ
  have hf1 : ∀ W, (aux_sym_9036 τ * W * aux_sym_1179 τ = 0 ↔ L * W * (1 - I • toC J) = 0) :=
    fun W => (aux_iff_lem_1697 _ _ _ h_step_38694 hJP hM hK W).1
  have hf2 : ∀ W, (aux_sym_9036 τ * W = 0 ↔ L * W = 0) := fun W => (aux_iff_lem_1697 _ _ _ h_step_38694 hJP hM hK W).2.1
  have h_step_39363 : ∀ W, (W * aux_sym_1179 τ = 0 ↔ W * (1 - I • toC J) = 0) :=
    fun W => (aux_iff_lem_1697 _ _ _ h_step_38694 hJP hM hK W).2.2
  have hK0 : AuxNs5301 (v.map (Int.cast : ℤ → ℂ)) τ ↔
      (∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0) ∧
      (∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) := by
    rw [hR]
    simp only [AuxNs5301, hf1, hf2, h_step_39363]
    exact ⟨fun h => ⟨fun X hX => (h X).1 hX, fun X h1 h2 => (h X).2 ⟨h1, h2⟩⟩,
      fun h X => ⟨h.1 X, fun hX => h.2 X hX.1 hX.2⟩⟩
  have h5 := (aux_lem_3471 g 𝔩 τ₀ h₀).2.2.2.2.2 N v hP
  rw [hK0]
  constructor
  · rintro ⟨h0, h1⟩
    have hc := (complex_iff_lem_47 v J).1 (eq_of_linear_map_complex_lem_16 L E hL2 h_step_29290 h_step_25623 h0 h1)
    refine ⟨hτ, h₀.2.1, fun A hA => ?_⟩
    have hY : toR A ∈ aux_sym_4713 𝔩 := Submodule.subset_span ⟨A, hA, rfl⟩
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hP.1.ne'
    have h_step_38122 := h5.2.1 _ hY
    have key : J * toR A - toR A * J =
        (N : ℝ)⁻¹ • aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) (J * toR A - toR A * J) := by
      rw [hc, h_step_38122, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
    rw [key]
    exact Submodule.smul_mem _ _ (h5.1 _)
  · intro hN
    exact eq_zero_of_linear_map_complex_lem_5 L E hL2 ((complex_iff_lem_47 v J).2 ((aux_lem_3471 g 𝔩 τ hN).2.2.2.2.2 N v hP).2.2.2)

end aux_sym_9078
