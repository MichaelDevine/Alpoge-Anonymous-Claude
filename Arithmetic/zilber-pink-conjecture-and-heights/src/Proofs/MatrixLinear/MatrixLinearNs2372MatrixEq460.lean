import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372AbstractSubmoduleMem200
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleLe82
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex

variable {g : ℕ}

private lemma matrix_eq_lem_460 (A B : AbelianHeightsNs14 g ℝ) : toC (A * B) = toC A * toC B := by
  ext i j; simp [toC, Matrix.mul_apply]

private abbrev matrixDef_796 (g : ℕ) : AbelianHeightsNs14 g ℂ →+* AbelianHeightsNs14 g ℂ := (starRingEnd ℂ).mapMatrix

private lemma matrix_linear_eq_lem_9152 {A B : AbelianHeightsNs14 g ℂ} (h : A + A = B + B) : A = B := by
  have h2 : (2 : ℂ) • A = (2 : ℂ) • B := by rw [two_smul, two_smul, h]
  exact smul_right_injective _ two_ne_zero h2

private lemma matrix_linear_eq_zero_lem_212 {A B : AbelianHeightsNs14 g ℂ} (h : A + A + A + A = B + B + B + B) : A = B :=
  matrix_linear_eq_lem_9152 (matrix_linear_eq_lem_9152 (by rw [show A + A + (A + A) = A + A + A + A by abel, h]; abel))

private lemma matrix_linear_eq_zero_lem_1268 (L : AbelianHeightsNs14 g ℂ) (hL : L * L = L + L) :
    L + (1 + 1 - L) = 1 + 1 ∧ (1 + 1 - L) * (1 + 1 - L) = (1 + 1 - L) + (1 + 1 - L) ∧
      L * (1 + 1 - L) = 0 ∧ (1 + 1 - L) * L = 0 := by
  refine ⟨by abel, ?_, by rw [mul_sub, mul_add, mul_one, hL, sub_self],
    by rw [sub_mul, add_mul, one_mul, hL, sub_self]⟩
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hL]
  abel

private lemma matrix_linear_eq_zero_lem_712 (L : AbelianHeightsNs14 g ℂ) (E : AbelianHeightsNs14 g ℂ →ₗ[ℂ] AbelianHeightsNs14 g ℂ) (hL : L * L = L + L)
    (hE : ∀ X, E (L * X - X * L) = L * E X - E X * L) :
    (∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0) ∧
    (∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) := by
  obtain ⟨-, -, h_le_hyp_10214, -⟩ := matrix_linear_eq_zero_lem_1268 L hL
  have hL' : ∀ Z : AbelianHeightsNs14 g ℂ, L * (L * Z) = L * Z + L * Z := fun Z => by rw [← mul_assoc, hL, add_mul]
  set R : AbelianHeightsNs14 g ℂ := 1 + 1 - L with h_eq_hyp_7114
  have hA : ∀ Y : AbelianHeightsNs14 g ℂ, L * Y * R + L * Y * R =
      (L * (L * Y - Y * L) - (L * Y - Y * L) * L) + (L * Y - Y * L) + (L * Y - Y * L) := by
    intro Y; rw [h_eq_hyp_7114]
    simp only [mul_sub, sub_mul, mul_add, mul_one, mul_assoc, hL, hL']
    abel
  have hB : ∀ Y : AbelianHeightsNs14 g ℂ, R * Y * L + R * Y * L =
      (L * (L * Y - Y * L) - (L * Y - Y * L) * L) - (L * Y - Y * L) - (L * Y - Y * L) := by
    intro Y; rw [h_eq_hyp_7114]
    simp only [mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_assoc, hL, hL']
    abel
  have h_step_hyp_8266 : ∀ X, E (L * X * R) = L * E X * R := by
    intro X; apply matrix_linear_eq_lem_9152
    rw [← map_add, hA]
    simp only [map_add, hE]
    rw [hA]
  have h_eq_hyp_3718 : ∀ X, E (R * X * L) = R * E X * L := by
    intro X; apply matrix_linear_eq_lem_9152
    rw [← map_add, hB]
    simp only [map_sub, hE]
    rw [hB]
  refine ⟨fun X hX => by rw [← h_step_hyp_8266, hX, map_zero], fun X hX1 hX2 => ?_⟩
  have h_step_hyp_27468 : X * L = X + X := by
    have h := hX2
    rw [h_eq_hyp_7114, mul_sub, mul_add, mul_one] at h
    exact (sub_eq_zero.1 h).symm
  have h4 : R * X * L = X + X + X + X := by
    rw [h_eq_hyp_7114, mul_assoc, h_step_hyp_27468]
    simp only [sub_mul, add_mul, one_mul, mul_add, hX1]
    abel
  have val_fld_2596 : E X + E X + E X + E X = R * E X * L := by
    rw [← h_eq_hyp_3718, h4, map_add, map_add, map_add]
  constructor
  · apply matrix_linear_eq_zero_lem_212
    rw [add_zero, add_zero, add_zero, ← mul_add, ← mul_add, ← mul_add, val_fld_2596, ← mul_assoc,
      ← mul_assoc, h_le_hyp_10214, zero_mul, zero_mul]
  · apply matrix_linear_eq_zero_lem_212
    rw [add_zero, add_zero, add_zero, ← add_mul, ← add_mul, ← add_mul, val_fld_2596, mul_assoc, h_le_hyp_10214, mul_zero]

private lemma matrix_linear_eq_lem_9014 (L : AbelianHeightsNs14 g ℂ) (E : AbelianHeightsNs14 g ℂ →ₗ[ℂ] AbelianHeightsNs14 g ℂ) (hL : L * L = L + L)
    (h_step_hyp_33240 : matrixDef_796 g L = 1 + 1 - L) (h_val_hyp_156 : ∀ X, matrixDef_796 g (E X) = E (matrixDef_796 g X))
    (h0 : ∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0)
    (h1 : ∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) :
    ∀ X, E (L * X - X * L) = L * E X - E X * L := by
  obtain ⟨hsum, h_eq_hyp_1778, h_le_hyp_10214, h_step_hyp_21180⟩ := matrix_linear_eq_zero_lem_1268 L hL
  have hL' : ∀ Z : AbelianHeightsNs14 g ℂ, L * (L * Z) = L * Z + L * Z := fun Z => by rw [← mul_assoc, hL, add_mul]
  set R : AbelianHeightsNs14 g ℂ := 1 + 1 - L with h_eq_hyp_7114
  have hR' : ∀ Z : AbelianHeightsNs14 g ℂ, R * (R * Z) = R * Z + R * Z := fun Z => by rw [← mul_assoc, h_eq_hyp_1778, add_mul]
  have h_step_hyp_24318 : ∀ Z : AbelianHeightsNs14 g ℂ, L * (R * Z) = 0 := fun Z => by rw [← mul_assoc, h_le_hyp_10214, zero_mul]
  have h_eq_hyp_6034 : ∀ Z : AbelianHeightsNs14 g ℂ, R * (L * Z) = 0 := fun Z => by rw [← mul_assoc, h_step_hyp_21180, zero_mul]
  have h_step_hyp_29738 : ∀ X, matrixDef_796 g (matrixDef_796 g X) = X := fun X => by ext i j; simp [matrixDef_796]
  have h_step_hyp_18358 : matrixDef_796 g R = L := by rw [h_eq_hyp_7114, map_sub, map_add, map_one, h_step_hyp_33240, h_eq_hyp_7114]; abel
  intro X
  have hp := h1 (R * X * L) (by rw [← mul_assoc, ← mul_assoc, h_le_hyp_10214, zero_mul, zero_mul])
    (by rw [mul_assoc, h_le_hyp_10214, mul_zero])
  have hS := h1 (R * matrixDef_796 g X * L) (by rw [← mul_assoc, ← mul_assoc, h_le_hyp_10214, zero_mul, zero_mul])
    (by rw [mul_assoc, h_le_hyp_10214, mul_zero])
  have hT : E (L * X * R) = matrixDef_796 g (E (R * matrixDef_796 g X * L)) := by
    rw [h_val_hyp_156, map_mul (matrixDef_796 g), map_mul (matrixDef_796 g), h_step_hyp_18358, h_step_hyp_33240, h_step_hyp_29738]
  have hn1 : R * E (L * X * R) = 0 := by
    have h := congrArg (matrixDef_796 g) hS.1
    rw [map_mul, map_zero, h_step_hyp_33240] at h
    rw [hT, h]
  have hn2 : E (L * X * R) * L = 0 := by
    have h := congrArg (matrixDef_796 g) hS.2
    rw [map_mul, map_zero, h_step_hyp_18358] at h
    rw [hT, h]
  obtain ⟨X₀, h_step_hyp_40824⟩ : ∃ X₀ : AbelianHeightsNs14 g ℂ, X₀ = X + X + X + X - R * X * L - L * X * R := ⟨_, rfl⟩
  have h_step_hyp_55540 : L * X₀ * R = 0 := by
    rw [h_step_hyp_40824]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, h_eq_hyp_1778, h_step_hyp_24318, hL', zero_mul]
    abel
  have h_eq_hyp_5768 : R * X₀ * L = 0 := by
    rw [h_step_hyp_40824]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hL, h_eq_hyp_6034, hR', zero_mul]
    abel
  have matrix_linear_eq_lem_13028 : L * E X₀ * R = 0 := h0 X₀ h_step_hyp_55540
  have hz2 : R * E X₀ * L = 0 := by
    have hc : matrixDef_796 g (R * X₀ * L) = L * matrixDef_796 g X₀ * R := by rw [map_mul, map_mul, h_step_hyp_18358, h_step_hyp_33240]
    have h := h0 (matrixDef_796 g X₀) (by rw [← hc, h_eq_hyp_5768, map_zero])
    rw [← h_val_hyp_156] at h
    have h' := congrArg (matrixDef_796 g) h
    rwa [map_mul, map_mul, h_step_hyp_33240, h_step_hyp_18358, h_step_hyp_29738, map_zero] at h'
  have hz : L * E X₀ = E X₀ * L := by
    apply matrix_linear_eq_lem_9152
    calc L * E X₀ + L * E X₀ = L * E X₀ * (L + R) := by rw [hsum, mul_add, mul_one]
      _ = (L + R) * E X₀ * L := by rw [mul_add, matrix_linear_eq_lem_13028, add_zero, add_mul, add_mul, hz2, add_zero]
      _ = E X₀ * L + E X₀ * L := by rw [hsum, add_mul, add_mul, one_mul]
  have hpL : E (R * X * L) * L = E (R * X * L) + E (R * X * L) := by
    calc E (R * X * L) * L = E (R * X * L) * (L + R) - E (R * X * L) * R := by rw [mul_add]; abel
      _ = _ := by rw [hsum, hp.2, mul_add, mul_one, sub_zero]
  have prop_fld_1452 : L * E (L * X * R) = E (L * X * R) + E (L * X * R) := by
    calc L * E (L * X * R) = (L + R) * E (L * X * R) - R * E (L * X * R) := by rw [add_mul]; abel
      _ = _ := by rw [hsum, hn1, add_mul, one_mul, sub_zero]
  have hsplit : R * X * L + L * X * R + X₀ = X + X + X + X := by rw [h_step_hyp_40824]; abel
  have h4 : E X + E X + E X + E X = E (R * X * L) + E (L * X * R) + E X₀ := by
    have val_fld_2596 : E (X + X + X + X) = E X + E X + E X + E X := by simp only [map_add]
    rw [← val_fld_2596, ← hsplit, map_add, map_add]
  have hI : E (L * X - X * L) + E (L * X - X * L) = E (L * X * R) - E (R * X * L) := by
    rw [← map_add, ← map_sub]
    congr 1
    rw [h_eq_hyp_7114]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc]
    abel
  have step : L * (E X + E X + E X + E X) - (E X + E X + E X + E X) * L =
      (L * E X - E X * L) + (L * E X - E X * L) + (L * E X - E X * L) + (L * E X - E X * L) := by
    simp only [mul_add, add_mul]; abel
  apply matrix_linear_eq_zero_lem_212
  rw [← step, h4, show E (L * X - X * L) + E (L * X - X * L) + E (L * X - X * L) +
      E (L * X - X * L) = (E (L * X - X * L) + E (L * X - X * L)) +
      (E (L * X - X * L) + E (L * X - X * L)) by abel, hI]
  simp only [mul_add, add_mul, hp.1, hpL, prop_fld_1452, hn2, hz]
  abel

private lemma matrix_linear_eq_of_matrix_lem_64 (c : ℂ) (A B : Matrix (Fin g) (Fin g) ℂ) :
    c • fromCols A B = fromCols (c • A) (c • B) := by
  ext i (j | j) <;> simp

private lemma matrix_linear_eq_of_matrix_lem_36 (c : ℂ) (A B : Matrix (Fin g) (Fin g) ℂ) :
    c • fromRows A B = fromRows (c • A) (c • B) := by
  ext (i | i) j <;> simp

private lemma matrix_linear_eq_of_matrix_lem_788 (X Y h_matrix_hyp_28 : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Y * h_matrix_hyp_28 = 1) :
    fromCols 1 (-(X + s • Y)) * fromBlocks (X * h_matrix_hyp_28) (-(Y + X * h_matrix_hyp_28 * X)) h_matrix_hyp_28 (-(h_matrix_hyp_28 * X)) =
      -s • fromCols 1 (-(X + s • Y)) := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Y * (h_matrix_hyp_28 * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  refine (fromCols_mul_fromBlocks _ _ _ _ _ _).trans ?_
  rw [matrix_linear_eq_of_matrix_lem_64]
  refine (fromCols_ext_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    simp only [one_mul, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_assoc, h, h',
      neg_add_rev, smul_neg, neg_smul, neg_neg, smul_add, smul_smul, hs] <;>
    module

private lemma matrix_linear_eq_of_matrix_lem_814 (X Y h_matrix_hyp_28 : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : h_matrix_hyp_28 * Y = 1) :
    fromBlocks (X * h_matrix_hyp_28) (-(Y + X * h_matrix_hyp_28 * X)) h_matrix_hyp_28 (-(h_matrix_hyp_28 * X)) * fromRows (X + s • Y) 1 =
      s • fromRows (X + s • Y) 1 := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, h_matrix_hyp_28 * (Y * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  refine (fromBlocks_mul_fromRows _ _ _ _ _ _).trans ?_
  rw [matrix_linear_eq_of_matrix_lem_36]
  refine (fromRows_ext_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    simp only [mul_one, mul_add, mul_smul_comm, mul_assoc, h, neg_add_rev, smul_add,
      smul_smul, hs] <;>
    module

private lemma matrix_linear_eq_of_matrix_lem_280 (X Y h_matrix_hyp_28 : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Y * h_matrix_hyp_28 = 1) (h₂ : h_matrix_hyp_28 * Y = 1) :
    1 + s • fromBlocks (X * h_matrix_hyp_28) (-(Y + X * h_matrix_hyp_28 * X)) h_matrix_hyp_28 (-(h_matrix_hyp_28 * X)) =
      fromRows (X - s • Y) 1 * (fromCols (s • h_matrix_hyp_28) (-(s • (h_matrix_hyp_28 * (X + s • Y))))) := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Y * (h_matrix_hyp_28 * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
  congr 1 <;>
    simp only [one_mul, mul_one, mul_add, sub_mul, mul_neg, smul_mul_assoc,
      mul_smul_comm, mul_assoc, h, h', h₂, neg_add_rev, smul_neg, neg_smul, neg_neg, smul_add,
      smul_sub, smul_smul, hs] <;>
    module

private lemma matrix_exists_lem_166 (τ : ArtinGaloisNs1088 g) (hτ : τ ∈ absDef_314 g) :
    matrixDef_792 τ * toC (artinGaloisDef_132 τ) = -I • matrixDef_792 τ ∧ toC (artinGaloisDef_132 τ) * matrixDef_106 τ = I • matrixDef_106 τ ∧
    (∃ M : Matrix (artinGaloisDef_1040 g) (Fin g) ℂ, 1 + I • toC (artinGaloisDef_132 τ) = M * matrixDef_792 τ) ∧
    (∃ K : Matrix (Fin g) (artinGaloisDef_1040 g) ℂ, 1 - I • toC (artinGaloisDef_132 τ) = matrixDef_106 τ * K) := by
  set x := τ.map re
  set y := τ.map im
  have diff_det_eq_of_matrix_lem_6 : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det _).1 hτ.2.isUnit
  have hC : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    fun A B => Matrix.map_mul (f := ofRealHom)
  have h₁ : y.map ofReal * y⁻¹.map ofReal = 1 := by
    rw [← hC, mul_nonsing_inv _ diff_det_eq_of_matrix_lem_6, Matrix.map_one _ ofReal_zero ofReal_one]
  have h₂ : y⁻¹.map ofReal * y.map ofReal = 1 := by
    rw [← hC, nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6, Matrix.map_one _ ofReal_zero ofReal_one]
  have h_step_hyp_54280 : τ = x.map ofReal + I • y.map ofReal := by
    ext i j; apply Complex.ext <;> simp [x, y]
  have matrix_eq_zero_lem_168 : toC (artinGaloisDef_132 τ) = fromBlocks (x.map ofReal * y⁻¹.map ofReal)
      (-(y.map ofReal + x.map ofReal * y⁻¹.map ofReal * x.map ofReal)) (y⁻¹.map ofReal)
      (-(y⁻¹.map ofReal * x.map ofReal)) := by
    have hN : ∀ A : Matrix (Fin g) (Fin g) ℝ, (-A).map ofReal = -(A.map ofReal) := fun A => by
      ext; simp
    have hA : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A + B).map ofReal = A.map ofReal + B.map ofReal :=
      fun A B => by ext; simp
    simp only [toC, artinGaloisDef_132, Matrix.fromBlocks_map, hN, hA, hC]
    rfl
  have hQ : matrixDef_792 τ = fromCols 1 (-(x.map ofReal + I • y.map ofReal)) := by rw [matrixDef_792, ← h_step_hyp_54280]
  have hP : matrixDef_106 τ = fromRows (x.map ofReal + I • y.map ofReal) 1 := by rw [matrixDef_106, ← h_step_hyp_54280]
  have h_step_hyp_47430 : I * I = -1 := I_mul_I
  have h_step_hyp_42462 : -I * -I = -1 := by rw [neg_mul_neg, I_mul_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [matrix_eq_zero_lem_168, hQ]; exact matrix_linear_eq_of_matrix_lem_788 _ _ _ I h_step_hyp_47430 h₁
  · rw [matrix_eq_zero_lem_168, hP]; exact matrix_linear_eq_of_matrix_lem_814 _ _ _ I h_step_hyp_47430 h₂
  · refine ⟨fromRows (x.map ofReal - I • y.map ofReal) 1 * (I • y⁻¹.map ofReal), ?_⟩
    rw [matrix_eq_zero_lem_168, matrix_linear_eq_of_matrix_lem_280 _ _ _ I h_step_hyp_47430 h₁ h₂, hQ, Matrix.mul_assoc]
    congr 1
    rw [mul_fromCols, mul_one, mul_neg, smul_mul_assoc]
  · refine ⟨fromCols (-I • y⁻¹.map ofReal)
      (-(-I • (y⁻¹.map ofReal * (x.map ofReal + -I • y.map ofReal)))), ?_⟩
    have := matrix_linear_eq_of_matrix_lem_280 (x.map ofReal) (y.map ofReal) (y⁻¹.map ofReal) (-I) h_step_hyp_42462 h₁ h₂
    rw [neg_smul, ← sub_eq_add_neg, neg_smul, sub_neg_eq_add] at this
    rw [matrix_eq_zero_lem_168, this, hP]
    simp only [neg_smul]

private lemma matrix_linear_iff_of_matrix_lem_60 (Q : Matrix (Fin g) (artinGaloisDef_1040 g) ℂ) (P : Matrix (artinGaloisDef_1040 g) (Fin g) ℂ) (CoreArithmeticNs684 : AbelianHeightsNs14 g ℂ)
    (h_le_hyp_10838 : Q * CoreArithmeticNs684 = -I • Q) (hJP : CoreArithmeticNs684 * P = I • P)
    (hL : ∃ M : Matrix (artinGaloisDef_1040 g) (Fin g) ℂ, 1 + I • CoreArithmeticNs684 = M * Q)
    (hR : ∃ K : Matrix (Fin g) (artinGaloisDef_1040 g) ℂ, 1 - I • CoreArithmeticNs684 = P * K) (W : AbelianHeightsNs14 g ℂ) :
    (Q * W * P = 0 ↔ (1 + I • CoreArithmeticNs684) * W * (1 - I • CoreArithmeticNs684) = 0) ∧
    (Q * W = 0 ↔ (1 + I • CoreArithmeticNs684) * W = 0) ∧ (W * P = 0 ↔ W * (1 - I • CoreArithmeticNs684) = 0) := by
  obtain ⟨M, hM⟩ := hL
  obtain ⟨K, hK⟩ := hR
  have h_eq_hyp_9128 : Q * (1 + I • CoreArithmeticNs684) = (2 : ℂ) • Q := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h_le_hyp_10838, smul_smul, mul_neg, I_mul_I, neg_neg,
      one_smul, two_smul]
  have h_step_hyp_37434 : (1 - I • CoreArithmeticNs684) * P = (2 : ℂ) • P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJP, smul_smul, I_mul_I, neg_smul, one_smul,
      sub_neg_eq_add, two_smul]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hM, hK, show M * Q * W * (P * K) = M * (Q * W * P) * K by simp only [Matrix.mul_assoc], h,
      Matrix.mul_zero, Matrix.zero_mul]
  · have e : Q * ((1 + I • CoreArithmeticNs684) * W * (1 - I • CoreArithmeticNs684)) * P = (2 : ℂ) • (2 : ℂ) • (Q * W * P) := by
      rw [show Q * ((1 + I • CoreArithmeticNs684) * W * (1 - I • CoreArithmeticNs684)) * P = Q * (1 + I • CoreArithmeticNs684) * W * ((1 - I • CoreArithmeticNs684) * P) by
        simp only [Matrix.mul_assoc], h_eq_hyp_9128, h_step_hyp_37434]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [h, Matrix.mul_zero, Matrix.zero_mul] at e
    simpa [h2] using e.symm
  · rw [hM, Matrix.mul_assoc, h, Matrix.mul_zero]
  · have e : Q * ((1 + I • CoreArithmeticNs684) * W) = (2 : ℂ) • (Q * W) := by
      rw [← Matrix.mul_assoc, h_eq_hyp_9128, Matrix.smul_mul]
    rw [h, Matrix.mul_zero] at e
    simpa [h2] using e.symm
  · rw [hK, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  · have e : W * (1 - I • CoreArithmeticNs684) * P = (2 : ℂ) • (W * P) := by
      rw [Matrix.mul_assoc, h_step_hyp_37434, Matrix.mul_smul]
    rw [h, Matrix.zero_mul] at e
    simpa [h2] using e.symm

private def matrixLinearDef_524 (v : PlacedSiteTensor g ℂ) : AbelianHeightsNs14 g ℂ →ₗ[ℂ] AbelianHeightsNs14 g ℂ where
  toFun := matrix_linear_exists_lem_20 v
  map_add' A B := by ext i j; simp [matrix_linear_exists_lem_20, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by ext i j; simp [matrix_linear_exists_lem_20, Finset.mul_sum, mul_left_comm]

private lemma matrix_linear_eq_lem_13344 (A B : AbelianHeightsNs14 g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

private lemma matrix_inj_eq_lem_20 : Function.Injective (toC : AbelianHeightsNs14 g ℝ → AbelianHeightsNs14 g ℂ) :=
  Matrix.map_injective ofReal_injective

private lemma matrix_linear_lt_lem_336 (X : AbelianHeightsNs14 g ℂ) : X = toC (X.map re) + I • toC (X.map im) := by
  ext i j; apply Complex.ext <;> simp [toC]

private lemma matrix_linear_eq_lem_10064 (v : PlacedSiteTensor g ℤ) (U : AbelianHeightsNs14 g ℝ) :
    matrixLinearDef_524 (v.map (Int.cast : ℤ → ℂ)) (toC U) = toC (matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) U) := by
  ext i j; simp [matrixLinearDef_524, matrix_linear_exists_lem_20, toC]

private lemma matrix_linear_iff_lem_762 (v : PlacedSiteTensor g ℤ) (J : AbelianHeightsNs14 g ℝ) :
    (∀ X, matrixLinearDef_524 (v.map (Int.cast : ℤ → ℂ)) ((1 + I • toC J) * X - X * (1 + I • toC J)) =
      (1 + I • toC J) * matrixLinearDef_524 (v.map (Int.cast : ℤ → ℂ)) X -
        matrixLinearDef_524 (v.map (Int.cast : ℤ → ℂ)) X * (1 + I • toC J)) ↔
    ∀ Y, matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) (J * Y - Y * J) =
      J * matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) Y - matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) Y * J := by
  have h_le_hyp_13994 : ∀ X : AbelianHeightsNs14 g ℂ,
      (1 + I • toC J) * X - X * (1 + I • toC J) = I • (toC J * X - X * toC J) := by
    intro X
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have hD : ∀ U : AbelianHeightsNs14 g ℝ, toC J * toC U - toC U * toC J = toC (J * U - U * J) := by
    intro U; rw [matrix_linear_eq_lem_13344, matrix_eq_lem_460, matrix_eq_lem_460]
  have hsplit : ∀ A B : AbelianHeightsNs14 g ℂ,
      toC J * (A + I • B) - (A + I • B) * toC J = (toC J * A - A * toC J) + I • (toC J * B - B * toC J) := by
    intro A B
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  simp only [h_le_hyp_13994, map_smul]
  constructor
  · intro h Y
    have h' := smul_right_injective (AbelianHeightsNs14 g ℂ) I_ne_zero (h (toC Y))
    simp only [hD, matrix_linear_eq_lem_10064] at h'
    exact matrix_inj_eq_lem_20 h'
  · intro h X
    congr 1
    rw [matrix_linear_lt_lem_336 X, hsplit, map_add, map_smul, map_add, map_smul, hD, hD, matrix_linear_eq_lem_10064, matrix_linear_eq_lem_10064,
      matrix_linear_eq_lem_10064, matrix_linear_eq_lem_10064, hsplit, hD, hD, h, h]

theorem matrix_linear_eq_lem_13596 : IsMatrixLinearIffPred70 := by
  intro g 𝔩 N v τ₀ h₀ hP τ hτ
  set J := artinGaloisDef_132 τ with h_log_height_sum_hyp_2
  set E := matrixLinearDef_524 (v.map (Int.cast : ℤ → ℂ)) with h_step_hyp_46612
  set L : AbelianHeightsNs14 g ℂ := 1 + I • toC J with h_log_abs_hyp_20
  have h_le_hyp_4674 : J * J = -1 := ((matrix_linear_eq_lem_7998 g).1 τ hτ).1
  have h_mem_hyp_1720 : toC J * toC J = -1 := by
    rw [← matrix_eq_lem_460, h_le_hyp_4674]; ext i j; simp [toC, Matrix.one_apply]; split_ifs <;> simp
  have hL2 : L * L = L + L := by
    simp only [h_log_abs_hyp_20, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h_mem_hyp_1720,
      smul_add, smul_smul, I_mul_I]
    module
  have hR : (1 + 1 - L : AbelianHeightsNs14 g ℂ) = 1 - I • toC J := by rw [h_log_abs_hyp_20]; abel
  have h_step_hyp_33240 : matrixDef_796 g L = 1 + 1 - L := by
    rw [hR]; ext i j; simp [h_log_abs_hyp_20, toC, matrixDef_796, Matrix.one_apply]; ring
  have h_val_hyp_156 : ∀ X, matrixDef_796 g (E X) = E (matrixDef_796 g X) := by
    intro X; ext i j; simp [h_step_hyp_46612, matrixLinearDef_524, matrix_linear_exists_lem_20, matrixDef_796]
  obtain ⟨h_le_hyp_10838, hJP, hM, hK⟩ := matrix_exists_lem_166 τ hτ
  have hf1 : ∀ W, (matrixDef_792 τ * W * matrixDef_106 τ = 0 ↔ L * W * (1 - I • toC J) = 0) :=
    fun W => (matrix_linear_iff_of_matrix_lem_60 _ _ _ h_le_hyp_10838 hJP hM hK W).1
  have hf2 : ∀ W, (matrixDef_792 τ * W = 0 ↔ L * W = 0) := fun W => (matrix_linear_iff_of_matrix_lem_60 _ _ _ h_le_hyp_10838 hJP hM hK W).2.1
  have h_step_hyp_44570 : ∀ W, (W * matrixDef_106 τ = 0 ↔ W * (1 - I • toC J) = 0) :=
    fun W => (matrix_linear_iff_of_matrix_lem_60 _ _ _ h_le_hyp_10838 hJP hM hK W).2.2
  have hK0 : WittSubspacePointsNs4 (v.map (Int.cast : ℤ → ℂ)) τ ↔
      (∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0) ∧
      (∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) := by
    rw [hR]
    simp only [WittSubspacePointsNs4, hf1, hf2, h_step_hyp_44570]
    exact ⟨fun h => ⟨fun X hX => (h X).1 hX, fun X h1 h2 => (h X).2 ⟨h1, h2⟩⟩,
      fun h X => ⟨h.1 X, fun hX => h.2 X hX.1 hX.2⟩⟩
  have h5 := (matrix_linear_eq_lem_1458 g 𝔩 τ₀ h₀).2.2.2.2.2 N v hP
  rw [hK0]
  constructor
  · rintro ⟨h0, h1⟩
    have hc := (matrix_linear_iff_lem_762 v J).1 (matrix_linear_eq_lem_9014 L E hL2 h_step_hyp_33240 h_val_hyp_156 h0 h1)
    refine ⟨hτ, h₀.2.1, fun A hA => ?_⟩
    have hY : toR A ∈ matrixLinearDef_666 𝔩 := Submodule.subset_span ⟨A, hA, rfl⟩
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hP.1.ne'
    have h_step_hyp_43178 := h5.2.1 _ hY
    have key : J * toR A - toR A * J =
        (N : ℝ)⁻¹ • matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) (J * toR A - toR A * J) := by
      rw [hc, h_step_hyp_43178, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
    rw [key]
    exact Submodule.smul_mem _ _ (h5.1 _)
  · intro hN
    exact matrix_linear_eq_zero_lem_712 L E hL2 ((matrix_linear_iff_lem_762 v J).2 ((matrix_linear_eq_lem_1458 g 𝔩 τ hN).2.2.2.2.2 N v hP).2.2.2)

end MatrixLinearNs2372
