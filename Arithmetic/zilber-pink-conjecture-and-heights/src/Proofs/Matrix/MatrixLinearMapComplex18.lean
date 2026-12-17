import Mathlib
import Proofs.Derivation.DerivationMvpolyPoly28
import Proofs.Matrix.MatrixComplexAnalytic5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.I

open scoped MatrixGroups

namespace AuxNs4069

noncomputable section

def aux_sym_3931 (g : SL(2, ℤ)) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![p 0 * (g 0 0 : ℂ) ^ 2 - p 1 * (g 0 0 : ℂ) * (g 0 1 : ℂ) + p 2 * (g 0 1 : ℂ) ^ 2,
    -2 * p 0 * (g 0 0 : ℂ) * (g 1 0 : ℂ) + p 1 * ((g 0 0 : ℂ) * (g 1 1 : ℂ) + (g 0 1 : ℂ) * (g 1 0 : ℂ))
      - 2 * p 2 * (g 0 1 : ℂ) * (g 1 1 : ℂ),
    p 0 * (g 1 0 : ℂ) ^ 2 - p 1 * (g 1 0 : ℂ) * (g 1 1 : ℂ) + p 2 * (g 1 1 : ℂ) ^ 2]

def complexDef_129 (q : Fin 3 → ℚ) : Fin 3 → ℂ := fun j => (q j : ℂ)

theorem aux_decl_758 (p : Fin 3 → ℂ) :
    p = p 0 • complexDef_129 ![1, 0, 0] + p 1 • complexDef_129 ![0, 1, 0] + p 2 • complexDef_129 ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [complexDef_129]

theorem aux_eq_lem_9966 (g : SL(2, ℤ)) (q : Fin 3 → ℚ) : aux_sym_3931 g (complexDef_129 q) = complexDef_129 (push g q) := by
  ext j; fin_cases j <;> simp [aux_sym_3931, push, complexDef_129]

theorem eq_of_complex_lem_173 (g : SL(2, ℤ)) (p q : Fin 3 → ℂ) : aux_sym_3931 g (p + q) = aux_sym_3931 g p + aux_sym_3931 g q := by
  ext j; fin_cases j <;> simp [aux_sym_3931] <;> ring

theorem eq_of_complex_lem_770 (g : SL(2, ℤ)) (c : ℂ) (p : Fin 3 → ℂ) : aux_sym_3931 g (c • p) = c • aux_sym_3931 g p := by
  ext j; fin_cases j <;> simp [aux_sym_3931] <;> ring

theorem eq_of_complex_lem_955 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (p q : Fin 3 → ℂ) :
    complexSumDef_48 θ (p + q) = complexSumDef_48 θ p + complexSumDef_48 θ q := by
  ext j; simp [complexSumDef_48, Fin.sum_univ_three]; ring

theorem eq_of_complex_lem_263 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (c : ℂ) (p : Fin 3 → ℂ) :
    complexSumDef_48 θ (c • p) = c • complexSumDef_48 θ p := by
  ext j; simp [complexSumDef_48, Fin.sum_univ_three]; ring

theorem eq_of_linear_map_lem_66 (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (q : Fin 3 → ℚ) :
    complexSumDef_48 θ (complexDef_129 q) = complexDef_129 (θ q) := by
  have hq : q = q 0 • Pi.single 0 1 + q 1 • Pi.single 1 1 + q 2 • Pi.single 2 1 := by
    ext j; fin_cases j <;> simp
  have hθ : θ q = q 0 • θ (Pi.single 0 1) + q 1 • θ (Pi.single 1 1) + q 2 • θ (Pi.single 2 1) := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul]
  ext j
  rw [hθ]
  simp [complexSumDef_48, complexDef_129, Fin.sum_univ_three]

theorem eq_of_linear_map_complex_lem_2 (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ))
    (hyp : ∀ p, θ (push g p) = push h (θ p)) (p : Fin 3 → ℂ) :
    complexSumDef_48 θ (aux_sym_3931 g p) = aux_sym_3931 h (complexSumDef_48 θ p) := by
  rw [aux_decl_758 p]
  simp only [eq_of_complex_lem_173, eq_of_complex_lem_770, eq_of_complex_lem_955, eq_of_complex_lem_263, aux_eq_lem_9966, eq_of_linear_map_lem_66, hyp]

theorem eq_of_complex_lem_514 (c : ℂ) (p : Fin 3 → ℂ) (w : ℂ) : aux_sym_1521 (c • p) w = c * aux_sym_1521 p w := by
  simp [aux_sym_1521]; ring

theorem complex_eq_lem_264 (g : SL(2, ℤ)) : (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℂ) = 1 := by rw [h]; simp
  push_cast at h'
  exact h'

theorem complex_ne_zero_lem_59 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ AuxNs14) : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have aux_sym_6739 := congrArg Complex.im h
  have aux_sym_8919 := congrArg Complex.re h
  have hz' : 0 < z.im := hz
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at aux_sym_6739
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
    sub_zero, Complex.zero_re] at aux_sym_8919
  have hc : (g 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.mp aux_sym_6739 with h1 | h1
    · exact h1
    · linarith
  rw [hc, zero_mul, zero_add] at aux_sym_8919
  have aux_sym_6395 := g.det_coe
  rw [Matrix.det_fin_two] at aux_sym_6395
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  have hd' : g 1 1 = 0 := by exact_mod_cast aux_sym_8919
  rw [hc', hd'] at aux_sym_6395
  simp at aux_sym_6395

theorem complex_lem_211 (g : SL(2, ℤ)) {z : ℂ} (hz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0) :
    (![aux_sym_1354 g z ^ 2, -2 * aux_sym_1354 g z, 1] : Fin 3 → ℂ) =
      (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2)⁻¹ • aux_sym_3931 g ![z ^ 2, -2 * z, 1] := by
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (g 1 0 : ℂ) * z + (g 1 1 : ℂ) := ⟨_, rfl⟩
  have hm : aux_sym_1354 g z = ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / D := by rw [hD]; rfl
  rw [← hD] at hz ⊢
  rw [hm]
  ext j; fin_cases j
  · simp only [aux_sym_3931, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta]
    field_simp
    ring
  · simp only [aux_sym_3931, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_one]
    field_simp
    rw [hD]
    ring
  · simp only [aux_sym_3931, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk]
    field_simp
    rw [hD]
    ring

theorem complex_eq_lem_445 (h : SL(2, ℤ)) (p : Fin 3 → ℂ) {w : ℂ}
    (hw : (h 1 0 : ℂ) * w + (h 1 1 : ℂ) ≠ 0) :
    aux_sym_1521 (aux_sym_3931 h p) (aux_sym_1354 h w) * ((h 1 0 : ℂ) * w + (h 1 1 : ℂ)) ^ 2 = aux_sym_1521 p w := by
  have hd := complex_eq_lem_264 h
  have e0 : ∀ Z : ℂ, aux_sym_1521 (aux_sym_3931 h p) Z =
      p 0 * ((h 0 0 : ℂ) - (h 1 0 : ℂ) * Z) ^ 2 +
        p 1 * ((h 1 1 : ℂ) * Z - (h 0 1 : ℂ)) * ((h 0 0 : ℂ) - (h 1 0 : ℂ) * Z) +
          p 2 * ((h 1 1 : ℂ) * Z - (h 0 1 : ℂ)) ^ 2 := by
    intro Z; simp [aux_sym_1521, aux_sym_3931]; ring
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (h 1 0 : ℂ) * w + (h 1 1 : ℂ) := ⟨_, rfl⟩
  have hm : aux_sym_1354 h w = ((h 0 0 : ℂ) * w + (h 0 1 : ℂ)) / D := by rw [hD]; rfl
  rw [← hD] at hw ⊢
  have e1 : (h 0 0 : ℂ) - (h 1 0 : ℂ) * aux_sym_1354 h w = 1 / D := by
    rw [hm, eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw, hD]
    linear_combination hd
  have e2 : (h 1 1 : ℂ) * aux_sym_1354 h w - (h 0 1 : ℂ) = w / D := by
    rw [hm, eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw, hD]
    linear_combination w * hd
  rw [e0, e1, e2]
  simp only [aux_sym_1521]
  field_simp

theorem complex_eq_of_linear_map_lem_7 (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ))
    (hyp : ∀ p, θ (push g p) = push h (θ p)) {z w : ℂ}
    (hz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0) (hw : (h 1 0 : ℂ) * w + (h 1 1 : ℂ) ≠ 0) :
    AuxNs5395 θ (aux_sym_1354 g z) (aux_sym_1354 h w) * (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2 *
      ((h 1 0 : ℂ) * w + (h 1 1 : ℂ)) ^ 2) = AuxNs5395 θ z w := by
  unfold AuxNs5395
  rw [complex_lem_211 g hz, eq_of_complex_lem_263, eq_of_linear_map_complex_lem_2 θ g h hyp, eq_of_complex_lem_514, ← complex_eq_lem_445 h _ hw]
  field_simp

theorem complex_eq_lem_100 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ AuxNs14) :
    complexDef_647 (aux_sym_1354 g z) = ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 12 * complexDef_647 z := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hτ : (τ : ℂ) = z := rfl
  have h1 := aux_sym_1422.I.complex_eq_lem_405 g τ
  have h2 := (aux_sym_1422.J.MatrixComplexNs16.matrix_complex_eq_lem_4 g τ).2
  rw [hτ] at h1 h2
  unfold complexDef_647
  rw [h1, UpperHalfPlane.ofComplex_apply, ← hτ, UpperHalfPlane.ofComplex_apply, h2, hτ]

theorem aux_lem_10850 : linearMapDef_45 := by
  intro θ g h hyp z hz w hw
  have h_step_5611 := complex_ne_zero_lem_59 g hz
  have h_step_21191 := complex_ne_zero_lem_59 h hw
  have hP := complex_eq_of_linear_map_lem_7 θ g h hyp h_step_5611 h_step_21191
  unfold AuxNs3026
  rw [complex_eq_lem_100 g hz, complex_eq_lem_100 h hw, ← hP]
  ring

end

end AuxNs4069

theorem aux_lem_22915 : linearMapDef_45 := AuxNs4069.aux_lem_10850

end aux_sym_1422.I
