module
public import Proofs.Matrix.MatrixDetRingHomDefs
public import Proofs.Weierstrass.WeierstrassComplex2
public import Proofs.MvPolynomial.MvpolyMatrixDet166

@[expose] public section

namespace AuxNs3019.AuxNs345

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

noncomputable def complexDef_63 (g : SL(2, ℤ)) (τ : ℍ) : ℂ := (g 1 0 : ℂ) * τ + g 1 1

private lemma complex_ne_zero_lem_23 (g : SL(2, ℤ)) (τ : ℍ) :
    complexDef_63 g τ * ((g • τ : ℍ) : ℂ) = (g 0 0 : ℂ) * τ + g 0 1 ∧ complexDef_63 g τ ≠ 0 := by
  have h1 := coe_specialLinearGroup_apply g τ
  simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast] at h1
  have hf : complexDef_63 g τ ≠ 0 := by
    intro h
    have h2 : ((g • τ : ℍ) : ℂ) = 0 := by
      rw [h1]
      simp only [complexDef_63] at h
      rw [h, div_zero]
    have h3 := (g • τ).im_pos
    rw [← UpperHalfPlane.coe_im, h2, zero_im] at h3
    exact lt_irrefl _ h3
  refine ⟨?_, hf⟩
  rw [h1, complexDef_63]
  exact mul_div_cancel₀ _ hf

private lemma aux_eq_lem_10630 {R : Type*} [CommRing R] (g : SL(2, ℤ)) :
    (g 0 0 : R) * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast congrArg (Int.cast : ℤ → R) h

private lemma iff_of_complex_lem_106 (g : SL(2, ℤ)) (τ : ℍ) (x : ℂ) :
    x ∈ (aux_sym_2315 (g • τ)).lattice ↔ complexDef_63 g τ * x ∈ (aux_sym_2315 τ).lattice := by
  obtain ⟨key, hf⟩ := complex_ne_zero_lem_23 g τ
  have aux_sym_6395 : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := aux_eq_lem_10630 g
  simp only [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 1 1 + n * g 0 1, m * g 1 0 + n * g 0 0, ?_⟩
    change _ = complexDef_63 g τ * (m * 1 + n * ((g • τ : ℍ) : ℂ))
    push_cast
    simp only [complexDef_63] at key ⊢
    change (_ : ℂ) * 1 + _ * (τ : ℂ) = _
    linear_combination (-(n : ℂ)) * key
  · rintro ⟨m, n, h⟩
    change (m : ℂ) * 1 + n * (τ : ℂ) = complexDef_63 g τ * x at h
    refine ⟨g 0 0 * m - g 0 1 * n, g 1 1 * n - g 1 0 * m, ?_⟩
    change _ * 1 + _ * ((g • τ : ℍ) : ℂ) = x
    apply mul_left_cancel₀ hf
    rw [← h]
    push_cast
    simp only [complexDef_63] at key ⊢
    linear_combination ((g 1 1 : ℂ) * n - g 1 0 * m) * key + ((m : ℂ) + n * τ) * aux_sym_6395

private lemma matrix_zmod_eq_lem_29 (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ))
    (v : Fin 2 → ZMod p) (τ : ℍ) :
    ∃ ℓ ∈ (aux_sym_2315 τ).lattice, complexDef_63 g τ *
      aux_sym_728 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = aux_sym_728 p v τ + ℓ := by
  have : NeZero p := ⟨(aux_lem_19523 p).ne_zero⟩
  obtain ⟨key, -⟩ := complex_ne_zero_lem_23 g τ
  set w := (g.1.map ((↑) : ℤ → ZMod p)).mulVec v with hw
  have hw0 : w 0 = (g 0 0 : ZMod p) * v 0 + (g 0 1 : ZMod p) * v 1 := by
    simp [hw]
  have hw1 : w 1 = (g 1 0 : ZMod p) * v 0 + (g 1 1 : ZMod p) * v 1 := by
    simp [hw]
  have aux_sym_6395 : (g 0 0 : ZMod p) * g 1 1 - g 0 1 * g 1 0 = 1 := aux_eq_lem_10630 g
  have e1 : (p : ℤ) ∣ ((w 0).val : ℤ) * g 1 1 - ((w 1).val : ℤ) * g 0 1 - (v 0).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, hw0, hw1]
    linear_combination v 0 * aux_sym_6395
  have e2 : (p : ℤ) ∣ ((w 0).val : ℤ) * g 1 0 - ((w 1).val : ℤ) * g 0 0 + (v 1).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, hw0, hw1]
    linear_combination (-v 1) * aux_sym_6395
  obtain ⟨k, hk⟩ := e1
  obtain ⟨l, hl⟩ := e2
  have hk' : ((w 0).val : ℂ) * g 1 1 - ((w 1).val : ℂ) * g 0 1 - (v 0).val = p * k := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hk
  have hl' : ((w 0).val : ℂ) * g 1 0 - ((w 1).val : ℂ) * g 0 0 + (v 1).val = p * l := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hl
  have hp : (p : ℂ) * (p : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (aux_lem_19523 p).ne_zero)
  refine ⟨k * 1 + l * τ, PeriodPair.mem_lattice.2 ⟨k, l, rfl⟩, ?_⟩
  simp only [aux_sym_728, complexDef_63, div_eq_mul_inv] at key ⊢
  linear_combination (-((w 1).val : ℂ) * (p : ℂ)⁻¹) * key + (p : ℂ)⁻¹ * hk' +
    ((τ : ℂ) * (p : ℂ)⁻¹) * hl' + ((k : ℂ) + l * τ) * hp

theorem matrix_zmod_lem_6 (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ) :
    weierstrassZmodComplexDef p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      complexDef_63 g τ ^ 2 * weierstrassZmodComplexDef p v τ := by
  obtain ⟨-, hf⟩ := complex_ne_zero_lem_23 g τ
  obtain ⟨aux_sym_3318, -, -⟩ := weierstrass_complex_eq_lem_5 (aux_sym_2315 τ) (aux_sym_2315 (g • τ)) _ hf
    (iff_of_complex_lem_106 g τ)
  obtain ⟨ℓ, hℓ, h⟩ := matrix_zmod_eq_lem_29 p g v τ
  rw [weierstrassZmodComplexDef, weierstrassZmodComplexDef, aux_sym_3318, h]
  exact congrArg _ (PeriodPair.weierstrassP_add_coe _ _ ⟨ℓ, hℓ⟩)

theorem aux_eq_lem_6740 (g : SL(2, ℤ)) (τ : ℍ) :
    complexDef_157 (g • τ) = complexDef_63 g τ ^ 4 * complexDef_157 τ ∧
      complexDef_214 (g • τ) = complexDef_63 g τ ^ 6 * complexDef_214 τ ∧
      complexDef_55 (g • τ) = complexDef_63 g τ ^ 12 * complexDef_55 τ := by
  obtain ⟨-, hf⟩ := complex_ne_zero_lem_23 g τ
  obtain ⟨-, h₂, h₃⟩ := weierstrass_complex_eq_lem_5 (aux_sym_2315 τ) (aux_sym_2315 (g • τ)) _ hf
    (iff_of_complex_lem_106 g τ)
  have h₄ : complexDef_157 (g • τ) = complexDef_63 g τ ^ 4 * complexDef_157 τ := by
    rw [complexDef_157, complexDef_157, h₂]; ring
  have h₆ : complexDef_214 (g • τ) = complexDef_63 g τ ^ 6 * complexDef_214 τ := by
    rw [complexDef_214, complexDef_214, h₃]; ring
  refine ⟨h₄, h₆, ?_⟩
  rw [complexDef_55, complexDef_55, h₄, h₆]
  ring

theorem aux_lem_15808 : matrixZmodComplexDef_17 := by
  intro p _ g v τ
  exact matrix_zmod_lem_6 p g v τ

theorem aux_lem_15322 : matrixZmodDef_19 := by
  intro k p _ g v τ
  obtain ⟨-, hf⟩ := complex_ne_zero_lem_23 g τ
  obtain ⟨h₄, h₆, hΔ⟩ := aux_eq_lem_6740 g τ
  have h_step_10176 : complexDef_63 g τ ^ 12 ≠ 0 := pow_ne_zero 12 hf
  fin_cases k <;> simp only [zmodComplexDef_17]
  · rw [matrix_zmod_lem_6, h₄, h₆, hΔ]
    generalize complexDef_63 g τ = f at h_step_10176 ⊢
    rw [show f ^ 4 * complexDef_157 τ * (f ^ 6 * complexDef_214 τ) * (f ^ 2 * weierstrassZmodComplexDef p v τ) =
        f ^ 12 * (complexDef_157 τ * complexDef_214 τ * weierstrassZmodComplexDef p v τ) by ring, mul_div_mul_left _ _ h_step_10176]
  · rw [matrix_zmod_lem_6, h₄, hΔ]
    generalize complexDef_63 g τ = f at h_step_10176 ⊢
    rw [show (f ^ 4 * complexDef_157 τ) ^ 2 * (f ^ 2 * weierstrassZmodComplexDef p v τ) ^ 2 =
        f ^ 12 * (complexDef_157 τ ^ 2 * weierstrassZmodComplexDef p v τ ^ 2) by ring, mul_div_mul_left _ _ h_step_10176]
  · rw [matrix_zmod_lem_6, h₆, hΔ]
    generalize complexDef_63 g τ = f at h_step_10176 ⊢
    rw [show f ^ 6 * complexDef_214 τ * (f ^ 2 * weierstrassZmodComplexDef p v τ) ^ 3 =
        f ^ 12 * (complexDef_214 τ * weierstrassZmodComplexDef p v τ ^ 3) by ring, mul_div_mul_left _ _ h_step_10176]

end AuxNs3019.AuxNs345
