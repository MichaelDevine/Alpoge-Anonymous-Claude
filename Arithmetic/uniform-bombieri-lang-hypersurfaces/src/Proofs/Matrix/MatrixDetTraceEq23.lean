module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
import all Proofs.Matrix.MatrixDetZmod8

@[expose] public section

namespace AuxNs3019.AuxNs273


open UpperHalfPlane
open scoped MatrixGroups

private theorem matrix_trace_eq_lem_4 {R : Type*} [CommRing R] (S ψ : Matrix (Fin 2) (Fin 2) R) :
    (S * ψ.adjugate).trace = (S.adjugate * ψ).trace := by
  simp only [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

theorem matrix_zmod_eq_of_det_lem_3 {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hS : S.det = 1) (aux_sym_6778 : (S.adjugate * ψ).trace = 0) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = S ∧ ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ),
      s.card = ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ ∧
        ∀ X ∈ s, AuxNs1222 ψ X ∧ -X ∉ s ∧ ∀ τ : ℍ, aux_sym_9908 X τ (γ • τ) := by
  obtain ⟨γ, hγ⟩ := zmod_eq_of_det_lem (p := p) hS
  refine ⟨γ, hγ, ?_⟩
  set K := ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ with hK
  have aux_sym_2065 : K ^ 4 ≤ p := by
    have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have h1 : (K : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le h0
    have h2 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = p := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      norm_num
    have h3 : (K : ℝ) ^ 4 ≤ p := h2 ▸ pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
    exact_mod_cast h3
  have h_step_33077 : γ.1.det = 1 := γ.2
  have aux_sym_6395 : ∀ k : ℤ, (k • γ.1).det = k ^ 2 := fun k => by
    rw [Matrix.det_smul, h_step_33077, Fintype.card_fin, mul_one]
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) • γ.1 := by
    intro a b hab
    have h := congrArg Matrix.det hab
    simp only [aux_sym_6395] at h
    exact Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) (by exact_mod_cast h)
  refine ⟨(Finset.Icc 1 K).image fun k : ℕ => (k : ℤ) • γ.1, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc, Nat.add_sub_cancel]
  intro X hX
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
  obtain ⟨aux_sym_6640, h_step_54400⟩ := Finset.mem_Icc.1 hk
  have h_step_54209 : k ^ 4 ≤ p := (Nat.pow_le_pow_left h_step_54400 4).trans aux_sym_2065
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hkp : k < p := by
    by_contra h
    push Not at h
    have h1 : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 2 * k ≤ k ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have h_step_49685 : ((k : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have aux_sym_5060 : ((k : ℤ) • γ.1).map ((↑) : ℤ → ZMod p) = ((k : ℤ) : ZMod p) • S := by
    rw [← hγ]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  have h_step_36473 : 0 < ((k : ℤ) • γ.1).det := by
    rw [aux_sym_6395]
    positivity
  refine ⟨⟨?_, h_step_36473, Or.inl ⟨?_, ?_⟩⟩, ?_, fun τ => ⟨h_step_36473, ?_⟩⟩
  · rw [aux_sym_5060]
    intro h0
    have h := congrArg Matrix.det h0
    rw [Matrix.det_smul, hS, Matrix.det_zero] at h
    simp at h
    exact h_step_49685 (by exact_mod_cast h)
  · rw [aux_sym_5060, Matrix.smul_mul, Matrix.trace_smul, matrix_trace_eq_lem_4 S ψ, aux_sym_6778, smul_zero]
  · rw [aux_sym_6395, ← pow_mul]
    exact_mod_cast h_step_54209
  · intro hneg
    obtain ⟨k', hk', h_step_14487⟩ := Finset.mem_image.1 hneg
    have h_step_9919 := (Finset.mem_Icc.1 hk').1
    have hsum : ((k' : ℤ) + k) • γ.1 = 0 := by
      rw [add_smul, h_step_14487, neg_add_cancel]
    have h := congrArg Matrix.det hsum
    rw [aux_sym_6395, Matrix.det_zero] at h
    have : (0 : ℤ) < (k' : ℤ) + k := by omega
    nlinarith
  · have aux_sym_2955 := UpperHalfPlane.coe_specialLinearGroup_apply γ τ
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at aux_sym_2955
    have hD : (γ 1 0 : ℂ) * τ + γ 1 1 ≠ 0 := by
      intro hD
      have aux_sym_6739 := (γ • τ).im_pos
      rw [← UpperHalfPlane.coe_im, aux_sym_2955, hD, div_zero] at aux_sym_6739
      simp at aux_sym_6739
    rw [aux_sym_2955]
    simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    rw [mul_div_assoc', eq_div_iff hD]
    ring

end AuxNs3019.AuxNs273
