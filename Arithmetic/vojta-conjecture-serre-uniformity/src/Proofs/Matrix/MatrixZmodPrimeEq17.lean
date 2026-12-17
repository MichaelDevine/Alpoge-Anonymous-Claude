module
public import Proofs.Complex.ComplexFinsetCard
public import Proofs.MvPolynomial.MvpolyPolyPowerSeriesEq6
import Proofs.Matrix.MatrixZmodPrime18
import Proofs.Complex.ComplexEq2
import Proofs.Weierstrass.WeierstrassLinIndepZmodMem
import Proofs.Matrix.MatrixComplexFilterEqZero

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix ModularGroup
open scoped MatrixGroups

section Helpers

private lemma zmod_eq_lem_61 (p : ℕ) (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map (↑) * h.1.map (↑) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma matrix_zmod_ne_zero_lem_3 (p : ℕ) (g : SL(2, ℤ)) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := by
  intro h
  apply ha
  have h' := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simp only [mulVec_zero] at h'
  rwa [mulVec_mulVec, ← zmod_eq_lem_61, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec] at h'

private lemma matrix_zmod_eq_lem_28 (p : ℕ) (g : SL(2, ℤ)) (a : Fin 2 → ZMod p) :
    ((-g).1.map ((↑) : ℤ → ZMod p)).mulVec a = -((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.map_neg _ Int.cast_neg, Matrix.neg_mulVec]

private lemma matrix_zmod_eq_lem (p : ℕ) (a : Fin 2 → ZMod p) :
    ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a = a := by
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]

private lemma matrix_zmod_of_prime_lem {p c : ℕ} [Fact p.Prime] {U : SL(2, ℤ)} (hU : U ∈ finsetDef_139 c)
    (a : Fin 2 → ZMod p) :
    weierstrassZmodComplexDef p ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (complexDef_102 c) =
      complexDef_63 U (complexDef_102 c) ^ 2 * weierstrassZmodComplexDef p a (complexDef_102 c) := by
  have h := matrix_zmod_lem_6 p U a (complexDef_102 c)
  rwa [(aux_iff_lem_2063 c U).2 hU] at h

private lemma matrix_zmod_ne_of_prime_lem (h_step_8187 : polyIdealAlgHomDef_3) {p c : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ finsetDef_139 c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a)
    (hj : aux_sym_10519 (complexDef_102 c) ∈ aux_sym_540 p) {U : SL(2, ℤ)}
    (hU : U ∈ finsetDef_139 c) (hU' : -U ∈ finsetDef_139 c) :
    weierstrassZmodComplexDef p b (complexDef_102 c) ≠
        weierstrassZmodComplexDef p ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (complexDef_102 c) ∧
      ∃ m : ℕ, IsIntegral (aux_sym_540 p) ((p : ℂ) ^ m /
        zmodComplexDef_13 p b ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (complexDef_102 c)) := by
  have h₀ := matrix_zmod_ne_zero_lem_3 p U ha
  have h₁ := hab U hU
  have h₂ : b ≠ -((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) := by
    rw [← matrix_zmod_eq_lem_28]
    exact hab _ hU'
  exact ⟨ne_of_zmod_lem_11 p _ _ hb h₀ h₁ h₂ _,
    complex_exists_of_zmod_prime_lem h_step_8187 hb h₀ h₁ h₂ hj⟩

private lemma ne_zero_of_zmod_lem_20 {p : ℕ} {a b : Fin 2 → ZMod p} {τ : ℍ}
    (h : weierstrassZmodComplexDef p b τ ≠ weierstrassZmodComplexDef p a τ) : zmodComplexDef_13 p b a τ ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h)) (pow_ne_zero _ (aux_ne_zero_lem_948 τ))

private lemma complex_ne_of_prime_lem {p : ℕ} [Fact p.Prime] {u v K W : ℂ} (c : ℕ)
    (hK : (6 : ℂ) ^ 48 = K * c) (hD : (u - v) ^ 12 = K * W) (hK0 : K ≠ 0) (h_step_30850 : W ≠ 0) {m : ℕ}
    (hW : IsIntegral (aux_sym_540 p) ((p : ℂ) ^ m / W)) :
    u ≠ v ∧ ∃ n : ℕ, IsIntegral (aux_sym_540 p) ((6 * p : ℂ) ^ n / (u - v)) := by
  have hKW : K * W ≠ 0 := mul_ne_zero hK0 h_step_30850
  have hD0 : u - v ≠ 0 := fun h => hKW (by rw [← hD, h, zero_pow (by norm_num)])
  refine ⟨sub_ne_zero.1 hD0, m + 4, ?_⟩
  have hc : IsIntegral (aux_sym_540 p)
      (((c * 6 ^ (12 * m) * p ^ (11 * m + 48) : ℕ)) : ℂ) := by
    exact isIntegral_natCast (R := aux_sym_540 p) (B := ℂ) _
  refine IsIntegral.of_pow (n := 12) (by norm_num) ?_
  have e : ((6 * p : ℂ) ^ (m + 4) / (u - v)) ^ 12 =
      (((c * 6 ^ (12 * m) * p ^ (11 * m + 48) : ℕ)) : ℂ) * ((p : ℂ) ^ m / W) := by
    rw [div_pow, hD, mul_div_assoc', div_eq_div_iff hKW h_step_30850]
    push_cast
    linear_combination ((6 : ℂ) ^ (12 * m) * (p : ℂ) ^ (12 * m + 48) * W) * hK
  rw [e]
  exact hc.mul hW

end Helpers

private lemma complex_ne_of_matrix_zmod_lem (h_step_8187 : polyIdealAlgHomDef_3) {p : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ finsetDef_139 0, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    zmodComplexDef_17 2 p b (complexDef_102 0) ≠ zmodComplexDef_17 2 p a (complexDef_102 0) ∧
      ∃ m : ℕ, IsIntegral (aux_sym_540 p) ((6 * p : ℂ) ^ m /
        (zmodComplexDef_17 2 p b (complexDef_102 0) - zmodComplexDef_17 2 p a (complexDef_102 0))) := by
  have hj : aux_sym_10519 (complexDef_102 0) ∈ aux_sym_540 p := by
    rw [aux_eq_lem_6244, aux_eq_zero_lem_29]
    exact zero_mem _
  have h1 : (1 : SL(2, ℤ)) ∈ finsetDef_139 0 := aux_mem_lem_1014 0
  have hm1 : (-1 : SL(2, ℤ)) ∈ finsetDef_139 0 := by simp [finsetDef_139]
  have hR : S * T ∈ finsetDef_139 0 := by simp [finsetDef_139]
  have hR' : -(S * T) ∈ finsetDef_139 0 := by simp [finsetDef_139]
  have hQ : T⁻¹ * S ∈ finsetDef_139 0 := by simp [finsetDef_139]
  have hQ' : -(T⁻¹ * S) ∈ finsetDef_139 0 := by simp [finsetDef_139]
  obtain ⟨ω, h_step_48508⟩ : ∃ ω : ℂ, (complexDef_102 0 : ℂ) = ω := ⟨_, rfl⟩
  have hω : ω ^ 2 = -ω - 1 := by
    rw [← h_step_48508, aux_eq_lem_6244]
    exact UpperHalfPlane.ρ_sq
  have hfR : complexDef_63 (S * T) (complexDef_102 0) = ω + 1 := by
    simp [complexDef_63, ModularGroup.coe_S, ModularGroup.coe_T, h_step_48508]
  have h_step_34161 : complexDef_63 (T⁻¹ * S) (complexDef_102 0) = ω := by
    simp [complexDef_63, ModularGroup.coe_S, h_step_48508]
  have h4 : ω ^ 4 = ω := by linear_combination (ω * (ω - 1)) * hω
  have h_step_39489 : ω - 1 ≠ 0 := by
    intro h
    have aux_sym_6739 := (complexDef_102 0).im_pos
    rw [← UpperHalfPlane.coe_im, h_step_48508, sub_eq_zero.1 h] at aux_sym_6739
    simp at aux_sym_6739
  have h_step_8279 : complexDef_157 (complexDef_102 0) = 0 := by
    have h := (aux_eq_lem_6740 (T⁻¹ * S) (complexDef_102 0)).1
    rw [(aux_iff_lem_2063 0 _).2 hQ, h_step_34161] at h
    have h' : (ω - 1) * complexDef_157 (complexDef_102 0) = 0 := by
      linear_combination (-1 : ℂ) * h - complexDef_157 (complexDef_102 0) * h4
    exact (mul_eq_zero.1 h').resolve_left h_step_39489
  have hC : complexDef_214 (complexDef_102 0) ^ 2 = -(1728 * complexDef_55 (complexDef_102 0)) := by
    simp only [complexDef_55, h_step_8279]
    ring
  have hΔ := aux_ne_zero_lem_948 (complexDef_102 0)
  have hx1 := matrix_zmod_of_prime_lem (p := p) hR a
  rw [hfR, show (ω + 1) ^ 2 = ω by linear_combination hω] at hx1
  have hx2 := matrix_zmod_of_prime_lem (p := p) hQ a
  rw [h_step_34161] at hx2
  obtain ⟨hne1, n1, hn1⟩ := matrix_zmod_ne_of_prime_lem h_step_8187 ha hb hab hj h1 hm1
  obtain ⟨hne2, aux_sym_6544, hn2⟩ := matrix_zmod_ne_of_prime_lem h_step_8187 ha hb hab hj hR hR'
  obtain ⟨h_step_19760, aux_sym_1186, hn3⟩ := matrix_zmod_ne_of_prime_lem h_step_8187 ha hb hab hj hQ hQ'
  rw [matrix_zmod_eq_lem] at hne1 hn1
  have hW : IsIntegral (aux_sym_540 p) ((p : ℂ) ^ (n1 + aux_sym_6544 + aux_sym_1186) /
      (zmodComplexDef_13 p b a (complexDef_102 0) *
        zmodComplexDef_13 p b (((S * T).1.map ((↑) : ℤ → ZMod p)).mulVec a) (complexDef_102 0) *
        zmodComplexDef_13 p b (((T⁻¹ * S).1.map ((↑) : ℤ → ZMod p)).mulVec a) (complexDef_102 0))) := by
    rw [pow_add, pow_add, mul_div_mul_comm, mul_div_mul_comm]
    exact (hn1.mul hn2).mul hn3
  have h_step_30850 := mul_ne_zero (mul_ne_zero (ne_zero_of_zmod_lem_20 hne1)
    (ne_zero_of_zmod_lem_20 hne2)) (ne_zero_of_zmod_lem_20 h_step_19760)
  have hD : (zmodComplexDef_17 2 p b (complexDef_102 0) - zmodComplexDef_17 2 p a (complexDef_102 0)) ^ 12 =
      (1728 : ℂ) ^ 6 * (zmodComplexDef_13 p b a (complexDef_102 0) *
        zmodComplexDef_13 p b (((S * T).1.map ((↑) : ℤ → ZMod p)).mulVec a) (complexDef_102 0) *
        zmodComplexDef_13 p b (((T⁻¹ * S).1.map ((↑) : ℤ → ZMod p)).mulVec a) (complexDef_102 0)) := by
    simp only [zmodComplexDef_17, zmodComplexDef_13, hx1, hx2]
    generalize weierstrassZmodComplexDef p a (complexDef_102 0) = X
    generalize weierstrassZmodComplexDef p b (complexDef_102 0) = Y
    generalize complexDef_214 (complexDef_102 0) = C at hC ⊢
    generalize complexDef_55 (complexDef_102 0) = Δ at hC hΔ ⊢
    have hfac : (Y - X) * (Y - ω * X) * (Y - ω ^ 2 * X) = Y ^ 3 - X ^ 3 := by
      linear_combination (-X * Y ^ 2 + ω * X ^ 2 * Y - (ω - 1) * X ^ 3) * hω
    rw [show C * Y ^ 3 / Δ - C * X ^ 3 / Δ =
      C * ((Y - X) * (Y - ω * X) * (Y - ω ^ 2 * X)) / Δ by rw [hfac]; ring]
    rw [div_pow, mul_pow, show C ^ 12 = (C ^ 2) ^ 6 by ring, hC]
    generalize (1728 : ℂ) = k
    field_simp
  exact complex_ne_of_prime_lem (2 ^ 12 * 3 ^ 30) (by norm_num) hD (by norm_num) h_step_30850 hW

private lemma complex_ne_of_matrix_zmod_lem_2 (h_step_8187 : polyIdealAlgHomDef_3) {p : ℕ} [Fact p.Prime] {c : ℕ} (hc : c ≠ 0)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ finsetDef_139 c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    zmodComplexDef_17 1 p b (complexDef_102 c) ≠ zmodComplexDef_17 1 p a (complexDef_102 c) ∧
      ∃ m : ℕ, IsIntegral (aux_sym_540 p) ((6 * p : ℂ) ^ m /
        (zmodComplexDef_17 1 p b (complexDef_102 c) - zmodComplexDef_17 1 p a (complexDef_102 c))) := by
  have aux_sym_2202 : complexDef_102 c = UpperHalfPlane.I := by simp [complexDef_102, hc]
  have hj : aux_sym_10519 (complexDef_102 c) ∈ aux_sym_540 p := by
    rw [aux_sym_2202, aux_eq_lem_5386]
    exact_mod_cast natCast_mem (aux_sym_540 p) 1728
  have h1 : (1 : SL(2, ℤ)) ∈ finsetDef_139 c := aux_mem_lem_1014 c
  have hm1 : (-1 : SL(2, ℤ)) ∈ finsetDef_139 c := by simp [finsetDef_139, hc]
  have hS : S ∈ finsetDef_139 c := by simp [finsetDef_139, hc]
  have hS' : -S ∈ finsetDef_139 c := by simp [finsetDef_139, hc]
  have aux_sym_3593 : complexDef_63 S (complexDef_102 c) = Complex.I := by
    simp [complexDef_63, ModularGroup.coe_S, aux_sym_2202]
  have h_step_22462 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]
    norm_num
  have h_step_46974 : complexDef_214 (complexDef_102 c) = 0 := by
    have h := (aux_eq_lem_6740 S (complexDef_102 c)).2.1
    rw [(aux_iff_lem_2063 c _).2 hS, aux_sym_3593, h_step_22462] at h
    linear_combination h / 2
  have hC : complexDef_157 (complexDef_102 c) ^ 3 = 1728 * complexDef_55 (complexDef_102 c) := by
    simp only [complexDef_55, h_step_46974]
    ring
  have hΔ := aux_ne_zero_lem_948 (complexDef_102 c)
  have hx1 := matrix_zmod_of_prime_lem (p := p) hS a
  rw [aux_sym_3593, Complex.I_sq] at hx1
  obtain ⟨hne1, n1, hn1⟩ := matrix_zmod_ne_of_prime_lem h_step_8187 ha hb hab hj h1 hm1
  obtain ⟨hne2, aux_sym_6544, hn2⟩ := matrix_zmod_ne_of_prime_lem h_step_8187 ha hb hab hj hS hS'
  rw [matrix_zmod_eq_lem] at hne1 hn1
  have hW : IsIntegral (aux_sym_540 p) ((p : ℂ) ^ (n1 + aux_sym_6544) /
      (zmodComplexDef_13 p b a (complexDef_102 c) *
        zmodComplexDef_13 p b ((S.1.map ((↑) : ℤ → ZMod p)).mulVec a) (complexDef_102 c))) := by
    rw [pow_add, mul_div_mul_comm]
    exact hn1.mul hn2
  have h_step_30850 := mul_ne_zero (ne_zero_of_zmod_lem_20 hne1) (ne_zero_of_zmod_lem_20 hne2)
  have hD : (zmodComplexDef_17 1 p b (complexDef_102 c) - zmodComplexDef_17 1 p a (complexDef_102 c)) ^ 12 =
      (1728 : ℂ) ^ 8 * (zmodComplexDef_13 p b a (complexDef_102 c) *
        zmodComplexDef_13 p b ((S.1.map ((↑) : ℤ → ZMod p)).mulVec a) (complexDef_102 c)) := by
    simp only [zmodComplexDef_17, zmodComplexDef_13, hx1]
    generalize weierstrassZmodComplexDef p a (complexDef_102 c) = X
    generalize weierstrassZmodComplexDef p b (complexDef_102 c) = Y
    generalize complexDef_157 (complexDef_102 c) = C at hC ⊢
    generalize complexDef_55 (complexDef_102 c) = Δ at hC hΔ ⊢
    rw [show C ^ 2 * Y ^ 2 / Δ - C ^ 2 * X ^ 2 / Δ =
      C ^ 2 * ((Y - X) * (Y - -1 * X)) / Δ by ring]
    rw [div_pow, mul_pow, show (C ^ 2) ^ 12 = (C ^ 3) ^ 8 by ring, hC]
    generalize (1728 : ℂ) = k
    field_simp
  exact complex_ne_of_prime_lem (3 ^ 24) (by norm_num) hD (by norm_num) h_step_30850 hW

theorem complex_ne_of_matrix_zmod_lem_3 (h_step_8187 : polyIdealAlgHomDef_3) {p : ℕ}
    [Fact p.Prime] {c : ℕ} {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ finsetDef_139 c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    zmodComplexDef_17 (auxDef_13531 c) p b (complexDef_102 c) ≠ zmodComplexDef_17 (auxDef_13531 c) p a (complexDef_102 c) ∧
      ∃ m : ℕ, IsIntegral (aux_sym_540 p) ((6 * p : ℂ) ^ m /
        (zmodComplexDef_17 (auxDef_13531 c) p b (complexDef_102 c) -
          zmodComplexDef_17 (auxDef_13531 c) p a (complexDef_102 c))) := by
  by_cases hc : c = 0
  · subst hc
    rw [show auxDef_13531 0 = 2 from rfl]
    exact complex_ne_of_matrix_zmod_lem h_step_8187 ha hb hab
  · rw [show auxDef_13531 c = 1 by simp [auxDef_13531, hc]]
    exact complex_ne_of_matrix_zmod_lem_2 h_step_8187 hc ha hb hab

end AuxNs3019
