module
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraph220
public import Proofs.PolynomialRings.CorollariesHelpersZmodEq1120Part2
import Proofs.AbelianHeights.CorollariesAbelianHeights82
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart33
import Proofs.AbelianHeights.CorollariesAbelianHeightsMemPart2
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart51

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix ModularGroup
open scoped MatrixGroups

section Helpers

private lemma zmod_eq_lem_270 (p : ℕ) (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map (↑) * h.1.map (↑) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma zmod_ne_zero_lem_64 (p : ℕ) (g : SL(2, ℤ)) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := by
  intro h
  apply ha
  have h' := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simp only [mulVec_zero] at h'
  rwa [mulVec_mulVec, ← zmod_eq_lem_270, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec] at h'

private lemma zmod_eq_lem_990 (p : ℕ) (g : SL(2, ℤ)) (a : Fin 2 → ZMod p) :
    ((-g).1.map ((↑) : ℤ → ZMod p)).mulVec a = -((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.map_neg _ Int.cast_neg, Matrix.neg_mulVec]

private lemma zmod_eq_lem_20 (p : ℕ) (a : Fin 2 → ZMod p) :
    ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a = a := by
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]

private lemma zmod_eq_of_prime_lem_30 {p c : ℕ} [Fact p.Prime] {U : SL(2, ℤ)} (hU : U ∈ combinatoricsGraphDef_220 c)
    (a : Fin 2 → ZMod p) :
    zmodZmodDef_50 p ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (abelianHeightsDef_154 c) =
      abelianHeightsDef_82 U (abelianHeightsDef_154 c) ^ 2 * zmodZmodDef_50 p a (abelianHeightsDef_154 c) := by
  have h := zmod_eq_of_prime_lem_52 p U a (abelianHeightsDef_154 c)
  rwa [(combinatorics_graph_iff_lem_502 c U).2 hU] at h

private lemma core_arithmetic_prop_of_prime_zmod_lem_16 (h_step_hyp_9322 : PolyIdealHasSumStruct2) {p c : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ combinatoricsGraphDef_220 c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a)
    (hj : discrMatrixDef (abelianHeightsDef_154 c) ∈ matrixZmodPrimeDef p) {U : SL(2, ℤ)}
    (hU : U ∈ combinatoricsGraphDef_220 c) (hU' : -U ∈ combinatoricsGraphDef_220 c) :
    zmodZmodDef_50 p b (abelianHeightsDef_154 c) ≠
        zmodZmodDef_50 p ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (abelianHeightsDef_154 c) ∧
      ∃ m : ℕ, IsIntegral (matrixZmodPrimeDef p) ((p : ℂ) ^ m /
        zmodDef_236 p b ((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) (abelianHeightsDef_154 c)) := by
  have h₀ := zmod_ne_zero_lem_64 p U ha
  have h₁ := hab U hU
  have h₂ : b ≠ -((U.1.map ((↑) : ℤ → ZMod p)).mulVec a) := by
    rw [← zmod_eq_lem_990]
    exact hab _ hU'
  exact ⟨matrix_linear_ne_of_prime_zmod_lem_4 p _ _ hb h₀ h₁ h₂ _,
    polynomial_rings_prop_of_prime_zmod_lem h_step_hyp_9322 hb h₀ h₁ h₂ hj⟩

private lemma core_arithmetic_ne_zero_of_zmod_lem {p : ℕ} {a b : Fin 2 → ZMod p} {τ : ℍ}
    (h : zmodZmodDef_50 p b τ ≠ zmodZmodDef_50 p a τ) : zmodDef_236 p b a τ ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h)) (pow_ne_zero _ (discr_ne_zero_lem_16 τ))

private lemma core_arithmetic_prop_of_prime_lem_82 {p : ℕ} [Fact p.Prime] {u v K W : ℂ} (c : ℕ)
    (hK : (6 : ℂ) ^ 48 = K * c) (hD : (u - v) ^ 12 = K * W) (hK0 : K ≠ 0) (h_prod_ne_zero_hyp_6 : W ≠ 0) {m : ℕ}
    (hW : IsIntegral (matrixZmodPrimeDef p) ((p : ℂ) ^ m / W)) :
    u ≠ v ∧ ∃ n : ℕ, IsIntegral (matrixZmodPrimeDef p) ((6 * p : ℂ) ^ n / (u - v)) := by
  have hKW : K * W ≠ 0 := mul_ne_zero hK0 h_prod_ne_zero_hyp_6
  have hD0 : u - v ≠ 0 := fun h => hKW (by rw [← hD, h, zero_pow (by norm_num)])
  refine ⟨sub_ne_zero.1 hD0, m + 4, ?_⟩
  have hc : IsIntegral (matrixZmodPrimeDef p)
      (((c * 6 ^ (12 * m) * p ^ (11 * m + 48) : ℕ)) : ℂ) := by
    exact isIntegral_natCast (R := matrixZmodPrimeDef p) (B := ℂ) _
  refine IsIntegral.of_pow (n := 12) (by norm_num) ?_
  have e : ((6 * p : ℂ) ^ (m + 4) / (u - v)) ^ 12 =
      (((c * 6 ^ (12 * m) * p ^ (11 * m + 48) : ℕ)) : ℂ) * ((p : ℂ) ^ m / W) := by
    rw [div_pow, hD, mul_div_assoc', div_eq_div_iff hKW h_prod_ne_zero_hyp_6]
    push_cast
    linear_combination ((6 : ℂ) ^ (12 * m) * (p : ℂ) ^ (12 * m + 48) * W) * hK
  rw [e]
  exact hc.mul hW

end Helpers

private lemma core_arithmetic_prop_of_prime_zmod_lem_2 (h_step_hyp_9322 : PolyIdealHasSumStruct2) {p : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ combinatoricsGraphDef_220 0, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    absZmodDef_24 2 p b (abelianHeightsDef_154 0) ≠ absZmodDef_24 2 p a (abelianHeightsDef_154 0) ∧
      ∃ m : ℕ, IsIntegral (matrixZmodPrimeDef p) ((6 * p : ℂ) ^ m /
        (absZmodDef_24 2 p b (abelianHeightsDef_154 0) - absZmodDef_24 2 p a (abelianHeightsDef_154 0))) := by
  have hj : discrMatrixDef (abelianHeightsDef_154 0) ∈ matrixZmodPrimeDef p := by
    rw [combinatorics_graph_iff_lem_172, core_arithmetic_eq_zero_lem_18]
    exact zero_mem _
  have h1 : (1 : SL(2, ℤ)) ∈ combinatoricsGraphDef_220 0 := combinatorics_graph_lt_lem_298 0
  have hm1 : (-1 : SL(2, ℤ)) ∈ combinatoricsGraphDef_220 0 := by simp [combinatoricsGraphDef_220]
  have hR : S * T ∈ combinatoricsGraphDef_220 0 := by simp [combinatoricsGraphDef_220]
  have hR' : -(S * T) ∈ combinatoricsGraphDef_220 0 := by simp [combinatoricsGraphDef_220]
  have hQ : T⁻¹ * S ∈ combinatoricsGraphDef_220 0 := by simp [combinatoricsGraphDef_220]
  have hQ' : -(T⁻¹ * S) ∈ combinatoricsGraphDef_220 0 := by simp [combinatoricsGraphDef_220]
  obtain ⟨ω, h_step_hyp_54782⟩ : ∃ ω : ℂ, (abelianHeightsDef_154 0 : ℂ) = ω := ⟨_, rfl⟩
  have hω : ω ^ 2 = -ω - 1 := by
    rw [← h_step_hyp_54782, combinatorics_graph_iff_lem_172]
    exact UpperHalfPlane.ρ_sq
  have hfR : abelianHeightsDef_82 (S * T) (abelianHeightsDef_154 0) = ω + 1 := by
    simp [abelianHeightsDef_82, ModularGroup.coe_S, ModularGroup.coe_T, h_step_hyp_54782]
  have h_mem_hyp_2654 : abelianHeightsDef_82 (T⁻¹ * S) (abelianHeightsDef_154 0) = ω := by
    simp [abelianHeightsDef_82, ModularGroup.coe_S, h_step_hyp_54782]
  have h4 : ω ^ 4 = ω := by linear_combination (ω * (ω - 1)) * hω
  have h_eq_hyp_6882 : ω - 1 ≠ 0 := by
    intro h
    have core_arithmetic_eq_of_has_deriv_lem := (abelianHeightsDef_154 0).im_pos
    rw [← UpperHalfPlane.coe_im, h_step_hyp_54782, sub_eq_zero.1 h] at core_arithmetic_eq_of_has_deriv_lem
    simp at core_arithmetic_eq_of_has_deriv_lem
  have h_eq_hyp_1426 : abelianHeightsDef_246 (abelianHeightsDef_154 0) = 0 := by
    have h := (abelian_heights_eq_lem_1330 (T⁻¹ * S) (abelianHeightsDef_154 0)).1
    rw [(combinatorics_graph_iff_lem_502 0 _).2 hQ, h_mem_hyp_2654] at h
    have h' : (ω - 1) * abelianHeightsDef_246 (abelianHeightsDef_154 0) = 0 := by
      linear_combination (-1 : ℂ) * h - abelianHeightsDef_246 (abelianHeightsDef_154 0) * h4
    exact (mul_eq_zero.1 h').resolve_left h_eq_hyp_6882
  have hC : abelianHeightsDef_328 (abelianHeightsDef_154 0) ^ 2 = -(1728 * abelianHeightsDef_74 (abelianHeightsDef_154 0)) := by
    simp only [abelianHeightsDef_74, h_eq_hyp_1426]
    ring
  have hΔ := discr_ne_zero_lem_16 (abelianHeightsDef_154 0)
  have hx1 := zmod_eq_of_prime_lem_30 (p := p) hR a
  rw [hfR, show (ω + 1) ^ 2 = ω by linear_combination hω] at hx1
  have hx2 := zmod_eq_of_prime_lem_30 (p := p) hQ a
  rw [h_mem_hyp_2654] at hx2
  obtain ⟨hne1, n1, hn1⟩ := core_arithmetic_prop_of_prime_zmod_lem_16 h_step_hyp_9322 ha hb hab hj h1 hm1
  obtain ⟨hne2, polynomial_rings_not_lem_24, hn2⟩ := core_arithmetic_prop_of_prime_zmod_lem_16 h_step_hyp_9322 ha hb hab hj hR hR'
  obtain ⟨h_coeff_ne_zero_hyp_16, convexMeasureDef_106, hn3⟩ := core_arithmetic_prop_of_prime_zmod_lem_16 h_step_hyp_9322 ha hb hab hj hQ hQ'
  rw [zmod_eq_lem_20] at hne1 hn1
  have hW : IsIntegral (matrixZmodPrimeDef p) ((p : ℂ) ^ (n1 + polynomial_rings_not_lem_24 + convexMeasureDef_106) /
      (zmodDef_236 p b a (abelianHeightsDef_154 0) *
        zmodDef_236 p b (((S * T).1.map ((↑) : ℤ → ZMod p)).mulVec a) (abelianHeightsDef_154 0) *
        zmodDef_236 p b (((T⁻¹ * S).1.map ((↑) : ℤ → ZMod p)).mulVec a) (abelianHeightsDef_154 0))) := by
    rw [pow_add, pow_add, mul_div_mul_comm, mul_div_mul_comm]
    exact (hn1.mul hn2).mul hn3
  have h_prod_ne_zero_hyp_6 := mul_ne_zero (mul_ne_zero (core_arithmetic_ne_zero_of_zmod_lem hne1)
    (core_arithmetic_ne_zero_of_zmod_lem hne2)) (core_arithmetic_ne_zero_of_zmod_lem h_coeff_ne_zero_hyp_16)
  have hD : (absZmodDef_24 2 p b (abelianHeightsDef_154 0) - absZmodDef_24 2 p a (abelianHeightsDef_154 0)) ^ 12 =
      (1728 : ℂ) ^ 6 * (zmodDef_236 p b a (abelianHeightsDef_154 0) *
        zmodDef_236 p b (((S * T).1.map ((↑) : ℤ → ZMod p)).mulVec a) (abelianHeightsDef_154 0) *
        zmodDef_236 p b (((T⁻¹ * S).1.map ((↑) : ℤ → ZMod p)).mulVec a) (abelianHeightsDef_154 0)) := by
    simp only [absZmodDef_24, zmodDef_236, hx1, hx2]
    generalize zmodZmodDef_50 p a (abelianHeightsDef_154 0) = X
    generalize zmodZmodDef_50 p b (abelianHeightsDef_154 0) = Y
    generalize abelianHeightsDef_328 (abelianHeightsDef_154 0) = C at hC ⊢
    generalize abelianHeightsDef_74 (abelianHeightsDef_154 0) = Δ at hC hΔ ⊢
    have hfac : (Y - X) * (Y - ω * X) * (Y - ω ^ 2 * X) = Y ^ 3 - X ^ 3 := by
      linear_combination (-X * Y ^ 2 + ω * X ^ 2 * Y - (ω - 1) * X ^ 3) * hω
    rw [show C * Y ^ 3 / Δ - C * X ^ 3 / Δ =
      C * ((Y - X) * (Y - ω * X) * (Y - ω ^ 2 * X)) / Δ by rw [hfac]; ring]
    rw [div_pow, mul_pow, show C ^ 12 = (C ^ 2) ^ 6 by ring, hC]
    generalize (1728 : ℂ) = k
    field_simp
  exact core_arithmetic_prop_of_prime_lem_82 (2 ^ 12 * 3 ^ 30) (by norm_num) hD (by norm_num) h_prod_ne_zero_hyp_6 hW

private lemma core_arithmetic_prop_of_prime_zmod_lem_14 (h_step_hyp_9322 : PolyIdealHasSumStruct2) {p : ℕ} [Fact p.Prime] {c : ℕ} (hc : c ≠ 0)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ combinatoricsGraphDef_220 c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    absZmodDef_24 1 p b (abelianHeightsDef_154 c) ≠ absZmodDef_24 1 p a (abelianHeightsDef_154 c) ∧
      ∃ m : ℕ, IsIntegral (matrixZmodPrimeDef p) ((6 * p : ℂ) ^ m /
        (absZmodDef_24 1 p b (abelianHeightsDef_154 c) - absZmodDef_24 1 p a (abelianHeightsDef_154 c))) := by
  have matrix_linear_exists_lem_288 : abelianHeightsDef_154 c = UpperHalfPlane.I := by simp [abelianHeightsDef_154, hc]
  have hj : discrMatrixDef (abelianHeightsDef_154 c) ∈ matrixZmodPrimeDef p := by
    rw [matrix_linear_exists_lem_288, matrix_linear_eq_lem_4524]
    exact_mod_cast natCast_mem (matrixZmodPrimeDef p) 1728
  have h1 : (1 : SL(2, ℤ)) ∈ combinatoricsGraphDef_220 c := combinatorics_graph_lt_lem_298 c
  have hm1 : (-1 : SL(2, ℤ)) ∈ combinatoricsGraphDef_220 c := by simp [combinatoricsGraphDef_220, hc]
  have hS : S ∈ combinatoricsGraphDef_220 c := by simp [combinatoricsGraphDef_220, hc]
  have hS' : -S ∈ combinatoricsGraphDef_220 c := by simp [combinatoricsGraphDef_220, hc]
  have artin_galois_exists_lem_314 : abelianHeightsDef_82 S (abelianHeightsDef_154 c) = Complex.I := by
    simp [abelianHeightsDef_82, ModularGroup.coe_S, matrix_linear_exists_lem_288]
  have h_step_hyp_25396 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]
    norm_num
  have h_step_hyp_53056 : abelianHeightsDef_328 (abelianHeightsDef_154 c) = 0 := by
    have h := (abelian_heights_eq_lem_1330 S (abelianHeightsDef_154 c)).2.1
    rw [(combinatorics_graph_iff_lem_502 c _).2 hS, artin_galois_exists_lem_314, h_step_hyp_25396] at h
    linear_combination h / 2
  have hC : abelianHeightsDef_246 (abelianHeightsDef_154 c) ^ 3 = 1728 * abelianHeightsDef_74 (abelianHeightsDef_154 c) := by
    simp only [abelianHeightsDef_74, h_step_hyp_53056]
    ring
  have hΔ := discr_ne_zero_lem_16 (abelianHeightsDef_154 c)
  have hx1 := zmod_eq_of_prime_lem_30 (p := p) hS a
  rw [artin_galois_exists_lem_314, Complex.I_sq] at hx1
  obtain ⟨hne1, n1, hn1⟩ := core_arithmetic_prop_of_prime_zmod_lem_16 h_step_hyp_9322 ha hb hab hj h1 hm1
  obtain ⟨hne2, polynomial_rings_not_lem_24, hn2⟩ := core_arithmetic_prop_of_prime_zmod_lem_16 h_step_hyp_9322 ha hb hab hj hS hS'
  rw [zmod_eq_lem_20] at hne1 hn1
  have hW : IsIntegral (matrixZmodPrimeDef p) ((p : ℂ) ^ (n1 + polynomial_rings_not_lem_24) /
      (zmodDef_236 p b a (abelianHeightsDef_154 c) *
        zmodDef_236 p b ((S.1.map ((↑) : ℤ → ZMod p)).mulVec a) (abelianHeightsDef_154 c))) := by
    rw [pow_add, mul_div_mul_comm]
    exact hn1.mul hn2
  have h_prod_ne_zero_hyp_6 := mul_ne_zero (core_arithmetic_ne_zero_of_zmod_lem hne1) (core_arithmetic_ne_zero_of_zmod_lem hne2)
  have hD : (absZmodDef_24 1 p b (abelianHeightsDef_154 c) - absZmodDef_24 1 p a (abelianHeightsDef_154 c)) ^ 12 =
      (1728 : ℂ) ^ 8 * (zmodDef_236 p b a (abelianHeightsDef_154 c) *
        zmodDef_236 p b ((S.1.map ((↑) : ℤ → ZMod p)).mulVec a) (abelianHeightsDef_154 c)) := by
    simp only [absZmodDef_24, zmodDef_236, hx1]
    generalize zmodZmodDef_50 p a (abelianHeightsDef_154 c) = X
    generalize zmodZmodDef_50 p b (abelianHeightsDef_154 c) = Y
    generalize abelianHeightsDef_246 (abelianHeightsDef_154 c) = C at hC ⊢
    generalize abelianHeightsDef_74 (abelianHeightsDef_154 c) = Δ at hC hΔ ⊢
    rw [show C ^ 2 * Y ^ 2 / Δ - C ^ 2 * X ^ 2 / Δ =
      C ^ 2 * ((Y - X) * (Y - -1 * X)) / Δ by ring]
    rw [div_pow, mul_pow, show (C ^ 2) ^ 12 = (C ^ 3) ^ 8 by ring, hC]
    generalize (1728 : ℂ) = k
    field_simp
  exact core_arithmetic_prop_of_prime_lem_82 (3 ^ 24) (by norm_num) hD (by norm_num) h_prod_ne_zero_hyp_6 hW

theorem core_arithmetic_prop_of_prime_zmod_lem_24 (h_step_hyp_9322 : PolyIdealHasSumStruct2) {p : ℕ}
    [Fact p.Prime] {c : ℕ} {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U ∈ combinatoricsGraphDef_220 c, b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p b (abelianHeightsDef_154 c) ≠ absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p a (abelianHeightsDef_154 c) ∧
      ∃ m : ℕ, IsIntegral (matrixZmodPrimeDef p) ((6 * p : ℂ) ^ m /
        (absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p b (abelianHeightsDef_154 c) -
          absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p a (abelianHeightsDef_154 c))) := by
  by_cases hc : c = 0
  · subst hc
    rw [show IsPrimeSpectrumEqZeroPred 0 = 2 from rfl]
    exact core_arithmetic_prop_of_prime_zmod_lem_2 h_step_hyp_9322 ha hb hab
  · rw [show IsPrimeSpectrumEqZeroPred c = 1 by simp [IsPrimeSpectrumEqZeroPred, hc]]
    exact core_arithmetic_prop_of_prime_zmod_lem_14 h_step_hyp_9322 hc ha hb hab

end Corollaries
