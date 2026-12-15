import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

noncomputable section

namespace Arithmetic2.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

namespace CoreArithmeticNs3720

theorem core_arithmetic_eq_lem_6258 {R : Type} [CommRing R] (a b c d : R) :
    abelianHeightsDef_30 ![a, b, c, d] = sum_eq_lem_856 ((a - b) ^ 2 - 4 * (c * d)) (a * b) (c * d) := rfl

theorem abelian_heights_eq_lem_1788 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    abelianHeightsDef_30 (c • u) = c ^ 8 * abelianHeightsDef_30 u := by
  simp only [abelianHeightsDef_30, sum_eq_lem_856, Pi.smul_apply, smul_eq_mul]
  ring

theorem core_arithmetic_eq_lem_6746 {R : Type} [CommRing R] (x y : R) :
    matrix_linear_eq_of_matrix_lem_4 (x, y) = ![(x ^ 2 + 3 - 2 * y) ^ 2, (x ^ 2 + 3 + 2 * y) ^ 2, -2 * (x + 1) ^ 4, -32] := rfl

theorem sum_eq_lem_1166 {R : Type} [CommRing R] (c a b d e : R) :
    c • ![a, b, d, e] = ![c * a, c * b, c * d, c * e] := by
  funext j
  fin_cases j <;> rfl

theorem complex_analytic_eq_lem_190 {R : Type} {a b c d a' b' c' d' : R} (h0 : a = a') (h1 : b = b') (h2 : c = c')
    (h3 : d = d') : ![a, b, c, d] = ![a', b', c', d'] := by
  rw [h0, h1, h2, h3]

def coreArithmeticDef_1078 {R : Type} [CommRing R] (X : R) : R :=
  2 * X ^ 8 - 224 * X ^ 6 + 2240 * X ^ 4 - 3584 * X ^ 2 + 512

theorem sum_eq_lem_20 {R : Type} [CommRing R] (X p : R) :
    sum_eq_lem_856 (4 * ((X ^ 4 - 16) ^ 2 - p)) p (64 * X ^ 4) =
      256 * (p - (X - 2) ^ 8) * (p - (X + 2) ^ 8) * (p ^ 2 - p * coreArithmeticDef_1078 X + (X ^ 2 + 4) ^ 8) := by
  unfold sum_eq_lem_856 coreArithmeticDef_1078
  ring

theorem core_arithmetic_eq_lem_13822 {R : Type} [CommRing R] (X p i : R) (hi : i ^ 2 = -1) :
    (p - (i * X - 2) ^ 8) * (p - (i * X + 2) ^ 8) = p ^ 2 - p * coreArithmeticDef_1078 X + (X ^ 2 + 4) ^ 8 := by
  unfold coreArithmeticDef_1078
  linear_combination (X ^ 16 * i ^ 14 - X ^ 16 - 32 * X ^ 14 - 448 * X ^ 12 - 3584 * X ^ 10
    + 2 * X ^ 8 * p - 17920 * X ^ 8 - 224 * X ^ 6 * p - 57344 * X ^ 6 + 2240 * X ^ 4 * p
    - 114688 * X ^ 4 - 3584 * X ^ 2 * p - 131072 * X ^ 2 + i ^ 12 * (-X ^ 16 - 32 * X ^ 14)
    + i ^ 10 * (X ^ 16 + 32 * X ^ 14 + 448 * X ^ 12)
    + i ^ 8 * (-X ^ 16 - 32 * X ^ 14 - 448 * X ^ 12 - 3584 * X ^ 10)
    + i ^ 6 * (X ^ 16 + 32 * X ^ 14 + 448 * X ^ 12 + 3584 * X ^ 10 - 2 * X ^ 8 * p
      + 17920 * X ^ 8)
    + i ^ 4 * (-X ^ 16 - 32 * X ^ 14 - 448 * X ^ 12 - 3584 * X ^ 10 + 2 * X ^ 8 * p
      - 17920 * X ^ 8 - 224 * X ^ 6 * p - 57344 * X ^ 6)
    + i ^ 2 * (X ^ 16 + 32 * X ^ 14 + 448 * X ^ 12 + 3584 * X ^ 10 - 2 * X ^ 8 * p
      + 17920 * X ^ 8 + 224 * X ^ 6 * p + 57344 * X ^ 6 - 2240 * X ^ 4 * p
      + 114688 * X ^ 4)) * hi

theorem InjMvpolyPolyStruct {K : Type} [Field K] [CharZero K] (m p t X i : K) (h : sum_eq_lem_856 m p t = 0)
    (hm : m = 4 * ((X ^ 4 - 16) ^ 2 - p)) (ht : t = 64 * X ^ 4) (hi : i ^ 2 = -1) :
    ∃ W : K, W ^ 4 = X ^ 4 ∧ p = (W - 2) ^ 8 := by
  subst hm ht
  rw [sum_eq_lem_20, ← core_arithmetic_eq_lem_13822 X p i hi] at h
  have h_mem_hyp_3970 : (256 : K) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, h_mem_hyp_3970, false_or] at h
  rcases h with (h | h) | h | h
  · exact ⟨X, rfl, h⟩
  · exact ⟨-X, by ring, by rw [h]; ring⟩
  · exact ⟨i * X, by linear_combination X ^ 4 * (i ^ 2 - 1) * hi, h⟩
  · exact ⟨-(i * X), by linear_combination X ^ 4 * (i ^ 2 - 1) * hi, by rw [h]; ring⟩

theorem polynomial_rings_prop_of_has_deriv_lem {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 4 → K)
    (hs : ∑ i, v i = 0) (h3 : v 3 = -32) (ho : abelianHeightsDef_30 v = 0) : ∃ P ∈ polynomial_rings_eq_lem_5214 K, v = matrix_linear_eq_of_matrix_lem_4 P := by
  obtain ⟨X, hX⟩ := IsAlgClosed.exists_pow_nat_eq (-v 2 / 2) (by norm_num : 0 < 4)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 2)
  rw [Fin.sum_univ_four] at hs
  have h2 : v 2 = -2 * X ^ 4 := by rw [hX]; ring
  have h1 : v 1 = 32 + 2 * X ^ 4 - v 0 := by linear_combination hs - h2 - h3
  have core_arithmetic_eq_lem_15176 : v = ![v 0, 32 + 2 * X ^ 4 - v 0, -2 * X ^ 4, -32] := by
    rw [← h1, ← h2, ← h3]
    funext j
    fin_cases j <;> rfl
  rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_6258] at ho
  obtain ⟨W, hW, hp⟩ := InjMvpolyPolyStruct _ _ _ X i ho (by ring) (by ring) hi
  obtain ⟨x, rfl⟩ : ∃ x, W = x + 1 := ⟨W - 1, by ring⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + x + 2) (by norm_num : 0 < 2)
  have hsum : (x ^ 2 + 3 - 2 * y) ^ 2 + (x ^ 2 + 3 + 2 * y) ^ 2 = 32 + 2 * X ^ 4 := by
    rw [← hW]
    linear_combination 8 * hy
  have mvpoly_poly_tot_deg_le_lem_206 : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 = (x + 1 - 2) ^ 8 := by
    linear_combination (-4 * ((x ^ 2 + 3) ^ 2 - 4 * y ^ 2 + (x - 1) ^ 4)) * hy
  have hq : (v 0 - (x ^ 2 + 3 - 2 * y) ^ 2) * (v 0 - (x ^ 2 + 3 + 2 * y) ^ 2) = 0 := by
    linear_combination (-v 0) * hsum + mvpoly_poly_tot_deg_le_lem_206 - hp
  rw [core_arithmetic_eq_lem_15176]
  rcases mul_eq_zero.1 hq with h | h
  · refine ⟨(x, y), hy, ?_⟩
    rw [core_arithmetic_eq_lem_6746]
    exact complex_analytic_eq_lem_190 (by linear_combination h) (by linear_combination -hsum - h) (by rw [← hW]) rfl
  · refine ⟨(x, -y), by show (-y) ^ 2 = x ^ 3 + x + 2; rw [neg_sq]; exact hy, ?_⟩
    rw [core_arithmetic_eq_lem_6746]
    exact complex_analytic_eq_lem_190 (by linear_combination h) (by linear_combination -hsum - h) (by rw [← hW]) rfl

end CoreArithmeticNs3720

theorem CoreArithmeticNs3720 : CoreArithmeticEvalNs := by
  intro K _ _ _ u
  constructor
  · rintro ⟨hs, ho⟩
    by_cases h3 : u 3 = 0
    · have core_arithmetic_eq_lem_15176 : u = ![u 0, u 1, u 2, 0] := by
        rw [← h3]
        funext j
        fin_cases j <;> rfl
      rw [Fin.sum_univ_four, h3] at hs
      rw [core_arithmetic_eq_lem_15176, CoreArithmeticNs3720.core_arithmetic_eq_lem_6258] at ho
      have h_dvd_hyp_98 : (u 0 - u 1) ^ 8 = 0 := by rw [← ho]; unfold sum_eq_lem_856; ring
      have matrix_linear_le_lem_662 : u 0 - u 1 = 0 := pow_eq_zero_iff (by norm_num) |>.1 h_dvd_hyp_98
      refine ⟨u 0, Or.inl ?_⟩
      conv_lhs => rw [core_arithmetic_eq_lem_15176]
      rw [CoreArithmeticNs3720.sum_eq_lem_1166]
      exact CoreArithmeticNs3720.complex_analytic_eq_lem_190 (by ring) (by linear_combination -matrix_linear_le_lem_662)
        (by linear_combination hs + matrix_linear_le_lem_662) (by ring)
    · obtain ⟨c, h_step_hyp_13634⟩ : ∃ c : K, c = -u 3 / 32 := ⟨_, rfl⟩
      have hc : c ≠ 0 := by
        intro h
        rw [h_step_hyp_13634] at h
        apply h3
        linear_combination -32 * h
      have h_log_le_hyp_782 : (c⁻¹ • u) 3 = -32 := by
        show c⁻¹ * u 3 = -32
        rw [inv_mul_eq_iff_eq_mul₀ hc, h_step_hyp_13634]
        ring
      have hvs : ∑ i, (c⁻¹ • u) i = 0 := by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs, mul_zero]
      have hvo : abelianHeightsDef_30 (c⁻¹ • u) = 0 := by rw [CoreArithmeticNs3720.abelian_heights_eq_lem_1788, ho, mul_zero]
      obtain ⟨P, hP, mvpolyPolyMatrixDef_154⟩ := CoreArithmeticNs3720.polynomial_rings_prop_of_has_deriv_lem _ hvs h_log_le_hyp_782 hvo
      refine ⟨c, Or.inr ⟨P, hP, ?_⟩⟩
      rw [← mvpolyPolyMatrixDef_154, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rintro ⟨c, h | ⟨⟨x, y⟩, hP, h⟩⟩ <;> subst h
    · constructor
      · rw [Fin.sum_univ_four]
        show c * 1 + c * 1 + c * (-2) + c * 0 = 0
        ring
      · rw [CoreArithmeticNs3720.abelian_heights_eq_lem_1788, CoreArithmeticNs3720.core_arithmetic_eq_lem_6258]
        unfold sum_eq_lem_856
        ring
    · have hy : y ^ 2 = x ^ 3 + x + 2 := hP
      constructor
      · rw [Fin.sum_univ_four, CoreArithmeticNs3720.core_arithmetic_eq_lem_6746]
        show c * (x ^ 2 + 3 - 2 * y) ^ 2 + c * (x ^ 2 + 3 + 2 * y) ^ 2 + c * (-2 * (x + 1) ^ 4)
          + c * (-32) = 0
        linear_combination (8 * c) * hy
      · rw [CoreArithmeticNs3720.abelian_heights_eq_lem_1788, CoreArithmeticNs3720.core_arithmetic_eq_lem_6746, CoreArithmeticNs3720.core_arithmetic_eq_lem_6258]
        have hz : sum_eq_lem_856 (4 * (((x + 1) ^ 4 - 16) ^ 2 - (x + 1 - 2) ^ 8)) ((x + 1 - 2) ^ 8)
            (64 * (x + 1) ^ 4) = 0 := by
          rw [CoreArithmeticNs3720.sum_eq_lem_20]
          simp only [sub_self, mul_zero, zero_mul]
        have hm : ((x ^ 2 + 3 - 2 * y) ^ 2 - (x ^ 2 + 3 + 2 * y) ^ 2) ^ 2 -
            4 * (-2 * (x + 1) ^ 4 * -32) = 4 * (((x + 1) ^ 4 - 16) ^ 2 - (x + 1 - 2) ^ 8) := by
          linear_combination 64 * (x ^ 2 + 3) ^ 2 * hy
        have hp : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 = (x + 1 - 2) ^ 8 := by
          linear_combination (-4 * ((x ^ 2 + 3) ^ 2 - 4 * y ^ 2 + (x - 1) ^ 4)) * hy
        have ht : -2 * (x + 1) ^ 4 * -32 = 64 * (x + 1) ^ 4 := by ring
        rw [hm, hp, ht, hz, mul_zero]

end Arithmetic2.PlaneOctic
