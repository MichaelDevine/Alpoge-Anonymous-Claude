import Proofs.PolynomialRings.PolynomialRingsNs1440AbelianHeightsMvpoly

namespace Arithmetic2.V.SharpForm.PolynomialRingsNs1440
open AbcStatement (tower)

private theorem abs_le_lem_304 (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

private theorem matrix_linear_le_lem_1738 {N : ℕ+} {n S W : ℕ} (hN : (N : ℕ) ≤ 2 ^ n) (hS : S ≤ W) :
    (IsLogPrimeEqPred N S : ℕ) ≤ 2 ^ (W * (n + W * 2 ^ W)) := by
  have h1 : (2 ^ S).factorial ≤ 2 ^ (W * 2 ^ W) :=
    calc (2 ^ S).factorial ≤ (2 ^ S) ^ 2 ^ S := Nat.factorial_le_pow _
      _ = 2 ^ (S * 2 ^ S) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul hS (Nat.pow_le_pow_right two_pos hS))
  have h2 : (IsLogPrimeEqPred N S : ℕ) = (N * (2 ^ S).factorial) ^ S := by
    rw [IsLogPrimeEqPred, PNat.pow_coe, PNat.mul_coe]
    rfl
  rw [h2, mul_comm W, pow_mul, pow_add]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul hN h1) _).trans (Nat.pow_le_pow_right (by positivity) hS)

private theorem log_le_lem_222 {x n : ℕ} (hx : 0 < x) (h : x ≤ 2 ^ n) : Real.log x ≤ n := by
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  calc Real.log x ≤ Real.log (2 ^ n) := Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)
    _ = n * Real.log 2 := Real.log_pow _ _
    _ ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) h2

private theorem log_le_lem_1556 {n S S' W y : ℕ} (hn : n ≤ W) (hS : S ≤ W) (hS' : S' ≤ W) (hW : 1 ≤ W) (hy : 4 * W + 4 ≤ y) :
    2 * Real.log ((IsLogPrimeEqPred 1 S ^ n * IsLogPrimeEqPred (IsLogPrimeEqPred 1 S) S' : ℕ+) : ℕ) + (1 + 2 * Real.log (IsLogPrimeEqPred (IsLogPrimeEqPred 1 S) S : ℕ)) ≤
      (2 ^ y : ℕ) := by
  have h1 := matrix_linear_le_lem_1738 (N := 1) (n := 0) le_rfl hS
  have h2 := matrix_linear_le_lem_1738 h1 hS
  have h3 := matrix_linear_le_lem_1738 h1 hS'
  generalize IsLogPrimeEqPred (IsLogPrimeEqPred 1 S) S' = N₃ at h3
  generalize IsLogPrimeEqPred (IsLogPrimeEqPred 1 S) S = N₂ at h2
  generalize IsLogPrimeEqPred 1 S = N₁ at h1
  have core_arithmetic_eq_lem_15176 := abs_le_lem_304 W
  have hy' : (2 ^ W) ^ 4 * 16 ≤ 2 ^ y := by
    rw [← pow_mul, show 16 = 2 ^ 4 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  generalize 2 ^ W = v at h1 h2 h3 core_arithmetic_eq_lem_15176 hy'
  have hv1 : 1 ≤ v := hW.trans core_arithmetic_eq_lem_15176
  have e1 : W * (0 + W * v) ≤ v ^ 3 := by
    calc W * (0 + W * v) ≤ v * (0 + v * v) := by gcongr
      _ = v ^ 3 := by ring
  have e2 : W * (W * (0 + W * v) + W * v) ≤ 2 * v ^ 4 := by
    calc _ ≤ v * (v ^ 3 + v * v) := by gcongr
      _ = v ^ 4 + v ^ 3 := by ring
      _ ≤ _ := by have := Nat.pow_le_pow_right hv1 (show 3 ≤ 4 by norm_num); omega
  have h4 : ((N₁ ^ n * N₃ : ℕ+) : ℕ) ≤ 2 ^ (3 * v ^ 4) := by
    rw [PNat.mul_coe, PNat.pow_coe, show 3 * v ^ 4 = v ^ 3 * v + 2 * v ^ 4 by ring, pow_add, pow_mul]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (h1.trans (Nat.pow_le_pow_right two_pos e1)) _).trans
      (Nat.pow_le_pow_right (by positivity) (hn.trans core_arithmetic_eq_lem_15176))) (h3.trans (Nat.pow_le_pow_right two_pos e2))
  have l1 := log_le_lem_222 (N₁ ^ n * N₃).pos h4
  have sqrtNormIntegralDef := log_le_lem_222 N₂.pos (h2.trans (Nat.pow_le_pow_right two_pos e2))
  have core_arithmetic_le_lem_1308 : 2 * (3 * v ^ 4) + (1 + 2 * (2 * v ^ 4)) ≤ 2 ^ y := by
    have := Nat.one_le_pow 4 v hv1
    omega
  generalize 3 * v ^ 4 = p at l1 core_arithmetic_le_lem_1308
  generalize 2 * v ^ 4 = p' at sqrtNormIntegralDef core_arithmetic_le_lem_1308
  generalize 2 ^ y = Y at core_arithmetic_le_lem_1308
  have core_arithmetic_le_lem_2090 : (2 * p + (1 + 2 * p') : ℝ) ≤ Y := by exact_mod_cast core_arithmetic_le_lem_1308
  linarith

private theorem core_arithmetic_le_lem_5502 (g : ℕ) : 4 * sumDef_256 (g + 1) 4 ≤ sumDef_256 g 5 := by
  have : sumDef_256 (g + 1) 4 ≤ (2 * (1000 * (g + 1))) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  rw [mul_pow] at this
  rw [polynomial_rings_le_lem_880 g 4, sumDef_256, sumDef_256] at *
  nlinarith [Nat.zero_le ((1000 * (g + 1)) ^ 4 * g)]

private theorem discr_log_abs_le_lem_54 {g a : ℕ} (ha : a = g + 1 + ((g + 2) ^ (2 * g + 3)) ^ g) : 4 * sumDef_256 a 5 ≤ 2 ^ sumDef_256 g 3 := by
  have h1 : ((g + 2) ^ (2 * g + 3)) ^ g ≤ 2 ^ ((g + 2) * (2 * g + 3) * g) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (abs_le_lem_304 _) _) _
  have h2 : 1000 * (a + 1) ≤ 2 ^ ((g + 2) * (2 * g + 3) * g + (g + 2) + 11) := by
    have mvpoly_poly_eq_lem_1986 := abs_le_lem_304 (g + 2)
    have polynomial_rings_eq_lem_4406 : 1 ≤ 2 ^ ((g + 2) * (2 * g + 3) * g) := Nat.one_le_two_pow
    rw [pow_add, pow_add, ha]
    generalize ((g + 2) ^ (2 * g + 3)) ^ g = M at h1
    generalize 2 ^ ((g + 2) * (2 * g + 3) * g) = u at h1 polynomial_rings_eq_lem_4406
    generalize 2 ^ (g + 2) = v at mvpoly_poly_eq_lem_1986
    nlinarith [Nat.mul_le_mul polynomial_rings_eq_lem_4406 mvpoly_poly_eq_lem_1986, Nat.mul_le_mul h1 (show 1 ≤ v by omega)]
  have h3 : 2 + ((g + 2) * (2 * g + 3) * g + (g + 2) + 11) * 5 ≤ sumDef_256 g 3 := by
    rw [sumDef_256, mul_pow]
    nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos h3)
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 5)

private theorem matrix_linear_prop_of_poly_inj_lem {g q s c : ℕ} (h : q + s ≤ g) (hc : (g + 2) * (2 * g + 5) ≤ c) :
    (q + 1) * (s + s + size c * (g + 2) ^ (2 * g + 3)) ≤ size (c + 2) := by
  have h1 : (g + 2) ^ (2 * g + 5) ≤ size c :=
    (Nat.pow_le_pow_left (abs_le_lem_304 _) _).trans ((pow_mul _ _ _).ge.trans
      (Nat.pow_le_pow_right two_pos (hc.trans (abs_le_lem_304 c))))
  have h2 : size (c + 2) = size c ^ 4 := by rw [size, size, ← pow_mul, pow_add, show 2 ^ 2 = 4 by norm_num]
  have h3 : (g + 2) ^ (2 * g + 3) ≤ size c := (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
  have h4 : (g + 2) ^ 2 ≤ size c := (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
  rw [h2]
  generalize (g + 2) ^ (2 * g + 3) = M at h3
  generalize size c = S at h3 h4
  have h5 : 2 * (g + 2) ≤ S := by nlinarith
  calc (q + 1) * (s + s + S * M) ≤ S * (S + S * S) := Nat.mul_le_mul (by omega) (by gcongr; omega)
    _ = S ^ 2 * (1 + S) := by ring
    _ ≤ S ^ 2 * S ^ 2 := Nat.mul_le_mul le_rfl (by nlinarith)
    _ = S ^ 4 := by ring

theorem core_arithmetic_exists_lem_1372 {g j x : ℕ} (hx : j + 1 ≤ (g + 1) * 2 ^ x) :
    ∃ a L N, CoreArithmeticNs2644 g j (2 ^ sumDef_256 g 5 + x) (tower 3 (sumDef_256 g 3)) (tower 4 (sumDef_256 g 4)) a L N := by
  obtain ⟨a, ha⟩ : ∃ a, a = g + 1 + ((g + 2) ^ (2 * g + 3)) ^ g := ⟨_, rfl⟩
  have hga : g + 1 ≤ a := ha ▸ Nat.le_add_right _ _
  have hl := discr_log_abs_le_lem_54 ha
  have c1 := core_arithmetic_le_lem_5502 g
  have c2 := matrix_linear_le_lem_454 (a := a) (show 0 < 5 by norm_num)
  have matrix_linear_eq_lem_12938 : sumDef_256 (g + 1) 5 ≤ sumDef_256 a 5 := polynomial_rings_le_lem_1804 5 hga
  have combinatoricsGraphDef_634 : sumDef_256 (g + 1) 4 ≤ sumDef_256 (g + 1) 5 := abelian_heights_le_lem_308 _ (by norm_num)
  have combinatoricsGraphDef_290 : sumDef_256 (g + 1) 3 ≤ sumDef_256 (g + 1) 4 := abelian_heights_le_lem_308 _ (by norm_num)
  have polynomial_rings_prop_lem_1164 : sumDef_256 (g + 1) 2 ≤ sumDef_256 (g + 1) 3 := abelian_heights_le_lem_308 _ (by norm_num)
  have matrix_linear_prop_lem_1382 := matrix_linear_le_lem_454 (a := g + 1) (show 0 < 2 by norm_num)
  have matrix_linear_prop_lem_1058 : sumDef_256 a 3 ≤ sumDef_256 a 5 := abelian_heights_le_lem_308 _ (by norm_num)
  have matrix_linear_eq_lem_12148 : sumDef_256 g 2 ≤ sumDef_256 (g + 1) 2 := polynomial_rings_le_lem_1804 2 (Nat.le_succ g)
  have matrix_linear_le_lem_1420 : 2 * sumDef_256 g 3 ≤ sumDef_256 g 4 := mvpoly_poly_le_lem_146 g 3
  have core_arithmetic_eq_lem_17624 := matrix_linear_le_lem_454 (a := g) (show 0 < 3 by norm_num)
  have h_le_hyp_14082 : (g + 2) * (2 * g + 5) ≤ sumDef_256 g 2 := by
    rw [sumDef_256, mul_pow]
    nlinarith [Nat.zero_le (g ^ 2)]
  have matrix_linear_le_lem_2088 : ∀ c, tower 3 c = size (2 ^ c) := fun _ => rfl
  have matrix_linear_lt_lem_352 : ∀ c, tower 4 c = 2 ^ size (2 ^ c) := fun _ => rfl
  have hβ : size (sumDef_256 g 5) ≤ 2 ^ (2 ^ sumDef_256 g 5 + x) := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have hsq : ∀ c, size (c + 1) = size c * size c := fun c => by rw [size, size, ← pow_add, pow_succ, mul_two]
  have complex_analytic_lt_lem_12 : 2 ^ sumDef_256 g 3 + 1 ≤ 2 ^ sumDef_256 g 4 := Nat.pow_lt_pow_right one_lt_two (show sumDef_256 g 3 < sumDef_256 g 4 by omega)
  rw [matrix_linear_le_lem_2088, matrix_linear_lt_lem_352]
  generalize 2 ^ sumDef_256 g 3 = p at hl complex_analytic_lt_lem_12
  generalize 2 ^ sumDef_256 g 4 = p' at complex_analytic_lt_lem_12
  refine ⟨a, _, _, rfl, hga, rfl, polynomial_rings_le_lem_1326 (by omega), fun q s h => ?_, ?_, fun s n y hs hn hy => ?_, ?_, fun n hn => ?_⟩
  · exact (matrix_linear_prop_of_poly_inj_lem h h_le_hyp_14082).trans ((polynomial_rings_le_lem_1326 (by omega)).trans hβ)
  · exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_add_right _ _)
  · have hM : g + 2 ≤ (g + 2) ^ (2 * g + 3) := Nat.le_self_pow (by omega) _
    generalize (g + 2) ^ (2 * g + 3) = M at ha hy hM
    have mvpoly_poly_eq_lem_1986 := (Nat.pow_le_pow_left hy n).trans (Nat.pow_le_pow_right (by omega) hn)
    have polynomial_rings_eq_lem_4406 := (Nat.pow_le_pow_left (show s ≤ M by omega) n).trans (Nat.pow_le_pow_right (by omega) hn)
    omega
  · have mvpoly_poly_eq_lem_1986 : g + 1 ≤ size (g + 1 + sumDef_256 (g + 1) 3) := (Nat.le_add_right _ _).trans (abelian_heights_le_lem_18 _)
    have polynomial_rings_eq_lem_4406 : size (g + 1 + sumDef_256 (g + 1) 3 + 1) ≤ size (sumDef_256 g 5) := polynomial_rings_le_lem_1326 (by omega)
    rw [hsq] at polynomial_rings_eq_lem_4406
    rw [pow_add]
    change _ ≤ size (sumDef_256 g 5) * 2 ^ x
    generalize size (g + 1 + sumDef_256 (g + 1) 3) = S at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    calc (j + 1) * S ≤ S * 2 ^ x * S := Nat.mul_le_mul_right _ (hx.trans (Nat.mul_le_mul_right _ mvpoly_poly_eq_lem_1986))
      _ = S * S * 2 ^ x := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ polynomial_rings_eq_lem_4406
  · have mvpoly_poly_eq_lem_1986 := abelian_heights_le_lem_18 p
    have polynomial_rings_eq_lem_4406 : size (p + 1) ≤ size p' := polynomial_rings_le_lem_1326 complex_analytic_lt_lem_12
    rw [hsq] at polynomial_rings_eq_lem_4406
    exact log_le_lem_1556 (W := size p) (by omega) (polynomial_rings_le_lem_1326 (by omega)) (polynomial_rings_le_lem_1326 (by omega)) (by omega)
      (by nlinarith [show 5 ≤ size p by omega])

end Arithmetic2.V.SharpForm.PolynomialRingsNs1440
