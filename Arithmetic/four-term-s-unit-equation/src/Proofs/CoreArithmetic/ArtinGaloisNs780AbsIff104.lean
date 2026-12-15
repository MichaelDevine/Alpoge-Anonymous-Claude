import Proofs.CoreArithmetic.ArtinGaloisNs780PolynomialRingsNs712

namespace Arithmetic2.ArtinGaloisNs780
open Arithmetic2.CoreArithmeticNs2070

namespace PolynomialRingsNs712
variable {κ : Type} [Field κ] {G : PolynomialRingsNs712 κ} {t S x : κ} {k : ℕ}

theorem abs_iff_lem_104 (a : Γ) : max 1 (a ^ 2) = max 1 a ^ 2 := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, max_eq_left (pow_le_one' h 2), one_pow]
  · rw [max_eq_right h, max_eq_right (one_le_pow_of_one_le' h 2)]

theorem core_arithmetic_iff_lem_588 (hS : S ^ 2 = t) : G.H t k x ↔ G.H S (2 * k) x := by
  have e : ∀ d, max 1 (G.v d t) ^ k = max 1 (G.v d S) ^ (2 * k) := fun d => by
    rw [← hS, map_pow, abs_iff_lem_104, pow_mul]
  exact ⟨fun h d => by rw [← e d]; exact h d, fun h d => by rw [e d]; exact h d⟩

theorem core_arithmetic_exists_lem_852 (ht : t ∉ G.C) (hS : S ^ 2 = t) : S ∉ G.C := fun h => ht (by rw [← hS]; exact G.C.pow_mem h 2)

theorem core_arithmetic_exists_lem_1346 (ht : t ∉ G.C) (hS : S ^ 2 = t) {g α β : κ} (hα : G.H t 1 α) (hβ : G.H t 1 β)
    (e : g ^ 2 = t ^ 3 * α + β) :
    ∃ ν ν', G.H S 1 ν ∧ G.H S 1 ν' ∧ α = ν ^ 2 ∧ β = ν' ^ 2 ∧ g = S ^ 3 * ν + ν' :=
  split (core_arithmetic_exists_lem_852 ht hS) ((core_arithmetic_iff_lem_588 hS).1 hα) ((core_arithmetic_iff_lem_588 hS).1 hβ) (by rw [e, ← hS]; ring)

theorem coeffDegDef (ht : t ∉ G.C) (hS : S ^ 2 = t) {q m y y' : κ} (hq : G.H t 2 q) (hm : m ∈ G.C)
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : (q + m * t) ^ 4 * t = t ^ 7 * y + y') :
    ∃ ν ν', G.H S 1 ν ∧ G.H S 1 ν' ∧ q = m * t + S ^ 3 * ν + ν' := by
  have hg : G.H t 2 (q + m * t) := (hq.add ((H.mvpoly_poly_eq_lem_10 hm).mul H.coeff_abs_eq_zero_lem)).mono (by norm_num)
  obtain ⟨α, β, hα, hβ, -, -, e1⟩ := sqrtNormIntegralDef ht hg hy hy' e
  obtain ⟨ν, ν', h1, h2, -, -, e2⟩ := core_arithmetic_exists_lem_1346 ht hS hα hβ e1
  exact ⟨ν, ν', h1, h2, by linear_combination e2 - m * t * G.two⟩

theorem core_arithmetic_exists_lem_630 (hS : S ^ 2 = t) {q₁ q₂ m1 log_sum_prod_exists_lem a1 mvpoly_poly_eq_lem_1986 a2 polynomial_rings_eq_lem_4406 CoreArithmeticNs578 Y IsCombinatoricsGraphExistsPred : κ} (h1 : G.H S 1 a1) (h_eq_hyp_8490 : G.H S 1 mvpoly_poly_eq_lem_1986)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 polynomial_rings_eq_lem_4406) (c1 : m1 ∈ G.C) (c2 : log_sum_prod_exists_lem ∈ G.C) (cont_deriv_norm_eq_lem_4 : CoreArithmeticNs578 ∈ G.C)
    (hY : G.H t 3 Y) (hY' : G.H t 3 IsCombinatoricsGraphExistsPred)
    (e1 : q₁ = m1 * S ^ 2 + S ^ 3 * a1 + mvpoly_poly_eq_lem_1986) (e2 : q₂ = log_sum_prod_exists_lem * S ^ 2 + S ^ 3 * a2 + polynomial_rings_eq_lem_4406)
    (e : t * (CoreArithmeticNs578 * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + IsCombinatoricsGraphExistsPred) :
    ∃ n1 ∈ G.C, ∃ polynomial_rings_not_lem_24 ∈ G.C, CoreArithmeticNs578 * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + mvpoly_poly_eq_lem_1986 + log_sum_prod_exists_lem * S ^ 6 + S ^ 7 * a2 + S ^ 4 * polynomial_rings_eq_lem_4406 +
      S ^ 4 * mvpoly_poly_eq_lem_1986 ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + polynomial_rings_not_lem_24 := by
  have mvpolyPolyDef_312 : G.H S 6 Y := (core_arithmetic_iff_lem_588 hS).1 hY
  have h_step_hyp_53038 : G.H S 6 IsCombinatoricsGraphExistsPred := (core_arithmetic_iff_lem_588 hS).1 hY'
  subst hS e1 e2
  obtain ⟨P, hP⟩ : ∃ P, P = CoreArithmeticNs578 * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + mvpoly_poly_eq_lem_1986 + log_sum_prod_exists_lem * S ^ 6 + S ^ 7 * a2 + S ^ 4 * polynomial_rings_eq_lem_4406 +
      S ^ 4 * mvpoly_poly_eq_lem_1986 ^ 2 + S ^ 2 * a2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Y + m1 ^ 2 + S ^ 2 * a1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = IsCombinatoricsGraphExistsPred + log_sum_prod_exists_lem ^ 2 * S ^ 6 + S ^ 2 * polynomial_rings_eq_lem_4406 ^ 2 := ⟨_, rfl⟩
  have IsAbelianHeightsLePred110 : G.H S 8 P := by rw [hP]; hh
  have h_step_hyp_25160 : G.H S 6 U := by rw [hU]; hh
  have h_step_hyp_49058 : G.H S 6 V := by rw [hV]; hh
  have key : S ^ 14 * U = S ^ 6 * P + V := by
    rw [hU, hV, hP]
    linear_combination -e + (S ^ 16 * a1 ^ 2 + S ^ 15 * a1 * m1 + S ^ 14 * m1 ^ 2 + S ^ 13 * a1 * mvpoly_poly_eq_lem_1986 + S ^ 12 * mvpoly_poly_eq_lem_1986 * m1 + S ^ 7 * a2 * log_sum_prod_exists_lem + S ^ 5 * a2 * polynomial_rings_eq_lem_4406 + S ^ 4 * polynomial_rings_eq_lem_4406 * log_sum_prod_exists_lem - IsCombinatoricsGraphExistsPred) * G.two
  have hn1 : U ∈ G.C := (witt_subspace_prop_lem_2 (n := 14) (j := 0) (core_arithmetic_eq_lem_3956 14) h_step_hyp_25160 (by hh) key.symm).toC
  have coreArithmeticDef_2818 : V = S ^ 6 * (P + S ^ 8 * U) := by linear_combination -key - S ^ 6 * P * G.two
  have matrixDetDef_12 : G.H S 8 (P + S ^ 8 * U) := (IsAbelianHeightsLePred110.add ((H.coeff_abs_eq_zero_lem.pow 8).mul (H.mvpoly_poly_eq_lem_10 hn1))).mono (by norm_num)
  have hn2 : P + S ^ 8 * U ∈ G.C := (witt_subspace_prop_lem_2 (n := 6) (j := 0) (core_arithmetic_eq_lem_3956 6) matrixDetDef_12 h_step_hyp_49058 coreArithmeticDef_2818).toC
  exact ⟨U, hn1, P + S ^ 8 * U, hn2, by rw [← hP]; linear_combination -(U * S ^ 8) * G.two⟩

theorem coreArithmeticDef_992 (ht : S ∉ G.C) {m1 log_sum_prod_exists_lem a1 mvpoly_poly_eq_lem_1986 a2 polynomial_rings_eq_lem_4406 CoreArithmeticNs578 n1 polynomial_rings_not_lem_24 : κ} (h1 : G.H S 1 a1) (h_eq_hyp_8490 : G.H S 1 mvpoly_poly_eq_lem_1986)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 polynomial_rings_eq_lem_4406) (c1 : m1 ∈ G.C) (c2 : log_sum_prod_exists_lem ∈ G.C) (cont_deriv_norm_eq_lem_4 : CoreArithmeticNs578 ∈ G.C)
    (d1 : n1 ∈ G.C) (d2 : polynomial_rings_not_lem_24 ∈ G.C)
    (e : CoreArithmeticNs578 * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + mvpoly_poly_eq_lem_1986 + log_sum_prod_exists_lem * S ^ 6 + S ^ 7 * a2 + S ^ 4 * polynomial_rings_eq_lem_4406 +
      S ^ 4 * mvpoly_poly_eq_lem_1986 ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + polynomial_rings_not_lem_24) :
    mvpoly_poly_eq_lem_1986 = polynomial_rings_not_lem_24 ∧ a2 = n1 * S ∧ m1 = 0 ∧ log_sum_prod_exists_lem = 0 ∧ ∃ j ∈ G.C, a1 = j * S ∧ polynomial_rings_eq_lem_4406 = j + CoreArithmeticNs578 + n1 ^ 2 + polynomial_rings_not_lem_24 ^ 2 := by
  have two := G.two
  obtain ⟨R, hR⟩ : ∃ R, R = CoreArithmeticNs578 * S ^ 2 + m1 + S * a1 + log_sum_prod_exists_lem * S ^ 4 + S ^ 5 * a2 + S ^ 2 * polynomial_rings_eq_lem_4406 + S ^ 2 * mvpoly_poly_eq_lem_1986 ^ 2 +
      a2 ^ 2 + n1 * S ^ 6 := ⟨_, rfl⟩
  have matrixDef_32 : G.H S 6 R := by rw [hR]; hh
  have coreArithmeticDef_1016 : mvpoly_poly_eq_lem_1986 + polynomial_rings_not_lem_24 = S ^ 2 * R := by rw [hR]; linear_combination -e + (mvpoly_poly_eq_lem_1986 - n1 * S ^ 8) * two
  have gb : G.H S 1 (mvpoly_poly_eq_lem_1986 + polynomial_rings_not_lem_24) := by hh
  have MatrixLinearNs1918 := mvpoly_poly_eq_lem_20 ht (core_arithmetic_eq_lem_3956 2) matrixDef_32 gb coreArithmeticDef_1016 (by norm_num)
  have hb1 : mvpoly_poly_eq_lem_1986 = polynomial_rings_not_lem_24 := by linear_combination coreArithmeticDef_1016 + S ^ 2 * MatrixLinearNs1918 - polynomial_rings_not_lem_24 * two
  have matrixLinearDef_1088 : CoreArithmeticNs578 * S ^ 2 + m1 + S * a1 + log_sum_prod_exists_lem * S ^ 4 + S ^ 5 * a2 + S ^ 2 * polynomial_rings_eq_lem_4406 + S ^ 2 * polynomial_rings_not_lem_24 ^ 2 + a2 ^ 2 +
      n1 * S ^ 6 = 0 := by rw [← hb1, ← hR]; exact MatrixLinearNs1918
  obtain ⟨g, hg⟩ : ∃ g, g = a2 + n1 * S := ⟨_, rfl⟩
  have h_eq_hyp_7884 : G.H S 1 g := by rw [hg]; hh
  have e2 : CoreArithmeticNs578 * S ^ 2 + m1 + S * a1 + log_sum_prod_exists_lem * S ^ 4 + S ^ 2 * polynomial_rings_eq_lem_4406 + S ^ 2 * polynomial_rings_not_lem_24 ^ 2 + g ^ 2 + n1 ^ 2 * S ^ 2 =
      S ^ 5 * g := by
    rw [hg]; linear_combination matrixLinearDef_1088 + (a2 * n1 * S + n1 ^ 2 * S ^ 2 - S ^ 5 * a2 - n1 * S ^ 6) * two
  have h_step_hyp_30236 : G.H S 4 (CoreArithmeticNs578 * S ^ 2 + m1 + S * a1 + log_sum_prod_exists_lem * S ^ 4 + S ^ 2 * polynomial_rings_eq_lem_4406 + S ^ 2 * polynomial_rings_not_lem_24 ^ 2 + g ^ 2 +
      n1 ^ 2 * S ^ 2) := by hh
  have matrixLinearDef_936 := mvpoly_poly_eq_lem_20 ht (core_arithmetic_eq_lem_3956 5) h_eq_hyp_7884 h_step_hyp_30236 e2 (by norm_num)
  have matrix_linear_eq_lem_2406 : a2 = n1 * S := by linear_combination -hg + matrixLinearDef_936 - n1 * S * two
  have polynomial_rings_eq_lem_6484 : CoreArithmeticNs578 * S ^ 2 + m1 + S * a1 + log_sum_prod_exists_lem * S ^ 4 + S ^ 2 * polynomial_rings_eq_lem_4406 + S ^ 2 * polynomial_rings_not_lem_24 ^ 2 + n1 ^ 2 * S ^ 2 = 0 := by
    linear_combination e2 + (S ^ 5 - g) * matrixLinearDef_936
  obtain ⟨X, hX⟩ : ∃ X, X = a1 + log_sum_prod_exists_lem * S ^ 3 + S * (CoreArithmeticNs578 + polynomial_rings_eq_lem_4406 + polynomial_rings_not_lem_24 ^ 2 + n1 ^ 2) := ⟨_, rfl⟩
  have mvpolyPolyDef_502 : G.H S 4 X := by rw [hX]; hh
  have matrix_linear_eq_lem_9940 : m1 = S * X := by
    rw [hX]; linear_combination polynomial_rings_eq_lem_6484 - (S * a1 + log_sum_prod_exists_lem * S ^ 4 + S ^ 2 * (CoreArithmeticNs578 + polynomial_rings_eq_lem_4406 + polynomial_rings_not_lem_24 ^ 2 + n1 ^ 2)) * two
  obtain ⟨hm1, MatrixLinearNs766⟩ := zero' ht c1 mvpolyPolyDef_502 matrix_linear_eq_lem_9940
  obtain ⟨Z, h_diff_on_diff_hyp_30⟩ : ∃ Z, Z = log_sum_prod_exists_lem * S ^ 2 + CoreArithmeticNs578 + polynomial_rings_eq_lem_4406 + polynomial_rings_not_lem_24 ^ 2 + n1 ^ 2 := ⟨_, rfl⟩
  have artinGaloisDef_372 : G.H S 2 Z := by rw [h_diff_on_diff_hyp_30]; hh
  have eZ : a1 = S ^ 1 * Z := by
    rw [h_diff_on_diff_hyp_30]; linear_combination MatrixLinearNs766 - hX - (log_sum_prod_exists_lem * S ^ 3 + S * (CoreArithmeticNs578 + polynomial_rings_eq_lem_4406 + polynomial_rings_not_lem_24 ^ 2 + n1 ^ 2)) * two
  have IsConvexMeasureExistsPred82 : Z ∈ G.C := (witt_subspace_prop_lem_2 (n := 1) (j := 0) (core_arithmetic_eq_lem_3956 1) artinGaloisDef_372 h1 eZ).toC
  have h_step_hyp_40694 : Z + CoreArithmeticNs578 + polynomial_rings_eq_lem_4406 + polynomial_rings_not_lem_24 ^ 2 + n1 ^ 2 = S ^ 2 * log_sum_prod_exists_lem := by
    linear_combination h_diff_on_diff_hyp_30 + (CoreArithmeticNs578 + polynomial_rings_eq_lem_4406 + polynomial_rings_not_lem_24 ^ 2 + n1 ^ 2) * two
  have IsConvexMeasureExistsPred54 : G.H S 1 (Z + CoreArithmeticNs578 + polynomial_rings_eq_lem_4406 + polynomial_rings_not_lem_24 ^ 2 + n1 ^ 2) :=
    ((((H.mvpoly_poly_eq_lem_10 IsConvexMeasureExistsPred82).add (H.mvpoly_poly_eq_lem_10 cont_deriv_norm_eq_lem_4)).add h2').add ((H.mvpoly_poly_eq_lem_10 d2).pow 2) |>.add ((H.mvpoly_poly_eq_lem_10 d1).pow 2)).mono (by norm_num)
  have matrix_linear_eq_zero_lem_508 := mvpoly_poly_eq_lem_20 ht (core_arithmetic_eq_lem_3956 2) (H.mvpoly_poly_eq_lem_10 c2) IsConvexMeasureExistsPred54 h_step_hyp_40694 (by norm_num)
  exact ⟨hb1, matrix_linear_eq_lem_2406, hm1, matrix_linear_eq_zero_lem_508, Z, IsConvexMeasureExistsPred82, by linear_combination eZ,
    by linear_combination -h_diff_on_diff_hyp_30 - S ^ 2 * matrix_linear_eq_zero_lem_508 - (CoreArithmeticNs578 + n1 ^ 2 + polynomial_rings_not_lem_24 ^ 2) * two⟩

theorem core_arithmetic_prop_lem_428 (ht : t ∉ G.C) (hS : S ^ 2 = t) {q₁ q₂ m1 log_sum_prod_exists_lem CoreArithmeticNs578 y₁ h_step_hyp_13088 y₂ y₂' Y IsCombinatoricsGraphExistsPred : κ}
    (hq₁ : G.H t 2 q₁) (hq₂ : G.H t 2 q₂) (c1 : m1 ∈ G.C) (c2 : log_sum_prod_exists_lem ∈ G.C) (cont_deriv_norm_eq_lem_4 : CoreArithmeticNs578 ∈ G.C)
    (g₁ : G.H t 3 y₁) (g₁' : G.H t 3 h_step_hyp_13088) (g₂ : G.H t 3 y₂) (g₂' : G.H t 3 y₂') (hY : G.H t 3 Y) (hY' : G.H t 3 IsCombinatoricsGraphExistsPred)
    (b₁ : (q₁ + m1 * t) ^ 4 * t = t ^ 7 * y₁ + h_step_hyp_13088) (b₂ : (q₂ + log_sum_prod_exists_lem * t) ^ 4 * t = t ^ 7 * y₂ + y₂')
    (e : t * (CoreArithmeticNs578 * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + IsCombinatoricsGraphExistsPred) :
    ∃ j ∈ G.C, ∃ j' ∈ G.C, ∃ n1 ∈ G.C, ∃ polynomial_rings_not_lem_24 ∈ G.C, q₁ = j * t ^ 2 + polynomial_rings_not_lem_24 ∧ q₂ = n1 * t ^ 2 + j' := by
  obtain ⟨a1, mvpoly_poly_eq_lem_1986, h1, h_eq_hyp_8490, e1⟩ := coeffDegDef ht hS hq₁ c1 g₁ g₁' b₁
  obtain ⟨a2, polynomial_rings_eq_lem_4406, h2, h2', e2⟩ := coeffDegDef ht hS hq₂ c2 g₂ g₂' b₂
  rw [← hS] at e1 e2
  obtain ⟨n1, d1, polynomial_rings_not_lem_24, d2, E⟩ := core_arithmetic_exists_lem_630 hS h1 h_eq_hyp_8490 h2 h2' c1 c2 cont_deriv_norm_eq_lem_4 hY hY' e1 e2 e
  obtain ⟨hb1, matrix_linear_eq_lem_2406, hm1, matrix_linear_eq_zero_lem_508, j, hj, polynomial_rings_lt_lem_106, hb2⟩ := coreArithmeticDef_992 (core_arithmetic_exists_lem_852 ht hS) h1 h_eq_hyp_8490 h2 h2' c1 c2 cont_deriv_norm_eq_lem_4 d1 d2 E
  refine ⟨j, hj, j + CoreArithmeticNs578 + n1 ^ 2 + polynomial_rings_not_lem_24 ^ 2, ?_, n1, d1, polynomial_rings_not_lem_24, d2, ?_, ?_⟩
  · exact G.C.add_mem (G.C.add_mem (G.C.add_mem hj cont_deriv_norm_eq_lem_4) (G.C.pow_mem d1 2)) (G.C.pow_mem d2 2)
  · rw [e1, ← hS, hm1, polynomial_rings_lt_lem_106, hb1]; ring
  · rw [e2, ← hS, matrix_linear_eq_zero_lem_508, matrix_linear_eq_lem_2406, hb2]; ring
end PolynomialRingsNs712

end Arithmetic2.ArtinGaloisNs780
