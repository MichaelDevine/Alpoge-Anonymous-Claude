import Proofs.ArtinGalois.ArtinGaloisNs1930ModelCoreArithmeticNs2430
import Proofs.ArtinGalois.ArtinGaloisNs84ArtinGaloisEqPart6

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

private theorem artin_galois_eq_lem_9088 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (D : Derivation AlgebraicNumbers Ω Ω) {z : Ω}
    (hz : z ≠ 0) (hD : D z = 1) (n : ℤ) : z * D (z ^ n) = n * z ^ n := by
  rw [Derivation.leibniz_zpow, hD, zpow_sub_one₀ hz]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one]
  field_simp

private theorem artin_galois_eq_lem_10382 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (D : Derivation AlgebraicNumbers Ω Ω) {z : Ω}
    (hz : z ≠ 0)
    (hD : D z = 1) (a b : Ω) (m n : ℤ) :
    (m : Ω) * (a * z ^ m) * D (b * z ^ n) - n * (b * z ^ n) * D (a * z ^ m) =
      z ^ m * z ^ n * (m * a * D b - n * b * D a) := by
  have h1 := artin_galois_eq_lem_9088 D hz hD n
  have h2 := artin_galois_eq_lem_9088 D hz hD m
  apply mul_left_cancel₀ hz
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination (↑m * a * z ^ m * b) * h1 - (↑n * b * z ^ n * a) * h2

theorem core_arithmetic_eq_lem_10388 : ArtinGaloisStruct418 := by
  intro Ω _ _ C v b e j w core_arithmetic_eq_lem_15176 hw
  have : ArtinGaloisNs1868.V.CoreArithmeticNs2252 AlgebraicNumbers Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  let P : ArtinGaloisNs1868.V.CoreArithmeticNs226 AlgebraicNumbers Ω := v
  have h_step_hyp_25710 : ∀ f, P.1 f = v.1 f := fun _ => rfl
  set z := P.u
  set D := ExplicitBounds.ArtinGaloisNs84.matrixLinearDef_196 AlgebraicNumbers z
  have hzs := ExplicitBounds.ArtinGaloisNs84.artin_galois_exists_lem_894 P
  have hDz : D z = 1 := ExplicitBounds.ArtinGaloisNs84.artin_galois_eq_lem_9070 hzs
  have h_step_hyp_21172 : z ≠ 0 := P.artin_galois_ne_zero_lem_570.2.2
  have h_step_hyp_30824 : v.1 z = exp (-1 : ℤ) := P.artin_galois_ne_zero_lem_570.1
  have h_step_hyp_55340 : ∀ n : ℤ, v.1 (z ^ n) = exp (-n) := fun n => by
    rw [map_zpow₀, h_step_hyp_30824, ← exp_zsmul, smul_eq_mul, mul_neg, mul_one]
  set x := C.t - algebraMap AlgebraicNumbers Ω b with h_step_hyp_23350
  set c := C.d z
  have h_eq_hyp_7304 : ∀ f, C.d f = c * D f := fun f => by
    conv_lhs => rw [ExplicitBounds.ArtinGaloisNs84.artin_galois_eq_lem_10390 hzs C.d]
    rfl
  have h_coeff_ne_zero_hyp_14 : D x = D C.t := by
    rw [h_step_hyp_23350, map_sub, Derivation.map_algebraMap, sub_zero]
  have hc : c * D x = 1 := by rw [h_coeff_ne_zero_hyp_14, ← h_eq_hyp_7304, C.prop_fld_1214]
  have hvx : v.1 x = exp (-(e : ℤ)) := core_arithmetic_eq_lem_15176.2
  have hx0 : x ≠ 0 := fun h => by
    rw [h, map_zero] at hvx
    exact exp_ne_zero hvx.symm
  have h_step_hyp_45754 : P.nat_deg_exists_lem x = e := by
    rw [ArtinGaloisNs1868.V.CoreArithmeticNs226.nat_deg_exists_lem, h_step_hyp_25710, hvx, log_exp, neg_neg]
  have hn : ((P.nat_deg_exists_lem x : ℤ) : AlgebraicNumbers) ≠ 0 := by
    rw [h_step_hyp_45754]; exact_mod_cast core_arithmetic_eq_lem_15176.1.ne'
  obtain ⟨h_step_hyp_52916, h_step_hyp_40606⟩ := ExplicitBounds.ArtinGaloisNs84.artin_galois_ne_zero_lem_544 P hx0 hn
  have h_step_hyp_23752 : v.1 (D x) = exp (1 - e : ℤ) := by
    rw [← h_step_hyp_25710, P.sum_eq_zero_lem_206 h_step_hyp_52916, h_step_hyp_40606, h_step_hyp_45754, neg_sub]
  obtain ⟨w₁, h_step_hyp_27740, hww⟩ : ∃ w₁, v.1 w₁ = 1 ∧ w = w₁ * z ^ j := by
    refine ⟨w * z ^ (-j), ?_, ?_⟩
    · rw [map_mul, hw, h_step_hyp_55340, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ h_step_hyp_21172, neg_add_cancel, zpow_zero, mul_one]
  obtain ⟨x₁, h_step_hyp_5256, hxx⟩ : ∃ x₁, v.1 x₁ = 1 ∧ x = x₁ * z ^ (e : ℤ) := by
    refine ⟨x * z ^ (-(e : ℤ)), ?_, ?_⟩
    · rw [map_mul, hvx, h_step_hyp_55340, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ h_step_hyp_21172, neg_add_cancel, zpow_zero, mul_one]
  have h_step_hyp_15474 : v.1 (D w₁) ≤ 1 := ExplicitBounds.ArtinGaloisNs84.artin_galois_le_lem_686 P h_step_hyp_27740.le
  have h_step_hyp_20060 : v.1 (D x₁) ≤ 1 := ExplicitBounds.ArtinGaloisNs84.artin_galois_le_lem_686 P h_step_hyp_5256.le
  set E := (e : Ω) * x * D w - j * w * D x with h_step_hyp_57566
  have hE : E = z ^ (e : ℤ) * z ^ j * ((e : Ω) * x₁ * D w₁ - j * w₁ * D x₁) := by
    have := artin_galois_eq_lem_10382 D h_step_hyp_21172 hDz x₁ w₁ (e : ℤ) j
    rw [Int.cast_natCast] at this
    rw [h_step_hyp_57566, hww, hxx, this]

  have h_le_hyp_5604 : v.1 E ≤ exp (-(e : ℤ) - j) := by
    rw [hE, map_mul, map_mul, h_step_hyp_55340, h_step_hyp_55340, ← exp_add, show -(e : ℤ) + -j = -(e : ℤ) - j by ring]
    refine mul_le_of_le_one_right' ((v.1.map_sub _ _).trans (max_le ?_ ?_))
    · rw [map_mul, map_mul, h_step_hyp_5256, mul_one, ← map_natCast (algebraMap AlgebraicNumbers Ω)]
      exact mul_le_one' (ArtinGaloisNs1868.V.abs_le_lem_1042 P _) h_step_hyp_15474
    · rw [map_mul, map_mul, h_step_hyp_27740, mul_one, ← map_intCast (algebraMap AlgebraicNumbers Ω)]
      exact mul_le_one' (ArtinGaloisNs1868.V.abs_le_lem_1042 P _) h_step_hyp_20060
  have hgoal : ((e : Ω) * x * C.d w - j * w) * D x = E := by
    rw [h_eq_hyp_7304, h_step_hyp_57566]
    linear_combination (↑e * x * D w) * hc
  have mvpoly_poly_tot_deg_le_lem_206 : v.1 ((e : Ω) * x * C.d w - j * w) * exp (1 - e : ℤ) ≤ exp (-(e : ℤ) - j) := by
    rw [← h_step_hyp_23752, ← map_mul, hgoal]
    exact h_le_hyp_5604
  refine lt_of_lt_of_eq ?_ hw.symm
  by_contra hlt
  have := (mul_le_mul' (not_lt.1 hlt) (le_refl (exp (1 - e : ℤ)))).trans mvpoly_poly_tot_deg_le_lem_206
  rw [← exp_add, exp_le_exp] at this
  omega

end ExplicitBounds.ArtinGaloisNs1930
