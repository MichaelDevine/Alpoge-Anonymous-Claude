import Proofs.CoreArithmetic.CoreArithmeticNs104CoreArithmeticExists

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

namespace PolynomialRingsNs712
variable {κ : Type} [Field κ] {G : PolynomialRingsNs712 κ}

theorem core_arithmetic_exists_lem_348 {t S S' J q e e' : κ} (ht : t ∉ G.C) (matrix_eq_zero_lem_168 : J ∈ G.C) (hS : G.H t 1 S) (hS' : G.H t 1 S')
    (hq : G.H t 2 q) (he : G.H t 2 e) (matrix_linear_eq_zero_lem_1192 : G.H t 2 e') (r1 : e' = S * q) (r2 : t * e = S' * q)
    (c1 : S ^ 2 + J * S = (1 + t) ^ 2) (c2 : S' ^ 2 + J * S' * t = (1 + t) ^ 2) :
    ∃ c ∈ G.C, q = c * t ∧ e = c * S' := by
  have t0 : t ≠ 0 := core_arithmetic_ne_zero_lem_128 ht
  have h1 : G.H t 1 q := witt_subspace_prop_lem_2 (core_arithmetic_eq_lem_14480 2) hq (j := 1) (y := e' * (S + J))
    ((matrix_linear_eq_zero_lem_1192.mul (hS.add (H.mvpoly_poly_eq_lem_10 matrix_eq_zero_lem_168))).mono (by norm_num)) (by linear_combination (S + J) * r1 + q * c1)
  obtain ⟨r, rfl⟩ : ∃ r, q = r * t := ⟨q / t, (div_mul_cancel₀ q t0).symm⟩
  have key : r * (1 + t) ^ 2 = e * (S' + J * t) := by
    refine mul_left_cancel₀ t0 ?_
    linear_combination (-(S' + J * t)) * r2 - r * t * c2
  have hr : G.H t 0 r := fun d => by
    rw [pow_zero]
    rcases lt_or_ge 1 (G.v d t) with b | b
    · have a := h1 d
      rw [max_eq_right b.le, pow_one] at a
      have h_eq_hyp_5686 : G.v d t ≠ 0 := (zero_lt_one.trans b).ne'
      calc G.v d r = G.v d (r * t) * (G.v d t)⁻¹ := by rw [map_mul, mul_assoc, mul_inv_cancel₀ h_eq_hyp_5686, mul_one]
        _ ≤ G.v d t * (G.v d t)⁻¹ := mul_le_mul' a le_rfl
        _ = 1 := mul_inv_cancel₀ h_eq_hyp_5686
    · rcases lt_or_ge (G.v d (1 + t)) 1 with c | c
      · have absMeasurableDef : G.v d t = 1 := by
          refine le_antisymm b ?_
          have := (G.v d).map_sub (1 + t) t
          rw [add_sub_cancel_right, map_one] at this
          exact (le_max_iff.1 this).resolve_left (not_le.2 c)
        have a := h1 d
        rw [absMeasurableDef, max_self, pow_one, map_mul, absMeasurableDef, mul_one] at a
        exact a
      · have a := congrArg (G.v d) key
        rw [map_mul, map_mul, map_pow] at a
        have e1 : G.v d e ≤ 1 := by simpa [max_eq_left b] using he d
        have s1 : G.v d (S' + J * t) ≤ 1 := by
          refine (G.v d).map_add_le ?_ ?_
          · simpa [max_eq_left b] using hS' d
          · rw [map_mul]; exact mul_le_one' (G.const d J matrix_eq_zero_lem_168) b
        calc G.v d r = G.v d r * 1 := (mul_one _).symm
          _ ≤ G.v d r * G.v d (1 + t) ^ 2 := mul_le_mul' le_rfl (by rw [pow_two]; simpa using mul_le_mul' c c)
          _ = G.v d e * G.v d (S' + J * t) := a
          _ ≤ 1 := mul_le_one' e1 s1
  refine ⟨r, H.toC hr, rfl, mul_left_cancel₀ t0 ?_⟩
  linear_combination r2
end PolynomialRingsNs712

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [CoreArithmeticTypeclass2 K t]
local notation "A" => coreArithmeticDef_1030 K t
local notation "T" => coeff_abs_eq_zero_lem K t

theorem core_arithmetic_eq_of_norm_lem_22 {c : K} {h : ‖c‖ ≤ 1} : ((IsNormNormLePred c h : A) : F) = algebraMap K F c := rfl
theorem core_arithmetic_le_lem_2084 : ((T : A) : F) = t := rfl

theorem core_arithmetic_le_lem_2610 {f c w : A} {r : ℝ} (hc : polynomial_rings_eq_lem_2 c ≤ r) (hw : polynomial_rings_eq_lem_2 w ≤ r ^ 2) (h : polynomial_rings_eq_lem_2 (f ^ 2 + c * f - w) < r ^ 2)
    (hr : 0 ≤ r) : polynomial_rings_eq_lem_2 f ≤ r := by
  by_contra b
  push_neg at b
  have sum_exists_of_lin_indep_lem : polynomial_rings_eq_lem_2 (f ^ 2) = polynomial_rings_eq_lem_2 f ^ 2 := abs_le_lem_1528 f 2
  have polynomial_rings_eq_lem_4406 : r ^ 2 < polynomial_rings_eq_lem_2 (f ^ 2) := by rw [sum_exists_of_lin_indep_lem]; nlinarith
  have e2 : polynomial_rings_eq_lem_2 (f ^ 2 + c * f - w) = polynomial_rings_eq_lem_2 (f ^ 2) := schemes_curves_eq_lem_1568 (by
    have matrix_linear_eq_lem_9940 : f ^ 2 + c * f - w - f ^ 2 = c * f - w := by ring
    rw [matrix_linear_eq_lem_9940]
    refine schemes_curves_lt_lem_68 (lt_of_le_of_lt (abs_le_lem_2278 c f) ?_) (lt_of_le_of_lt hw polynomial_rings_eq_lem_4406)
    rw [sum_exists_of_lin_indep_lem]; nlinarith [sum_exists_lem_68 f, sum_exists_lem_68 c])
  linarith

end Arithmetic2.ArtinGaloisNs780
