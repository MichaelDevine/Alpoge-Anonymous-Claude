import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.L.AbelianHeightsMainNs

variable {B : Type*} [CommRing B]

theorem core_arithmetic_eq_lem_13074 (d : Derivation ℤ B B) (u v : B) (h : u * v = 1) : d v = -(v ^ 2) * d u := by
  have e := congrArg d h
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e
  linear_combination v * e - d v * h

theorem core_arithmetic_prop_lem_1050 (d : Derivation ℤ B B) (x y l X Y t k ℓ core_arithmetic_le_lem_5916 h_val_hyp_172 : B)
    (ex : y ^ 2 = x ^ 3 - (1 + l) * x ^ 2 + l * x) (zmodDef_180 : Y ^ 2 = X ^ 3 - (1 + l) * X ^ 2 + l * X)
    (measurableDef_2 : (X - x) * t = 1) (hdx : d x = 2 * y) (hdy : d y = 3 * x ^ 2 - 2 * (1 + l) * x + l)
    (hdl : d l = 0) (h_step_hyp_19662 : d X = 2 * k * Y) (h_step_hyp_55956 : d Y = k * (3 * X ^ 2 - 2 * (1 + l) * X + l))
    (hℓ : ℓ = (Y - y) * t) (hx3 : core_arithmetic_le_lem_5916 = ℓ ^ 2 + (1 + l) - X - x) (h_eq_hyp_7082 : h_val_hyp_172 = -(ℓ * (core_arithmetic_le_lem_5916 - X) + Y)) :
    d core_arithmetic_le_lem_5916 = 2 * (k + 1) * h_val_hyp_172 ∧ d h_val_hyp_172 = (k + 1) * (3 * core_arithmetic_le_lem_5916 ^ 2 - 2 * (1 + l) * core_arithmetic_le_lem_5916 + l) ∧
      h_val_hyp_172 ^ 2 = core_arithmetic_le_lem_5916 ^ 3 - (1 + l) * core_arithmetic_le_lem_5916 ^ 2 + l * core_arithmetic_le_lem_5916 := by
  have hs : IsUnit (X - x) := isUnit_iff_exists_inv.mpr ⟨_, measurableDef_2⟩
  have hdt : d t = -(t ^ 2) * (2 * k * Y - 2 * y) := by
    rw [core_arithmetic_eq_lem_13074 d (X - x) t measurableDef_2, map_sub, h_step_hyp_19662, hdx]
  have h_step_hyp_1110 : d ℓ = (k * (3 * X ^ 2 - 2 * (1 + l) * X + l) - (3 * x ^ 2 - 2 * (1 + l) * x + l)) * t +
      (Y - y) * (-(t ^ 2) * (2 * k * Y - 2 * y)) := by
    rw [hℓ, Derivation.leibniz, map_sub, h_step_hyp_55956, hdy, hdt, smul_eq_mul, smul_eq_mul]; ring
  have h_step_hyp_17342 : d core_arithmetic_le_lem_5916 = 2 * ℓ * d ℓ - 2 * k * Y - 2 * y := by
    rw [hx3, map_sub, map_sub, map_add, map_add, pow_two, Derivation.leibniz, Derivation.map_one_eq_zero,
      hdl, h_step_hyp_19662, hdx]; simp only [smul_eq_mul]; ring
  have h_step_hyp_878 : d h_val_hyp_172 = -(d ℓ * (core_arithmetic_le_lem_5916 - X) + ℓ * (d core_arithmetic_le_lem_5916 - 2 * k * Y) + k * (3 * X ^ 2 - 2 * (1 + l) * X + l)) := by
    rw [h_eq_hyp_7082, map_neg, map_add, Derivation.leibniz, map_sub, h_step_hyp_19662, h_step_hyp_55956, smul_eq_mul, smul_eq_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · have key : (X - x) ^ 3 * (d core_arithmetic_le_lem_5916 - 2 * (k + 1) * h_val_hyp_172) = 0 := by
      rw [h_step_hyp_17342, h_step_hyp_1110]
      subst h_eq_hyp_7082; subst hx3; subst hℓ
      linear_combination (-2*(-Y + y)*(k - 1)) * ex + (2*(-Y + y)*(k - 1)) * zmodDef_180 + (2*(-Y + y)*(-3*X^4*k*t + 2*X^3*k*l*t + 6*X^3*k*t*x + 2*X^3*k*t - X^3*k + 2*X^3 + X^2*Y^2*k*t^2 - X^2*Y^2*t^2 - 4*X^2*k*l*t*x - X^2*k*l*t + X^2*k*l - X^2*k*t^2*y^2 - 3*X^2*k*t*x^2 - 4*X^2*k*t*x + X^2*k - 2*X^2*l*t*x + X^2*l*t - X^2*l + X^2*t^2*y^2 + 3*X^2*t*x^2 - 2*X^2*t*x - 3*X^2*x - X^2 - 2*X*Y^2*k*t^2*x + X*Y^2*k*t + 2*X*Y^2*t^2*x - X*Y^2*t + 2*X*k*l*t*x^2 + 2*X*k*l*t*x - X*k*l + 2*X*k*t^2*x*y^2 + 2*X*k*t*x^2 - X*k*t*y^2 + 4*X*l*t*x^2 - 2*X*l*t*x + X*l - 2*X*t^2*x*y^2 - 6*X*t*x^3 + 4*X*t*x^2 + X*t*y^2 + 3*X*x^2 + Y^2*k*t^2*x^2 - Y^2*k*t*x + Y^2*k - Y^2*t^2*x^2 + Y^2*t*x - Y^2 - k*l*t*x^2 - k*l*x^2 + k*l*x - k*t^2*x^2*y^2 + k*t*x*y^2 + k*x^3 - k*x^2 - k*y^2 - 2*l*t*x^3 + l*t*x^2 + l*x^2 - l*x + t^2*x^2*y^2 + 3*t*x^4 - 2*t*x^3 - t*x*y^2 - 2*x^3 + x^2 + y^2)) * measurableDef_2
    exact sub_eq_zero.mp ((hs.pow _).mul_right_eq_zero.mp key)
  · have key : (X - x) ^ 4 * (d h_val_hyp_172 - (k + 1) * (3 * core_arithmetic_le_lem_5916 ^ 2 - 2 * (1 + l) * core_arithmetic_le_lem_5916 + l)) = 0 := by
      rw [h_step_hyp_878, h_step_hyp_17342, h_step_hyp_1110]
      subst h_eq_hyp_7082; subst hx3; subst hℓ
      linear_combination (-3*X^3*k + 2*X^2*k*l + 3*X^2*k*x + 2*X^2*k - 2*X^2*l + 6*X^2*x - 2*X^2 + 2*X*k*l*x - 3*X*k*l - 6*X*k*x^2 + 2*X*k*x - 2*X*l*x + 3*X*l - 3*X*x^2 - 2*X*x + 6*Y*k*y - 6*Y*y - k*l*x^2 + 3*k*x^3 - k*x^2 - 3*k*y^2 + l*x^2 + x^2 + 3*y^2) * ex + (3*X^3 + X^2*k*l - 3*X^2*k*x + X^2*k - X^2*l - 6*X^2*x - X^2 - 2*X*k*l*x + 6*X*k*x^2 - 2*X*k*x + 2*X*l*x + 3*X*x^2 + 2*X*x + 3*Y^2*k - 3*Y^2 - 6*Y*k*y + 6*Y*y - 2*k*l*x^2 + 3*k*l*x - 2*k*x^2 + 2*l*x^2 - 3*l*x - 3*x^3 + 2*x^2) * zmodDef_180 + (6*X^6*k - 9*X^5*Y^2*k*t^2 + 18*X^5*Y*k*t^2*y - 7*X^5*k*l - 9*X^5*k*t^2*y^2 - 15*X^5*k*x - 7*X^5*k + 6*X^4*Y^2*k*l*t^2 + 27*X^4*Y^2*k*t^2*x + 6*X^4*Y^2*k*t^2 - 7*X^4*Y^2*k*t + 6*X^4*Y^2*t - 12*X^4*Y*k*l*t^2*y - 54*X^4*Y*k*t^2*x*y - 12*X^4*Y*k*t^2*y + 10*X^4*Y*k*t*y - 8*X^4*Y*t*y + 2*X^4*k*l^2 + 6*X^4*k*l*t^2*y^2 + 19*X^4*k*l*x + 6*X^4*k*l + 27*X^4*k*t^2*x*y^2 + 6*X^4*k*t^2*y^2 - 3*X^4*k*t*y^2 + 9*X^4*k*x^2 + 19*X^4*k*x + 2*X^4*k + 4*X^4*l*x - 2*X^4*l + 2*X^4*t*y^2 - 6*X^4*x^2 + 4*X^4*x + 3*X^3*Y^4*k*t^3 - 3*X^3*Y^4*t^3 - 6*X^3*Y^3*k*t^3*y + 6*X^3*Y^3*t^3*y - 18*X^3*Y^2*k*l*t^2*x - 3*X^3*Y^2*k*l*t^2 + 4*X^3*Y^2*k*l*t - 27*X^3*Y^2*k*t^2*x^2 - 18*X^3*Y^2*k*t^2*x + 16*X^3*Y^2*k*t*x + 4*X^3*Y^2*k*t - 3*X^3*Y^2*k - 6*X^3*Y^2*l*t^2*x + 3*X^3*Y^2*l*t^2 - 4*X^3*Y^2*l*t + 9*X^3*Y^2*t^2*x^2 - 6*X^3*Y^2*t^2*x - 12*X^3*Y^2*t*x - 4*X^3*Y^2*t + 6*X^3*Y^2 + 36*X^3*Y*k*l*t^2*x*y + 6*X^3*Y*k*l*t^2*y - 6*X^3*Y*k*l*t*y + 6*X^3*Y*k*t^3*y^3 + 54*X^3*Y*k*t^2*x^2*y + 36*X^3*Y*k*t^2*x*y - 22*X^3*Y*k*t*x*y - 6*X^3*Y*k*t*y + 6*X^3*Y*k*y + 12*X^3*Y*l*t^2*x*y - 6*X^3*Y*l*t^2*y + 6*X^3*Y*l*t*y - 6*X^3*Y*t^3*y^3 - 18*X^3*Y*t^2*x^2*y + 12*X^3*Y*t^2*x*y + 14*X^3*Y*t*x*y + 6*X^3*Y*t*y - 6*X^3*Y*y - 6*X^3*k*l^2*x - X^3*k*l^2 - 18*X^3*k*l*t^2*x*y^2 - 3*X^3*k*l*t^2*y^2 + 2*X^3*k*l*t*y^2 - 15*X^3*k*l*x^2 - 17*X^3*k*l*x - X^3*k*l - 3*X^3*k*t^3*y^4 - 27*X^3*k*t^2*x^2*y^2 - 18*X^3*k*t^2*x*y^2 + 6*X^3*k*t*x*y^2 + 2*X^3*k*t*y^2 + 3*X^3*k*x^3 - 15*X^3*k*x^2 - 6*X^3*k*x - 3*X^3*k*y^2 - 2*X^3*l^2*x + X^3*l^2 - 6*X^3*l*t^2*x*y^2 + 3*X^3*l*t^2*y^2 - 2*X^3*l*t*y^2 - 7*X^3*l*x^2 + X^3*l*x + X^3*l + 3*X^3*t^3*y^4 + 9*X^3*t^2*x^2*y^2 - 6*X^3*t^2*x*y^2 - 2*X^3*t*x*y^2 - 2*X^3*t*y^2 + 15*X^3*x^3 - 7*X^3*x^2 - 2*X^3*x - 9*X^2*Y^4*k*t^3*x + 3*X^2*Y^4*k*t^2 + 9*X^2*Y^4*t^3*x - 3*X^2*Y^4*t^2 + 18*X^2*Y^3*k*t^3*x*y - 6*X^2*Y^3*k*t^2*y - 18*X^2*Y^3*t^3*x*y + 6*X^2*Y^3*t^2*y + 18*X^2*Y^2*k*l*t^2*x^2 + 9*X^2*Y^2*k*l*t^2*x - 6*X^2*Y^2*k*l*t*x - 3*X^2*Y^2*k*l*t + 4*X^2*Y^2*k*l + 9*X^2*Y^2*k*t^2*x^3 + 18*X^2*Y^2*k*t^2*x^2 - 15*X^2*Y^2*k*t*x^2 - 6*X^2*Y^2*k*t*x - 3*X^2*Y^2*k*x + 4*X^2*Y^2*k + 18*X^2*Y^2*l*t^2*x^2 - 9*X^2*Y^2*l*t^2*x + 6*X^2*Y^2*l*t*x + 3*X^2*Y^2*l*t - 4*X^2*Y^2*l - 27*X^2*Y^2*t^2*x^3 + 18*X^2*Y^2*t^2*x^2 + 9*X^2*Y^2*t*x^2 + 6*X^2*Y^2*t*x - 6*X^2*Y^2*x - 4*X^2*Y^2 - 36*X^2*Y*k*l*t^2*x^2*y - 18*X^2*Y*k*l*t^2*x*y + 6*X^2*Y*k*l*t*x*y + 6*X^2*Y*k*l*t*y - 6*X^2*Y*k*l*y - 18*X^2*Y*k*t^3*x*y^3 - 18*X^2*Y*k*t^2*x^3*y - 36*X^2*Y*k*t^2*x^2*y + 6*X^2*Y*k*t^2*y^3 + 24*X^2*Y*k*t*x^2*y + 6*X^2*Y*k*t*x*y - 6*X^2*Y*k*y - 36*X^2*Y*l*t^2*x^2*y + 18*X^2*Y*l*t^2*x*y - 6*X^2*Y*l*t*x*y - 6*X^2*Y*l*t*y + 6*X^2*Y*l*y + 18*X^2*Y*t^3*x*y^3 + 54*X^2*Y*t^2*x^3*y - 36*X^2*Y*t^2*x^2*y - 6*X^2*Y*t^2*y^3 - 12*X^2*Y*t*x^2*y - 6*X^2*Y*t*x*y + 6*X^2*Y*y + 6*X^2*k*l^2*x^2 + 3*X^2*k*l^2*x + 18*X^2*k*l*t^2*x^2*y^2 + 9*X^2*k*l*t^2*x*y^2 - 3*X^2*k*l*t*y^2 + X^2*k*l*x^3 + 15*X^2*k*l*x^2 + 3*X^2*k*l*x + 2*X^2*k*l*y^2 + 9*X^2*k*t^3*x*y^4 + 9*X^2*k*t^2*x^3*y^2 + 18*X^2*k*t^2*x^2*y^2 - 3*X^2*k*t^2*y^4 - 9*X^2*k*t*x^2*y^2 - 3*X^2*k*x^4 + X^2*k*x^3 + 6*X^2*k*x^2 + 3*X^2*k*x*y^2 + 2*X^2*k*y^2 + 6*X^2*l^2*x^2 - 3*X^2*l^2*x + 18*X^2*l*t^2*x^2*y^2 - 9*X^2*l*t^2*x*y^2 + 3*X^2*l*t*y^2 - 3*X^2*l*x^3 + 9*X^2*l*x^2 - 3*X^2*l*x - 2*X^2*l*y^2 - 9*X^2*t^3*x*y^4 - 27*X^2*t^2*x^3*y^2 + 18*X^2*t^2*x^2*y^2 + 3*X^2*t^2*y^4 + 3*X^2*t*x^2*y^2 - 9*X^2*x^4 - 3*X^2*x^3 + 6*X^2*x^2 + 6*X^2*x*y^2 - 2*X^2*y^2 + 9*X*Y^4*k*t^3*x^2 - 6*X*Y^4*k*t^2*x + 3*X*Y^4*k*t - 9*X*Y^4*t^3*x^2 + 6*X*Y^4*t^2*x - 3*X*Y^4*t - 18*X*Y^3*k*t^3*x^2*y + 12*X*Y^3*k*t^2*x*y - 6*X*Y^3*k*t*y + 18*X*Y^3*t^3*x^2*y - 12*X*Y^3*t^2*x*y + 6*X*Y^3*t*y - 6*X*Y^2*k*l*t^2*x^3 - 9*X*Y^2*k*l*t^2*x^2 + 6*X*Y^2*k*l*t*x - 2*X*Y^2*k*l*x - 3*X*Y^2*k*l - 6*X*Y^2*k*t^2*x^3 + 10*X*Y^2*k*t*x^3 + 6*X*Y^2*k*x^2 - 2*X*Y^2*k*x - 18*X*Y^2*l*t^2*x^3 + 9*X*Y^2*l*t^2*x^2 - 6*X*Y^2*l*t*x + 2*X*Y^2*l*x + 3*X*Y^2*l + 27*X*Y^2*t^2*x^4 - 18*X*Y^2*t^2*x^3 - 6*X*Y^2*t*x^3 + 3*X*Y^2*x^2 + 2*X*Y^2*x + 12*X*Y*k*l*t^2*x^3*y + 18*X*Y*k*l*t^2*x^2*y + 6*X*Y*k*l*t*x^2*y - 12*X*Y*k*l*t*x*y + 6*X*Y*k*l*y + 18*X*Y*k*t^3*x^2*y^3 + 12*X*Y*k*t^2*x^3*y - 12*X*Y*k*t^2*x*y^3 - 22*X*Y*k*t*x^3*y + 6*X*Y*k*t*x^2*y + 6*X*Y*k*t*y^3 + 36*X*Y*l*t^2*x^3*y - 18*X*Y*l*t^2*x^2*y - 6*X*Y*l*t*x^2*y + 12*X*Y*l*t*x*y - 6*X*Y*l*y - 18*X*Y*t^3*x^2*y^3 - 54*X*Y*t^2*x^4*y + 36*X*Y*t^2*x^3*y + 12*X*Y*t^2*x*y^3 + 14*X*Y*t*x^3*y - 6*X*Y*t*x^2*y - 6*X*Y*t*y^3 - 2*X*k*l^2*x^3 - 3*X*k*l^2*x^2 - 6*X*k*l*t^2*x^3*y^2 - 9*X*k*l*t^2*x^2*y^2 - 6*X*k*l*t*x^2*y^2 + 6*X*k*l*t*x*y^2 + 2*X*k*l*x^4 - 3*X*k*l*x^3 - 3*X*k*l*x^2 + 2*X*k*l*x*y^2 - 3*X*k*l*y^2 - 9*X*k*t^3*x^2*y^4 - 6*X*k*t^2*x^3*y^2 + 6*X*k*t^2*x*y^4 + 12*X*k*t*x^3*y^2 - 6*X*k*t*x^2*y^2 - 3*X*k*t*y^4 + 2*X*k*x^4 - 2*X*k*x^3 - 6*X*k*x^2*y^2 + 2*X*k*x*y^2 - 6*X*l^2*x^3 + 3*X*l^2*x^2 - 18*X*l*t^2*x^3*y^2 + 9*X*l*t^2*x^2*y^2 + 6*X*l*t*x^2*y^2 - 6*X*l*t*x*y^2 + 11*X*l*x^4 - 13*X*l*x^3 + 3*X*l*x^2 - 2*X*l*x*y^2 + 3*X*l*y^2 + 9*X*t^3*x^2*y^4 + 27*X*t^2*x^4*y^2 - 18*X*t^2*x^3*y^2 - 6*X*t^2*x*y^4 - 8*X*t*x^3*y^2 + 6*X*t*x^2*y^2 + 3*X*t*y^4 - 3*X*x^5 + 11*X*x^4 - 6*X*x^3 - 3*X*x^2*y^2 - 2*X*x*y^2 - 3*Y^4*k*t^3*x^3 + 3*Y^4*k*t^2*x^2 - 3*Y^4*k*t*x + 3*Y^4*k + 3*Y^4*t^3*x^3 - 3*Y^4*t^2*x^2 + 3*Y^4*t*x - 3*Y^4 + 6*Y^3*k*t^3*x^3*y - 6*Y^3*k*t^2*x^2*y + 6*Y^3*k*t*x*y - 6*Y^3*k*y - 6*Y^3*t^3*x^3*y + 6*Y^3*t^2*x^2*y - 6*Y^3*t*x*y + 6*Y^3*y + 3*Y^2*k*l*t^2*x^3 + 2*Y^2*k*l*t*x^3 - 3*Y^2*k*l*t*x^2 - 2*Y^2*k*l*x^2 + 3*Y^2*k*l*x - 4*Y^2*k*t*x^4 + 2*Y^2*k*t*x^3 - 2*Y^2*k*x^2 + 6*Y^2*l*t^2*x^4 - 3*Y^2*l*t^2*x^3 - 2*Y^2*l*t*x^3 + 3*Y^2*l*t*x^2 + 2*Y^2*l*x^2 - 3*Y^2*l*x - 9*Y^2*t^2*x^5 + 6*Y^2*t^2*x^4 + 3*Y^2*t*x^4 - 2*Y^2*t*x^3 - 3*Y^2*x^3 + 2*Y^2*x^2 - 6*Y*k*l*t^2*x^3*y - 6*Y*k*l*t*x^3*y + 6*Y*k*l*t*x^2*y + 6*Y*k*l*x^2*y - 6*Y*k*l*x*y - 6*Y*k*t^3*x^3*y^3 + 6*Y*k*t^2*x^2*y^3 + 10*Y*k*t*x^4*y - 6*Y*k*t*x^3*y - 6*Y*k*t*x*y^3 - 6*Y*k*x^3*y + 6*Y*k*x^2*y + 6*Y*k*y^3 - 12*Y*l*t^2*x^4*y + 6*Y*l*t^2*x^3*y + 6*Y*l*t*x^3*y - 6*Y*l*t*x^2*y - 6*Y*l*x^2*y + 6*Y*l*x*y + 6*Y*t^3*x^3*y^3 + 18*Y*t^2*x^5*y - 12*Y*t^2*x^4*y - 6*Y*t^2*x^2*y^3 - 8*Y*t*x^4*y + 6*Y*t*x^3*y + 6*Y*t*x*y^3 + 6*Y*x^3*y - 6*Y*x^2*y - 6*Y*y^3 + k*l^2*x^3 + 3*k*l*t^2*x^3*y^2 + 4*k*l*t*x^3*y^2 - 3*k*l*t*x^2*y^2 - k*l*x^4 + k*l*x^3 - 4*k*l*x^2*y^2 + 3*k*l*x*y^2 + 3*k*t^3*x^3*y^4 - 3*k*t^2*x^2*y^4 - 6*k*t*x^4*y^2 + 4*k*t*x^3*y^2 + 3*k*t*x*y^4 + 6*k*x^3*y^2 - 4*k*x^2*y^2 - 3*k*y^4 + 2*l^2*x^4 - l^2*x^3 + 6*l*t^2*x^4*y^2 - 3*l*t^2*x^3*y^2 - 4*l*t*x^3*y^2 + 3*l*t*x^2*y^2 - 5*l*x^5 + 5*l*x^4 - l*x^3 + 4*l*x^2*y^2 - 3*l*x*y^2 - 3*t^3*x^3*y^4 - 9*t^2*x^5*y^2 + 6*t^2*x^4*y^2 + 3*t^2*x^2*y^4 + 5*t*x^4*y^2 - 4*t*x^3*y^2 - 3*t*x*y^4 + 3*x^6 - 5*x^5 + 2*x^4 - 3*x^3*y^2 + 4*x^2*y^2 + 3*y^4) * measurableDef_2
    exact sub_eq_zero.mp ((hs.pow _).mul_right_eq_zero.mp key)
  · have key : (X - x) ^ 4 * (h_val_hyp_172 ^ 2 - (core_arithmetic_le_lem_5916 ^ 3 - (1 + l) * core_arithmetic_le_lem_5916 ^ 2 + l * core_arithmetic_le_lem_5916)) = 0 := by
      subst h_eq_hyp_7082; subst hx3; subst hℓ
      linear_combination (-(-X + x)*(X^3 - 3*X^2*x + 2*X*l*x - X*l + 2*X*x + 2*Y*y - l*x^2 + x^3 - x^2 - y^2)) * ex + ((-X + x)*(X^3 - X^2*l - X^2 + 2*X*l*x - 3*X*x^2 + 2*X*x - Y^2 + 2*Y*y - l*x + x^3)) * zmodDef_180 + ((-X + x)*(-Y + y)*(X^4*Y*t - X^4*t*y - X^3*Y^3*t^3 + 3*X^3*Y^2*t^3*y - 3*X^3*Y*t^3*y^2 - 4*X^3*Y*t*x - 3*X^3*Y + X^3*t^3*y^3 + 4*X^3*t*x*y - X^3*y + 3*X^2*Y^3*t^3*x + X^2*Y^3*t^2 - 9*X^2*Y^2*t^3*x*y - X^2*Y^2*t^2*y + 2*X^2*Y*l*t*x - X^2*Y*l*t + 2*X^2*Y*l + 9*X^2*Y*t^3*x*y^2 - X^2*Y*t^2*y^2 + 3*X^2*Y*t*x^2 + 2*X^2*Y*t*x + 3*X^2*Y*x + 2*X^2*Y - 2*X^2*l*t*x*y + X^2*l*t*y - 3*X^2*t^3*x*y^3 + X^2*t^2*y^3 - 3*X^2*t*x^2*y - 2*X^2*t*x*y + 3*X^2*x*y - 3*X*Y^3*t^3*x^2 - 2*X*Y^3*t^2*x + X*Y^3*t + 9*X*Y^2*t^3*x^2*y + 2*X*Y^2*t^2*x*y - X*Y^2*t*y - 4*X*Y*l*t*x^2 + 2*X*Y*l*t*x - 2*X*Y*l*x - X*Y*l - 9*X*Y*t^3*x^2*y^2 + 2*X*Y*t^2*x*y^2 + 2*X*Y*t*x^3 - 4*X*Y*t*x^2 - X*Y*t*y^2 - 2*X*Y*x + 4*X*l*t*x^2*y - 2*X*l*t*x*y - 2*X*l*x*y + X*l*y + 3*X*t^3*x^2*y^3 - 2*X*t^2*x*y^3 - 2*X*t*x^3*y + 4*X*t*x^2*y + X*t*y^3 - 2*X*x*y + Y^3*t^3*x^3 + Y^3*t^2*x^2 - Y^3*t*x + Y^3 - 3*Y^2*t^3*x^3*y - Y^2*t^2*x^2*y + Y^2*t*x*y - Y^2*y + 2*Y*l*t*x^3 - Y*l*t*x^2 + Y*l*x + 3*Y*t^3*x^3*y^2 - Y*t^2*x^2*y^2 - 2*Y*t*x^4 + 2*Y*t*x^3 + Y*t*x*y^2 - Y*y^2 - 2*l*t*x^3*y + l*t*x^2*y + 2*l*x^2*y - l*x*y - t^3*x^3*y^3 + t^2*x^2*y^3 + 2*t*x^4*y - 2*t*x^3*y - t*x*y^3 - 2*x^3*y + 2*x^2*y + y^3)) * measurableDef_2
    exact sub_eq_zero.mp ((hs.pow _).mul_right_eq_zero.mp key)

theorem core_arithmetic_eq_lem_25774 (d : Derivation ℤ B B) (x y l t ℓ core_arithmetic_le_lem_5742 y2 : B)
    (ex : y ^ 2 = x ^ 3 - (1 + l) * x ^ 2 + l * x)
    (measurableDef_2 : (2 * y) * t = 1) (hdx : d x = 2 * y) (hdy : d y = 3 * x ^ 2 - 2 * (1 + l) * x + l)
    (hdl : d l = 0)
    (hℓ : ℓ = (3 * x ^ 2 - 2 * (1 + l) * x + l) * t) (hx2 : core_arithmetic_le_lem_5742 = ℓ ^ 2 + (1 + l) - x - x)
    (hy2 : y2 = -(ℓ * (core_arithmetic_le_lem_5742 - x) + y)) :
    d core_arithmetic_le_lem_5742 = 2 * 2 * y2 ∧ d y2 = 2 * (3 * core_arithmetic_le_lem_5742 ^ 2 - 2 * (1 + l) * core_arithmetic_le_lem_5742 + l) ∧
      y2 ^ 2 = core_arithmetic_le_lem_5742 ^ 3 - (1 + l) * core_arithmetic_le_lem_5742 ^ 2 + l * core_arithmetic_le_lem_5742 := by
  have hs : IsUnit (2 * y) := isUnit_iff_exists_inv.mpr ⟨_, measurableDef_2⟩
  have h_step_hyp_36076 : d (2 * y) = 2 * (3 * x ^ 2 - 2 * (1 + l) * x + l) := by
    rw [two_mul, map_add, hdy]; ring
  have hdt : d t = -(t ^ 2) * (2 * (3 * x ^ 2 - 2 * (1 + l) * x + l)) := by
    rw [core_arithmetic_eq_lem_13074 d (2 * y) t measurableDef_2, h_step_hyp_36076]
  have artin_galois_eq_lem_6832 : d (3 * x ^ 2 - 2 * (1 + l) * x + l) = (6 * x - 2 * (1 + l)) * (2 * y) := by
    have h3 : (3 : B) * x ^ 2 - 2 * (1 + l) * x + l = x * x + x * x + x * x - (x + x + l * x + l * x) + l := by ring
    rw [h3]
    simp only [map_add, map_sub, Derivation.leibniz, hdx, hdl, smul_eq_mul]; ring
  have h_step_hyp_1110 : d ℓ = (6 * x - 2 * (1 + l)) * (2 * y) * t +
      (3 * x ^ 2 - 2 * (1 + l) * x + l) * (-(t ^ 2) * (2 * (3 * x ^ 2 - 2 * (1 + l) * x + l))) := by
    rw [hℓ, Derivation.leibniz, artin_galois_eq_lem_6832, hdt, smul_eq_mul, smul_eq_mul]; ring
  have h_step_hyp_29046 : d core_arithmetic_le_lem_5742 = 2 * ℓ * d ℓ - 2 * (2 * y) := by
    rw [hx2, map_sub, map_sub, map_add, map_add, pow_two, Derivation.leibniz, Derivation.map_one_eq_zero,
      hdl, hdx]; simp only [smul_eq_mul]; ring
  have h_step_hyp_47844 : d y2 = -(d ℓ * (core_arithmetic_le_lem_5742 - x) + ℓ * (d core_arithmetic_le_lem_5742 - 2 * y) + (3 * x ^ 2 - 2 * (1 + l) * x + l)) := by
    rw [hy2, map_neg, map_add, Derivation.leibniz, map_sub, hdx, hdy, smul_eq_mul, smul_eq_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · have key : (2 * y) ^ 2 * (d core_arithmetic_le_lem_5742 - 2 * 2 * y2) = 0 := by
      rw [h_step_hyp_29046, h_step_hyp_1110]
      subst hy2; subst hx2; subst hℓ
      linear_combination (16*t*y^2*(-l + 3*x - 1)*(-2*l*x + l + 3*x^2 - 2*x)) * measurableDef_2
    exact sub_eq_zero.mp ((hs.pow _).mul_right_eq_zero.mp key)
  · have key : (2 * y) ^ 3 * (d y2 - 2 * (3 * core_arithmetic_le_lem_5742 ^ 2 - 2 * (1 + l) * core_arithmetic_le_lem_5742 + l)) = 0 := by
      rw [h_step_hyp_47844, h_step_hyp_29046, h_step_hyp_1110]
      subst hy2; subst hx2; subst hℓ
      linear_combination (-8*y^3*(-24*l^3*t^2*x^2 + 24*l^3*t^2*x - 6*l^3*t^2 + 144*l^2*t^2*x^3 - 180*l^2*t^2*x^2 + 66*l^2*t^2*x - 6*l^2*t^2 - 2*l^2 - 270*l*t^2*x^4 + 396*l*t^2*x^3 - 180*l*t^2*x^2 + 24*l*t^2*x + 18*l*x - 7*l + 162*t^2*x^5 - 270*t^2*x^4 + 144*t^2*x^3 - 24*t^2*x^2 - 27*x^2 + 18*x - 2)) * measurableDef_2
    exact sub_eq_zero.mp ((hs.pow _).mul_right_eq_zero.mp key)
  · have key : (2 * y) ^ 3 * (y2 ^ 2 - (core_arithmetic_le_lem_5742 ^ 3 - (1 + l) * core_arithmetic_le_lem_5742 ^ 2 + l * core_arithmetic_le_lem_5742)) = 0 := by
      subst hy2; subst hx2; subst hℓ
      linear_combination (8*y^3) * ex + (8*y^3*(-2*l*x + l + 3*x^2 - 2*x)*(4*l^2*t^2*x^2 - 4*l^2*t^2*x + l^2*t^2 - 12*l*t^2*x^3 + 14*l*t^2*x^2 - 4*l*t^2*x + l + 9*t^2*x^4 - 12*t^2*x^3 + 4*t^2*x^2 - 3*x + 1)) * measurableDef_2
    exact sub_eq_zero.mp ((hs.pow _).mul_right_eq_zero.mp key)

end AbelianHeightsNs446.L.AbelianHeightsMainNs
