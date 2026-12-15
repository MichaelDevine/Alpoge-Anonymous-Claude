import Proofs.PolynomialRings.QArtinGaloisEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1968CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.Q
open Matrix hiding inv_zpow
open PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.K Filter
open MvPolynomial hiding funext
open PolynomialRingsNs1684 (ArtinGaloisNs2550 Eqv matrixMatrixDef_106 PolynomialRingsNs232 val_iff_lem_8 CoreArithmeticNs28)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open CombinatoricsGraphNs1064.P (CoreArithmeticNs3660)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p d M k κ j : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {x : IsPolynomialRingsEqPred490 D.n ℝ}
theorem polynomial_rings_eq_lem_4920 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (sl : MatrixLinearNs806.SL) : IsCoreArithmeticEqPred2674 := fun norm_sum_eq_lem_28 cs D C _ _ => ⟨1, one_pos, fun p _ e _ _ j => by
  generalize e.v = v
  obtain ⟨k, w⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨T, t⟩ := (cs D (p ^ j) 3 three_pos).1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  obtain ⟨a, h⟩ := ((eventually_all_finset T).2 fun β _ => (eventually_imp_distrib_left (p := ArtinGaloisNs3002 D D (p ^ j) β)).2 fun b =>
    eventually_all.2 fun i => (show ∀ᶠ a : ℕ in atTop, ∀ y ∈ D.X, v.ν (cont_measurable_norm_eq_lem k β (C.θ 3 · i) y) ≤ p ^ a * val_iff_lem_8 C v y by
      obtain ⟨M, m, s⟩ := (sl D _ (core_arithmetic_eq_lem_7758 b)).1 3 three_pos
      obtain ⟨c, c0, h⟩ := ((norm_sum_eq_lem_28 D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (cont_measurable_norm_eq_lem k β (C.θ 3 · i))).2
        (by rw [mul_one]; exact witt_subspace_eq_lem_1516 (s k _ (polynomial_rings_le_lem_340 w i)) (dvd_mul_right _ _))
      refine ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop (v.ν c)⁻¹).mono fun a q y z => le_trans ?_
        (mul_le_mul_of_nonneg_right q (fin_place_log_lt_lem v z).1.le)
      rw [le_inv_mul_iff₀ (v.ν.pos c0), ← map_mul, ← pow_one (val_iff_lem_8 C v y)]
      exact h.2.1 y z)).exists
  have u : ∀ α, ArtinGaloisNs3002 D D (p ^ j) α → ∀ y ∈ D.X, val_iff_lem_8 C v (mvpoly_poly_eq_lem_4 α y) ≤ p ^ a * val_iff_lem_8 C v y * v.ν (D.detDef_26 (coeff_deg_sum_mem_lem α) y) ^ k := fun α b y z => by
    obtain ⟨β, c, γ, g, e⟩ := t α b
    have b' : ArtinGaloisNs3002 D D (p ^ j) β := by
      have := complex_analytic_prop_lem_10 (matrix_linear_mem_lem_924 (inv_mem g)) b
      rwa [e, ← mul_assoc, show submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 from (L.matrix_linear_eq_lem_8980 γ).2, one_mul, one_mul] at this
    obtain ⟨-, i, q⟩ := fin_place_log_lt_lem (C := C) v (x := mvpoly_poly_eq_lem_4 α y) (b.2.1.2 y z)
    have := h β c b' i y z
    rwa [← polynomial_rings_eq_lem_5958 cn (polynomial_rings_le_lem_340 w i) g b' z, ← e, cont_measurable_norm_eq_lem, map_div₀, map_pow, div_le_iff₀ (pow_pos (v.ν.pos (polynomial_rings_ne_zero_lem_182 cn b z).1) k),
      ← q] at this
  refine ⟨a + a, k, polynomial_rings_le_lem_340 w, fun α b y z y' z' => ?_⟩
  have core_arithmetic_eq_lem_20322 := u _ (core_arithmetic_eq_lem_25606 b) (mvpoly_poly_eq_lem_4 α y') (b.2.1.2 y' z')
  have c := congrArg (v.ν · ^ k) ((polynomial_rings_ne_zero_lem_182 cn b z').2 α⁻¹)
  simp only [core_arithmetic_eq_lem_21856 b, matrix_mem_lem_142, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn z', map_one, one_pow, map_mul, mul_pow] at c
  rw [← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_21856 b, matrix_linear_ne_zero_lem_240] at core_arithmetic_eq_lem_20322
  have n1 := (fin_place_log_lt_lem (C := C) v z).1
  have polynomial_rings_not_lem_24 := (fin_place_log_lt_lem (C := C) v z').1
  refine (mul_le_mul (u α b y z) (mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_20322 (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  linear_combination (-(p : ℝ) ^ (a + a) * (val_iff_lem_8 C v (mvpoly_poly_eq_lem_4 α y') * (v.ν (D.detDef_26 (coeff_deg_sum_mem_lem α) y) ^ k * val_iff_lem_8 C v y))) * c⟩
end PureShimura.CoreArithmeticNs1968.Q
