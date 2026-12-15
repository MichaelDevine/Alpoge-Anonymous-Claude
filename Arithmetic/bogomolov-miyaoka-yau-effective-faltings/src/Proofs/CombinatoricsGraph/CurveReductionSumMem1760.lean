module
public import Proofs.CombinatoricsGraph.CurveReductionMvpolyPolyEq

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField Polynomial
open scoped Polynomial.Bivariate

namespace CombinatoricsGraphNs782

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {u v w : K}
include hG

private theorem sum_mem_lem_1760 {d : ℕ} {a : ℕ → K} (hd : d ≤ G^[i] b)
    (ha : ∀ j, CombinatoricsGraphNs782 F J x y (G^[i] b) (a j)) (core_arithmetic_eq_lem_15176 : CombinatoricsGraphNs782 F J x y (G^[i] b) v) :
    CombinatoricsGraphNs782 F J x y (G^[i + 3] b) (∑ j ∈ Finset.range (d + 1), a j * v ^ j) := by
  have hcard : (Finset.range (d + 1)).card ≤ G^[i + 2] b := by
    rw [Finset.card_range]
    have h₁ := hG.artin_galois_le_lem_3310 1 (G^[i] b)
    rw [← Function.iterate_add_apply] at h₁
    exact hG.up (i := 1 + i) (by omega) (by omega)
  refine CombinatoricsGraphNs782.core_arithmetic_prop_lem_8 hG (i := i + 2) hcard fun j hj => ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact CombinatoricsGraphNs782.mul hG (i := i + 1) (CombinatoricsGraphNs782.up hG (ha j) (Nat.le_succ i))
    (CombinatoricsGraphNs782.pow hG core_arithmetic_eq_lem_15176 (hj'.trans hd))

theorem aeval {p : F[X]} (h : CombinatoricsGraphNs782 F J x y (G^[i] b) w) (hp : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b) :
    CombinatoricsGraphNs782 F J x y (G^[i + 5] b) (Polynomial.aeval w p) := by
  rw [aeval_def, eval₂_eq_sum_range]
  refine CombinatoricsGraphNs782.up hG (sum_mem_lem_1760 hG (i := i + 1) ?_ ?_ ?_) (by omega)
  · exact hG.up ((coreArithmeticDef_1356 F J).nat_deg_abs_le_lem_2 hG hp) (Nat.le_succ i)
  · exact fun j => const ((coreArithmeticDef_1356 F J).coeff_abs_le_of_finrank_lem hG hp j)
  · exact CombinatoricsGraphNs782.up hG h (Nat.le_succ i)

theorem poly_prop_lem {P : F[X][Y]} (hu : CombinatoricsGraphNs782 F J x y (G^[i] b) u)
    (core_arithmetic_eq_lem_15176 : CombinatoricsGraphNs782 F J x y (G^[i] b) v) (hP : (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size P ≤ G^[i] b) :
    CombinatoricsGraphNs782 F J x y (G^[i + 10] b) (Polynomial.aevalAeval u v P) := by
  have e : Polynomial.aevalAeval u v P =
      ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.aeval u (P.coeff j) * v ^ j := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  rw [e]
  refine CombinatoricsGraphNs782.up hG (sum_mem_lem_1760 hG (i := i + 6) ?_ ?_ ?_) (by omega)
  · exact hG.up ((coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.nat_deg_abs_le_lem_2 hG hP) (by omega)
  · exact fun j => CombinatoricsGraphNs782.aeval hG (i := i + 1) (CombinatoricsGraphNs782.up hG hu (Nat.le_succ i))
      ((coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG hP j)
  · exact CombinatoricsGraphNs782.up hG core_arithmetic_eq_lem_15176 (by omega)

theorem trans (h : CombinatoricsGraphNs782 F J u v (G^[i] b) w) (hu : CombinatoricsGraphNs782 F J x y (G^[i] b) u)
    (core_arithmetic_eq_lem_15176 : CombinatoricsGraphNs782 F J x y (G^[i] b) v) : CombinatoricsGraphNs782 F J x y (G^[i + 11] b) w := by
  obtain ⟨P, Q, hP, hQ, h_ne_zero_hyp_604, e⟩ := h
  have hw : w = Polynomial.aevalAeval u v P / Polynomial.aevalAeval u v Q := by
    rw [← e, mul_div_cancel_right₀ _ h_ne_zero_hyp_604]
  rw [hw]
  exact CombinatoricsGraphNs782.core_arithmetic_eq_lem_300 hG (i := i + 10) (CombinatoricsGraphNs782.poly_prop_lem hG hu core_arithmetic_eq_lem_15176 hP)
    (CombinatoricsGraphNs782.poly_prop_lem hG hu core_arithmetic_eq_lem_15176 hQ)

theorem card_exists_of_log_height_lem {α : Type*} [Finite α] {f : α → K} (hα : Nat.card α ≤ G^[i] b)
    (hf : ∀ a, CombinatoricsGraphNs782 F J x y (G^[i] b) (f a)) :
    ∃ (P : α → F[X][Y]) (Q : F[X][Y]), (∀ a, (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size (P a) ≤ G^[i + 2] b) ∧
      (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size Q ≤ G^[i + 2] b ∧ Polynomial.aevalAeval x y Q ≠ 0 ∧
      ∀ a, f a * Polynomial.aevalAeval x y Q = Polynomial.aevalAeval x y (P a) := by
  classical
  have := Fintype.ofFinite α
  unfold CombinatoricsGraphNs782 at hf
  choose P Q hP hQ h_ne_zero_hyp_604 e using hf
  have hcard : (Finset.univ : Finset α).card ≤ G^[i] b := by
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
  have h_card_le_hyp_198 : ∀ a, (Finset.univ.erase a).card ≤ G^[i] b := fun a => Finset.card_erase_le.trans hcard
  refine ⟨fun a => P a * ∏ c ∈ Finset.univ.erase a, Q c, ∏ c, Q c, fun a => ?_, ?_, ?_, fun a => ?_⟩
  · exact (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up (hP a) (Nat.le_succ i))
      ((coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.prod_le_lem hG (h_card_le_hyp_198 a) fun c _ => hQ c)
  · exact hG.up ((coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.prod_le_lem hG hcard fun c _ => hQ c) (Nat.le_succ _)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun c _ => h_ne_zero_hyp_604 c
  · rw [map_mul, map_prod, map_prod,
      ← Finset.mul_prod_erase Finset.univ (fun c => Polynomial.aevalAeval x y (Q c)) (Finset.mem_univ a),
      ← mul_assoc, e a]

end CombinatoricsGraphNs782

end Arithmetic2.CurveReduction
