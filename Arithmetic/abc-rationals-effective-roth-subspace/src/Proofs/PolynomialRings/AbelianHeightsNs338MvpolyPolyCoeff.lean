import Proofs.LinearRecurrence.AbelianHeightsNs338LinearRecurrenceEq
import Proofs.CombinatoricsGraph.AbelianHeightsNs338CombinatoricsGraphNs596
import Proofs.LinearRecurrence.AbelianHeightsNs338LinearRecurrenceNs80
import Proofs.CombinatoricsGraph.PolynomialRingsNs54MvpolyPolySupp

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open Arithmetic2
namespace PolynomialRingsNs2050
open Polynomial Arithmetic2.V.EffectiveForm LinearRecurrenceNs46

theorem mvpoly_poly_coeff_prop_lem_6 (D d : ℕ) (i : ℕ) :
    LinearRecurrenceNs80 D 0 (3 * d + 2) ((sumDef_18 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff
        i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : Arithmetic2.V.EffectiveForm.Bounded2 (3 * d + 2) Q := by
    refine MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (g := 2 * d + 1)
        (by omega) (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1126 (g := 2 * d)
      (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (g := d * 1) (by omega) ?_)
      (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (g := d + (Finset.univ : Finset (Fin d)).card)
          (by simp; omega)
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.card_sum_mem_of_mvpoly_poly_lem_10 _ _ fun j _ => ?_)))
    · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_318 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 (σ :=
        Option (Fin d)) none) d
    · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (g := 1 + (j : ℕ) * 1)
        (by have := j.2; omega)
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _)
            (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_318
                (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _) _))
  have mvpoly_poly_coeff_eq_lem_106 : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
          sumDef_18 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, sumDef_18, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_118 hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← mvpoly_poly_coeff_eq_lem_106, coeff_map]

theorem mvpoly_poly_coeff_prop_lem_8 (D d : ℕ) (i : ℕ) :
    LinearRecurrenceNs80 D 0 (3 * d + 2) (((-1) ^ d *
      (sumDef_18 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d,
        MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : Arithmetic2.V.EffectiveForm.Bounded2 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1126 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60
        (by norm_num)) (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_eq_lem_20
            (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _))
  have hQ : Arithmetic2.V.EffectiveForm.Bounded2 (3 * d + 2) Q := by
    refine MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (g := 0 + (3 * d + 2)) (by omega)
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (g := 0) (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60
            (by simp)) ?_)
    refine MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1126 (g := 3 * d + 1)
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (g := d * 2) (by omega) ?_)
      (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (g := 2 * d + 1 + (Finset.univ : Finset (Fin
          d)).card) (by simp; omega)
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.card_sum_mem_of_mvpoly_poly_lem_10 _ _ fun j _ => ?_))
    · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_318 h1 d
    · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (g := 1 + (j : ℕ) * 2)
        (by have := j.2; omega)
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _)
            (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_318 h1 _))
  have mvpoly_poly_coeff_eq_lem_106 : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
          (-1) ^ d * (sumDef_18 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, sumDef_18, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_118 hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← mvpoly_poly_coeff_eq_lem_106, coeff_map]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_112 {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : Arithmetic2.V.EffectiveForm.Bounded2 b F) :
    WittSubspaceNs940.ConvexMeasurePermNs 2 b F := h

theorem abs_le_lem_1118 (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num)
        (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih

theorem polynomial_rings_le_lem_1920 (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 *
      (3 * d + 2 + d.factorial) ≤ wittSubspaceDef_38 d := by
  set G := (d + 3).factorial
  have h1 : d.factorial ≤ G := Nat.factorial_le (by omega)
  have h2 : (d + 1).factorial ≤ G := Nat.factorial_le (by omega)
  have core_arithmetic_eq_lem_23628 : 6 ≤ G := by
    have h := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    have h3 : Nat.factorial 3 = 6 := rfl
    omega
  have h3 : 3 * d + 2 ≤ G := by
    have hf : d + 2 ≤ (d + 2).factorial := Nat.self_le_factorial _
    have hG : G = (d + 3) * (d + 2).factorial := Nat.factorial_succ (d + 2)
    nlinarith
  have hA : d.factorial * ((d + 1).factorial ^ 2 - x') ≤ G * G ^ 2 :=
    Nat.mul_le_mul h1 ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left h2 2))
  have hB : 13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial) ≤ G ^ 2 * G ^ 2 * (G + G) :=
    Nat.mul_le_mul (Nat.mul_le_mul (abs_le_lem_1118 d) (Nat.pow_le_pow_left h1 2))
        (Nat.add_le_add h3 h1)
  have hG : G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) ≤ G ^ 6 := by
    have h5 : G ^ 3 ≤ G ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) = G ^ 3 + 2 * G ^ 5 := by ring
      _ ≤ 3 * G ^ 5 := by omega
      _ ≤ G * G ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 6 := by ring
  exact (Nat.add_le_add hA hB).trans hG

end PolynomialRingsNs2050

open PolynomialRingsNs2050 LinearRecurrenceNs46 in
theorem polynomial_rings_lt_lem_110 : PolynomialRingsNs2050 := by
  refine ⟨fun R S _ _ _ _ φ d t => LinearRecurrenceNs68.linear_recurrence_eq_lem_922 φ t, fun d => ?_⟩
  intro 𝒮
  refine ⟨LinearRecurrenceNs68.linear_recurrence_le_lem_44 _, fun f hf =>
    ⟨CombinatoricsGraphNs480.mvpoly_poly_tot_deg_le_lem_42 d f hf, ?_⟩⟩
  have hD0 : 0 < d.factorial := Nat.factorial_pos d
  have key : ∃ x', x' + 1 ≤ d.factorial ^ 2 * (0 + 1) ∧
      LinearRecurrenceNs80 d.factorial x' (13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial)) f := by
    simp only [𝒮, linearRecurrenceDef_122, List.mem_append] at hf
    rcases hf with hf | hf
    · exact mvpoly_poly_coeff_exists_lem_74 hD0 d 0 _ _ dvd_rfl (CombinatoricsGraphNs480.mvpoly_poly_nat_deg_le_lem_14 d).1 (by simp)
        (mvpoly_poly_coeff_prop_lem_6 _ d) f hf
    · exact mvpoly_poly_coeff_exists_lem_74 hD0 d 0 _ _ dvd_rfl (CombinatoricsGraphNs480.mvpoly_poly_nat_deg_le_lem_44 d).1 (by simp)
        (mvpoly_poly_coeff_prop_lem_8 _ d) f hf
  obtain ⟨x', hx', hs⟩ := key
  have hE : x' ≤ (d + 1).factorial ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.factorial_le (show d ≤ d + 1 by omega)) 2
    omega
  obtain ⟨F, hF, hb⟩ := hs.core_arithmetic_prop_lem_18 ((d + 1).factorial ^ 2 - x')
  rw [Nat.add_sub_cancel' hE] at hF
  refine ⟨F, polynomial_rings_prop_of_mvpoly_poly_lem_112 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_le_lem_1920 d x')
      hb), ?_⟩
  rw [hF, MvPolynomial.smul_eq_C_mul]

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
