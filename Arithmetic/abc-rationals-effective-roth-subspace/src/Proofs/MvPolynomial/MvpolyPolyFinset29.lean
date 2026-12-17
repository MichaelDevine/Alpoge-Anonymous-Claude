import Proofs.Polynomial.PolyMatrixRingHomEq9
import Proofs.MvPolynomial.MvpolyPolyMatrix147
import Proofs.MvPolynomial.MvpolyPolyMatrix141
import Proofs.MvPolynomial.MvpolyPolyMatrix146

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs4048
open aux_sym_5167
namespace AuxNs6102
open Polynomial aux_sym_5167.V.aux_sym_7037 AuxNs1950

theorem mvpoly_coeff_lem_5 (D d : ℕ) (i : ℕ) :
    AuxNs3258 D 0 (3 * d + 2) ((polySumDef (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff
        i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : aux_sym_5167.V.aux_sym_7037.aux_sym_388 (3 * d + 2) Q := by
    refine AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (g := 2 * d + 1)
        (by omega) (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_33424 (g := 2 * d)
      (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (g := d * 1) (by omega) ?_)
      (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (g := d + (Finset.univ : Finset (Fin d)).card)
          (by simp; omega)
        (AuxNs3157.AuxNs210.AuxNs3435.sum_of_mvpoly_lem_2 _ _ fun j _ => ?_)))
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_lem_9332 (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 (σ :=
        Option (Fin d)) none) d
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (g := 1 + (j : ℕ) * 1)
        (by have := j.2; omega)
        (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _)
            (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_9332
                (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _) _))
  have aux_sym_5060 : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
          polySumDef (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, polySumDef, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (AuxNs3157.AuxNs210.AuxNs3435.of_mvpoly_option_lem_19 hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← aux_sym_5060, coeff_map]

theorem mvpoly_coeff_lem_7 (D d : ℕ) (i : ℕ) :
    AuxNs3258 D 0 (3 * d + 2) (((-1) ^ d *
      (polySumDef (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d,
        MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : aux_sym_5167.V.aux_sym_7037.aux_sym_388 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact AuxNs3157.AuxNs210.AuxNs3435.aux_lem_33424 (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66
        (by norm_num)) (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_16499
            (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _))
  have hQ : aux_sym_5167.V.aux_sym_7037.aux_sym_388 (3 * d + 2) Q := by
    refine AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (g := 0 + (3 * d + 2)) (by omega)
        (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (g := 0) (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66
            (by simp)) ?_)
    refine AuxNs3157.AuxNs210.AuxNs3435.aux_lem_33424 (g := 3 * d + 1)
        (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (g := d * 2) (by omega) ?_)
      (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (g := 2 * d + 1 + (Finset.univ : Finset (Fin
          d)).card) (by simp; omega)
        (AuxNs3157.AuxNs210.AuxNs3435.sum_of_mvpoly_lem_2 _ _ fun j _ => ?_))
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_lem_9332 h1 d
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (g := 1 + (j : ℕ) * 2)
        (by have := j.2; omega)
        (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _)
            (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_9332 h1 _))
  have aux_sym_5060 : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
          (-1) ^ d * (polySumDef (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, polySumDef, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (AuxNs3157.AuxNs210.AuxNs3435.of_mvpoly_option_lem_19 hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← aux_sym_5060, coeff_map]

theorem aux_lem_2953 {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : aux_sym_5167.V.aux_sym_7037.aux_sym_388 b F) :
    aux_sym_8528.aux_sym_270 2 b F := h

theorem aux_le_lem_4923 (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num)
        (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih

theorem aux_le_lem_10502 (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 *
      (3 * d + 2 + d.factorial) ≤ aux_sym_471 d := by
  set G := (d + 3).factorial
  have h1 : d.factorial ≤ G := Nat.factorial_le (by omega)
  have h2 : (d + 1).factorial ≤ G := Nat.factorial_le (by omega)
  have aux_sym_10106 : 6 ≤ G := by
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
    Nat.mul_le_mul (Nat.mul_le_mul (aux_le_lem_4923 d) (Nat.pow_le_pow_left h1 2))
        (Nat.add_le_add h3 h1)
  have hG : G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) ≤ G ^ 6 := by
    have h5 : G ^ 3 ≤ G ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) = G ^ 3 + 2 * G ^ 5 := by ring
      _ ≤ 3 * G ^ 5 := by omega
      _ ≤ G * G ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 6 := by ring
  exact (Nat.add_le_add hA hB).trans hG

end AuxNs6102

open AuxNs6102 AuxNs1950 in
theorem aux_lem_12422 : AuxNs6102 := by
  refine ⟨fun R S _ _ _ _ φ d t => AuxNs2841.eq_of_alg_hom_lem_273 φ t, fun d => ?_⟩
  intro 𝒮
  refine ⟨AuxNs2841.aux_le_lem_4066 _, fun f hf =>
    ⟨AuxNs3138.mvpoly_le_lem_55 d f hf, ?_⟩⟩
  have hD0 : 0 < d.factorial := Nat.factorial_pos d
  have key : ∃ x', x' + 1 ≤ d.factorial ^ 2 * (0 + 1) ∧
      AuxNs3258 d.factorial x' (13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial)) f := by
    simp only [𝒮, listDef_51, List.mem_append] at hf
    rcases hf with hf | hf
    · exact mvpoly_poly_le_lem_67 hD0 d 0 _ _ dvd_rfl (AuxNs3138.mvpoly_poly_le_lem_30 d).1 (by simp)
        (mvpoly_coeff_lem_5 _ d) f hf
    · exact mvpoly_poly_le_lem_67 hD0 d 0 _ _ dvd_rfl (AuxNs3138.mvpoly_poly_le_lem_57 d).1 (by simp)
        (mvpoly_coeff_lem_7 _ d) f hf
  obtain ⟨x', hx', hs⟩ := key
  have hE : x' ≤ (d + 1).factorial ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.factorial_le (show d ≤ d + 1 by omega)) 2
    omega
  obtain ⟨F, hF, hb⟩ := hs.aux_decl_132 ((d + 1).factorial ^ 2 - x')
  rw [Nat.add_sub_cancel' hE] at hF
  refine ⟨F, aux_lem_2953 (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (aux_le_lem_10502 d x')
      hb), ?_⟩
  rw [hF, MvPolynomial.smul_eq_C_mul]

end aux_sym_4781.aux_sym_9190.AuxNs4048
