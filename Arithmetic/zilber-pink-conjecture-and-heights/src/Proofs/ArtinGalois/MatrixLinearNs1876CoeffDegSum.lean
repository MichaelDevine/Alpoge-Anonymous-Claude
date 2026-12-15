import Proofs.CoreArithmetic.MatrixLinearNs1876ArtinGaloisExists
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLePart2
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.MatrixLinear.KCoreArithmeticNs2824
import Proofs.CoreArithmetic.NAbsLe420
import Proofs.MatrixLinear.CoreArithmeticNs1418Mono

set_option autoImplicit false
namespace PureShimuraBounds.MatrixLinearNs1876
open PureShimura ArtinGaloisNs2270
variable {R R' a b j x : ℕ} {F : ℕ → ℕ} {D : PolynomialRingsNs280}
theorem coeff_deg_sum_mem_lem (h : a ≤ A j R) : a ≤ (x + 2) ^ A j R := h.trans (Nat.lt_pow_self (by omega)).le
theorem artin_galois_le_lem_2710 {c : ℕ} (h : a ≤ (x + 2) ^ c) (l : c ≤ b) : a ≤ (x + 2) ^ b := h.trans (Nat.pow_le_pow_right (by omega) l)
section
variable (abs_lt_lem_418 : ContainsSpecialLinear R)
include abs_lt_lem_418
theorem convexMeasureDef_40 (h : a ≤ CoreArithmeticNs1418.E j R) (l : j ≤ 999 := by decide) : a ≤ A 3 R :=
  h.trans ((CoreArithmeticNs1418.abs_le_lem_1778 (lt_ack_right 5 R).le j).trans ((ack_le_ack (Nat.le_succ 5)
    (up (ArtinGaloisNs2270.ad abs_lt_lem_418 (j := 0) le_rfl (IsAbelianHeightsLePred24 abs_lt_lem_418 (by omega))) : _ ≤ A 2 R)).trans_eq core_arithmetic_eq_lem_4466.symm))
theorem artin_galois_le_lem_18 : x ≤ (x + 2) ^ A j R := (Nat.le_add_right x 2).trans (Nat.le_self_pow (Nat.ne_of_gt (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))) _)
theorem matrix_linear_prop_lem_860 (p : a ≤ (x + 2) ^ A j R) (q : b ≤ (x + 2) ^ A j R) : a + b ≤ (x + 2) ^ A (j + 1) R :=
  artin_galois_le_lem_2710 (c := A j R + 1) (by rw [pow_succ, mul_add]; omega) (ArtinGaloisNs2270.ad abs_lt_lem_418 le_rfl (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)))
theorem injDef_100 (p : a ≤ (x + 2) ^ A j R) (q : b ≤ (x + 2) ^ A j R) : a * b ≤ (x + 2) ^ A (j + 1) R :=
  artin_galois_le_lem_2710 ((Nat.mul_le_mul p q).trans_eq (pow_add ..).symm) (ArtinGaloisNs2270.ad abs_lt_lem_418 le_rfl le_rfl)
theorem matrix_linear_prop_lem_28 (p : a ≤ (x + 2) ^ A j R) (q : b ≤ A j R) : a ^ b ≤ (x + 2) ^ A (j + 1) R :=
  artin_galois_le_lem_2710 ((Nat.pow_le_pow_left p b).trans_eq (pow_mul ..).symm) (core_arithmetic_le_lem_90 abs_lt_lem_418 le_rfl q)
end
theorem abs_eq_lem_1510 (g : PolynomialRingsNs712 F) (R : ℕ) : R ≤ F R := (IsIdealAbsExistsPred le_rfl).trans (g.le R)
theorem polynomial_rings_le_lem_384 (g : PolynomialRingsNs712 F) (i R : ℕ) : R ≤ F^[i] R := Function.id_le_iterate_of_id_le (abs_eq_lem_1510 g) i R
theorem artin_galois_le_lem_1066 (g : PolynomialRingsNs712 F) (i R : ℕ) : A (9 * i) R ≤ F^[i] R := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply', mul_add, add_comm, ← core_arithmetic_le_lem_2860]; exact (g.le _).trans (g.mono h)
theorem core_arithmetic_eq_zero_lem_8 (g : PolynomialRingsNs712 F) {i : ℕ} (h : a ≤ A j (F^[i] R)) (l : j ≤ 450 := by decide) (l' : i ≤ 49 := by decide) : a ≤ IsCombinatoricsGraphLePred60 F R :=
  (up h l).trans ((artin_galois_le_lem_1066 g 50 _).trans ((Function.iterate_add_apply F 50 i R).ge.trans
    (Function.monotone_iterate_of_id_le (abs_eq_lem_1510 g) (by omega) R)))
theorem matrix_le_lem_198 {K β : Type} [Field K] [MatrixLinearNs44 K β] {z : β} (h : IsArtinGaloisEqPred1018 K R z) (l : R ≤ R') : IsArtinGaloisEqPred1018 K R' z := fun i => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (h i) l
theorem combinatorics_graph_le_lem_3198 {σ τ : Type} {α : Matrix σ τ ℚ} (h : MatrixLinearNs1734 R α) (l : R ≤ R') : MatrixLinearNs1734 R' α := fun i k => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (h i k) l
theorem matrix_linear_le_lem_2262 (h : ArtinGaloisNs818 D R) (l : R ≤ R') : ArtinGaloisNs818 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i k m => (h.2.1.2 i k m).trans (Nat.cast_le.2 l)⟩, matrix_le_lem_198 h.2.2 l⟩
theorem artin_galois_le_lem_1416 (h : ArtinGaloisNs818 D R) : ArtinGaloisNs2270.MatrixLinearNs466 D R := ⟨h.2.1.1, fun i k m => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i k m))⟩
theorem abs_le_lem_2226 (h : ArtinGaloisNs2270.MatrixLinearNs466 D R) (l : R ≤ R') : ArtinGaloisNs2270.MatrixLinearNs466 D R' := ⟨h.1.trans l, fun i k m => (h.2 i k m).trans l⟩
theorem abs_le_lem_158 (h : ArtinGaloisNs2270.MatrixLinearNs466 D R) (i k) : |matrix_linear_mem_lem_2370 D.L ℤ i k| ≤ (D.n * (D.n * (R * R)) : ℕ) := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  exact s _ _ fun a => s _ (R * R) fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))
theorem bij_iff_lem {z : ℂ} (h : PolynomialRingsNs410 R z) : IsIntegral ℚ z := let ⟨P, p0, _, _, core_arithmetic_eq_zero_lem_70⟩ := h
  IsAlgebraic.isIntegral ⟨_, (Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ) Int.cast_injective).2 p0,
    (Polynomial.aeval_map_algebraMap ℚ z P).trans core_arithmetic_eq_zero_lem_70⟩
theorem finrank_le_lem_14 {z : ℂ} (h : PolynomialRingsNs410 R z) : Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) ≤ R := by
  rw [IntermediateField.adjoin.finrank (bij_iff_lem h)]
  obtain ⟨P, p0, pd, -, core_arithmetic_eq_zero_lem_70⟩ := h
  exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ z ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ)
    Int.cast_injective).2 p0) ((Polynomial.aeval_map_algebraMap ℚ z P).trans core_arithmetic_eq_zero_lem_70))).trans (Polynomial.natDegree_map_le.trans pd)
theorem poly_coeff_nat_deg_eq_lem {q : ℚ} (h : PolynomialRingsNs410 R q) : q.den ≤ R ∧ |q.num| ≤ R := (K.CoreArithmeticNs186.norm_le_lem_130 R q (K.MatrixLinearNs2644.coeff_ne_zero_lem_18 (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl
theorem mvpoly_poly_card_le_lem_2 {q : ℚ} (h : PolynomialRingsNs410 R q) : ∃ m : ℤ, (m : ℚ) = R.factorial * q ∧ |m| ≤ (R.factorial * R : ℕ) := by
  obtain ⟨e, he⟩ := Nat.dvd_factorial q.den_pos (poly_coeff_nat_deg_eq_lem h).1
  refine ⟨e * q.num, by rw [he]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm], ?_⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 (he ▸ Nat.le_mul_of_pos_left e q.den_pos)) (poly_coeff_nat_deg_eq_lem h).2 (abs_nonneg _) (Nat.cast_nonneg _)
end PureShimuraBounds.MatrixLinearNs1876
