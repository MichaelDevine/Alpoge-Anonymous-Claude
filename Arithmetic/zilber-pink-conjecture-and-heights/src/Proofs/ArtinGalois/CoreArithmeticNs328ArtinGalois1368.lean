import Proofs.CoreArithmetic.CoreArithmeticNs328CoreArithmetic1390
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticDet

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs328
open PureShimura ArtinGaloisNs2270 Matrix
open PureShimura.Top (IsMvpolyPolyMvpolyExistsPred18 ArtinGaloisNs1640)
open MatrixLinearNs2372 (artinGaloisDef_1040)
open scoped IntermediateField
section
variable (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) (U₀ : MatrixLinearNs1520 D.n) (g : ℕ)
def artinGaloisDef_1368 (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs2372.MatrixLinearNs1934 ∧ 0 < c => PureShimura.R.polynomialRingsDef_692 h.1 κ h.2
def IsCardAbsExistsPred12 := IsMvpolyPolyCardExistsPred10 fun h : False => MatrixLinearNs1270.count_2 h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def artinGaloisDef_1430 (M : ℕ) := IsMvpolyPolyCardExistsPred10 fun h : False => MatrixLinearNs1270.finrank_card_exists_lem (g := g) (M := M) (c := 1) (𝒯 := ∅) h.elim h.elim h.elim h.elim h.elim
def artinGaloisDef_592 := IsMvpolyPolyCardExistsPred10 fun h : False => MatrixLinearNs1270.artin_galois_exists_of_finrank_card_lem h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def artinGaloisDef_100 := IsMvpolyPolyCardExistsPred10 fun h : False => MatrixLinearNs1270.den h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def artinGaloisDef_764 := IsMvpolyPolyCardExistsPred10 fun h : False => MatrixLinearNs1270.matrix_linear_eq_lem_8126 h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim
  h.elim h.elim h.elim g
def artinGaloisDef_1496 := IsMvpolyPolyCardExistsPred10 fun h : BinaryPolynomial.IsSubmoduleAbsProdEventuallyPred => h g
def artinGaloisDef_736 := IsMvpolyPolyCardExistsPred10 fun h => MatrixLinearNs1270.ArtinGaloisNs1112.matrix_linear_exists_lem_880 h g
def artinGaloisDef_742 := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs1270.IsPolyIdealAbsExistsPred S => h D g
def artinGaloisDef_1240 := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs1270.IsCardExistsPred140 => h D g
def artinGaloisDef_774 := IsMvpolyPolyCardExistsPred10 fun h => MatrixLinearNs1270.linear_recurrence_prop_lem_30 h D g
def artinGaloisDef_1224 := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs1270.CardStruct2 => h D g
def artinGaloisDef_250 := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs1270.MatrixLinearNs1156 => h D g
def artinGaloisDef_1152 := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs1270.IsPolynomialRingsIffPred => h D g
def artinGaloisDef_526 := IsMvpolyPolyCardExistsPred10 fun h : BinaryPolynomial.IsFinrankCardExistsPred12 S => h D g
def artinGaloisDef_1104 := IsMvpolyPolyCardExistsPred10 fun h => BinaryPolynomial.CoreArithmeticNs90.sum_prop_of_coeff_lem h D
def artinGaloisDef_1126 := IsMvpolyPolyCardExistsPred10 fun h : BinaryPolynomial.IsCompactCardNormExistsPred => h D
def primeDef_234 := IsMvpolyPolyCardExistsPred10 fun h : BinaryPolynomial.MatrixLinearNs986 => h D
def primeDef_84 (l : ℕ) [Fact l.Prime] := IsMvpolyPolyCardExistsPred10 fun h : False => BinaryPolynomial.SchemesCurvesNs116.core_arithmetic_prop_lem_2390 h.elim h.elim h.elim D l
def artinGaloisDef_104 := IsMvpolyPolyCardExistsPred10 fun h : False => BinaryPolynomial.SchemesCurvesNs116.finrank_log_exists_lem h.elim h.elim
def artinGaloisDef_296 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsDiscrPrimeValExistsPred S ∧ IsMvpolyPolyMvpolyExistsPred18 D => ArtinGaloisNs896.B.matrix_linear_ne_zero_lem_412 h.1 h.2
def artinGaloisDef_984 := IsMvpolyPolyCardExistsPred10 fun h : BinaryPolynomial.IsFinrankNcardAbsLePred8 S ∧ ArtinGaloisNs1640 D U₀ => h.1 D U₀ h.2
def artinGaloisDef_606 := IsMvpolyPolyCardExistsPred10 fun h : BinaryPolynomial.IsPolyDiscrFinrankExistsPred2 S ∧ ArtinGaloisNs1640 D U₀ => h.1 D U₀ h.2
def artinGaloisDef_892 := IsMvpolyPolyCardExistsPred10 fun h : BinaryPolynomial.IsFinrankNcardValLePred S ∧ ArtinGaloisNs1640 D U₀ => h.1 D U₀ h.2
def artinGaloisDef_376 := IsMvpolyPolyCardExistsPred10 fun h : BinaryPolynomial.IsMatrixLinearExistsPred560 S ∧ ArtinGaloisNs1640 D U₀ => h.1 D U₀ h.2
def artinGaloisDef_368 (c₀ : ℕ) := IsMvpolyPolyCardExistsPred10 fun h : BinaryPolynomial.TensorLiouvilleNs18 => h D.n D.L (artinGaloisDef_1040 g) c₀ ⟨_, D.mem⟩
end
abbrev CoreArithmeticNs3504 (k R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ A k R, P c
abbrev MatrixLinearNs996 (R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ R, P c

variable {x u v a b j R : ℕ}
theorem artin_galois_le_lem_2522 (p : u ≤ (x + 2) ^ a) (q : v ≤ (x + 2) ^ b) : u * v ≤ (x + 2) ^ (a + b) := pow_add (x + 2) a b ▸ Nat.mul_le_mul p q
theorem artin_galois_le_lem_472 (p : u ≤ (x + 2) ^ a) (n : ℕ) : u ^ n ≤ (x + 2) ^ (a * n) := pow_mul (x + 2) a n ▸ Nat.pow_le_pow_left p n
theorem mvpoly_poly_tot_deg_eq_lem_10 : x ≤ (x + 2) ^ 1 := by rw [pow_one]; omega
theorem mvpoly_poly_tot_deg_eq_lem_16 (a : ℕ) : a ≤ (x + 2) ^ a := (Nat.lt_pow_self (by omega)).le
theorem sumDef_204 (p : u ≤ (x + 2) ^ a) (q : v ≤ (x + 2) ^ b) : u + v ≤ (x + 2) ^ (a + b + 1) := by
  have := p.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := q.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ]; nlinarith
theorem IsPolynomialRingsExistsPred10 (p : a ≤ A j R) : a.primeFactors.card ≤ A j R := ((Finset.card_le_card fun _ h => Finset.mem_Icc.2
  ⟨Nat.pos_of_mem_primeFactors h, Nat.le_of_mem_primeFactors h⟩).trans_eq (by simp)).trans p
theorem matrix_linear_exists_lem {z : ℂ} {n : ℕ} (h : IsPrimitiveRoot z n) (p : 0 < n) : Module.finrank ℚ ℚ⟮z⟯ ≤ n := by
  rw [IntermediateField.adjoin.finrank (h.isIntegral p).tower_top]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z (p := Polynomial.X ^ n - Polynomial.C 1) (by simp [h.pow_eq_one]))
    (Polynomial.X_pow_sub_C_ne_zero p 1)).trans_eq Polynomial.natDegree_X_pow_sub_C
theorem det_le_lem_16 {D : PolynomialRingsNs280} (B : ContainsSpecialLinear R) (s : MatrixLinearNs466 D R) : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ≤ A 9 R := by
  have n := s.1
  have e : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => by rw [Int.abs_eq_natAbs]; exact_mod_cast s.2 i j k
  have := det_le (A := matrix_linear_mem_lem_2370 D.L ℤ) (abv := AbsoluteValue.abs) (x := (D.n * (D.n * (R * R)) : ℕ)) fun i j => by
    show |∑ a, ∑ b, D.L.c i a b * D.L.c j b a| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((D.n * (R * R) : ℕ) : ℤ) fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((R * R : ℕ) : ℤ) fun b _ => ?_).trans_eq
        (by simp))).trans_eq (by simp))
    rw [abs_mul, Nat.cast_mul]
    exact mul_le_mul (e _ _ _) (e _ _ _) (abs_nonneg _) (Nat.cast_nonneg _)
  rw [Fintype.card_fin, AbsoluteValue.abs_apply, Int.abs_eq_natAbs, nsmul_eq_mul] at this
  exact (show _ ≤ D.n.factorial * (D.n * (D.n * (R * R))) ^ D.n by exact_mod_cast this).trans
    (core_arithmetic_le_lem_90 B (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B (IsIdealAbsExistsPred n)) (tensorPower B (core_arithmetic_le_lem_90 B (IsIdealAbsExistsPred n) (core_arithmetic_le_lem_90 B (IsIdealAbsExistsPred n) (core_arithmetic_le_lem_90 B (IsIdealAbsExistsPred le_rfl) (IsIdealAbsExistsPred le_rfl)))) (IsIdealAbsExistsPred n)))
theorem matrix_mem_of_det_lem {D : PolynomialRingsNs280} {Γ : Subring ℚ} (h : (((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs : ℕ) : ℚ)⁻¹ ∈ Γ) : (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ ∈ Γ.matrix := fun i j => by
  have e : matrix_linear_mem_lem_2370 D.L ℚ = (Int.castRingHom ℚ).mapMatrix (matrix_linear_mem_lem_2370 D.L ℤ) := by ext; simp [matrix_linear_mem_lem_2370]
  rw [inv_def, Ring.inverse_eq_inv', e, ← RingHom.map_det, ← RingHom.map_adjugate]
  refine Γ.mul_mem ?_ (intCast_mem Γ _)
  rw [Nat.cast_natAbs] at h
  rcases abs_choice (matrix_linear_mem_lem_2370 D.L ℤ).det with o | o <;> rw [o] at h
  · exact h
  · rw [Int.cast_neg, inv_neg] at h; exact neg_mem_iff.1 h
end PureShimuraBounds.CoreArithmeticNs328
