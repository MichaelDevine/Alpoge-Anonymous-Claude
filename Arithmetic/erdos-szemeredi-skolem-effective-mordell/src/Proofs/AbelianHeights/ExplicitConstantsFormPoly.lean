import Proofs.CoreArithmetic.CoreArithmeticNs200ArtinGalois10
import Proofs.CoreArithmetic.DCoreArithmetic2294

namespace Arithmetic2.D.ExplicitConstantsForm

def Poly (y e a : ℕ) : Prop := a ≤ (y + 2) ^ e
def AbelianHeightsNs380 (y e a : ℕ) : Prop := a ≤ 2 ^ (y + 2) ^ e

variable {y e e' a b : ℕ}

theorem Poly.mono (h : Poly y e a) (he : e ≤ e') : Poly y e' a := h.trans (Nat.pow_le_pow_right (by omega) he)
theorem Poly.const (e : ℕ) (h : a ≤ 2 ^ e) : Poly y e a := h.trans (Nat.pow_le_pow_left (by omega) e)
theorem Poly.mul (h : Poly y e a) (h' : Poly y e' b) : Poly y (e + e') (a * b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm
theorem Poly.add (h : Poly y e a) (h' : Poly y e' b) : Poly y (max e e' + 1) (a + b) := by
  have h₁ : a ≤ _ := h.mono (le_max_left e e')
  have h₂ : b ≤ _ := h'.mono (le_max_right e e')
  rw [Poly, pow_succ, mul_add]
  omega
theorem Poly.core_arithmetic_prop_lem_12 (h : Poly y e a) : Poly y e (a - b) := (Nat.sub_le _ _).trans h
theorem Poly.pow (h : Poly y e a) : Poly y (e * b) (a ^ b) := (Nat.pow_le_pow_left h b).trans_eq (pow_mul _ _ _).symm
theorem Poly.core_arithmetic_eq_lem_12598 (h : Poly y e a) : AbelianHeightsNs380 y e (2 ^ a) := Nat.pow_le_pow_right two_pos h
theorem Poly.polynomialRingsDef_1234 (h : Poly y e a) : AbelianHeightsNs380 y e a := Nat.lt_two_pow_self.le.trans h.core_arithmetic_eq_lem_12598
theorem AbelianHeightsNs380.mono (h : AbelianHeightsNs380 y e a) (he : e ≤ e') : AbelianHeightsNs380 y e' a := h.trans (Poly.core_arithmetic_eq_lem_12598 (Poly.mono le_rfl he))
theorem AbelianHeightsNs380.mul (h : AbelianHeightsNs380 y e a) (h' : AbelianHeightsNs380 y e' b) : AbelianHeightsNs380 y (max e e' + 1) (a * b) :=
  ((Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm).trans (Poly.add (y := y) le_rfl le_rfl).core_arithmetic_eq_lem_12598
theorem AbelianHeightsNs380.add (h : AbelianHeightsNs380 y e a) (h' : AbelianHeightsNs380 y e' b) : AbelianHeightsNs380 y (max e e' + 1) (a + b) :=
  have two : ∀ e, 2 ≤ 2 ^ (y + 2) ^ e := fun e => Nat.le_self_pow (by positivity) 2
  ((Nat.add_le_add h h').trans (Nat.add_le_mul (two e) (two e'))).trans (AbelianHeightsNs380.mul (y := y) le_rfl le_rfl)
theorem AbelianHeightsNs380.core_arithmetic_prop_lem_12 (h : AbelianHeightsNs380 y e a) : AbelianHeightsNs380 y e (a - b) := (Nat.sub_le _ _).trans h
theorem AbelianHeightsNs380.pow (h : AbelianHeightsNs380 y e a) (h' : Poly y e' b) : AbelianHeightsNs380 y (e + e') (a ^ b) :=
  ((Nat.pow_le_pow_left h b).trans_eq (pow_mul _ _ _).symm).trans (Poly.mul (y := y) le_rfl h').core_arithmetic_eq_lem_12598
theorem AbelianHeightsNs380.factorial_2 (h : Poly y e a) : AbelianHeightsNs380 y (e + e) a.factorial := (Nat.factorial_le_pow a).trans (h.polynomialRingsDef_1234.pow h)

theorem abelian_heights_le_lem_322 (a N d : ℕ) :
    ComplexAnalyticNs58 CoreArithmeticNs200.artinGaloisDef_10 blockSize (coreArithmeticDef_2850 IsAbelianHeightsLePred40) a N d ≤ 2 ^ (a + N + d + 2) ^ 16000 := by
  have var : ∀ {x}, x ≤ a + N + d → Poly (a + N + d) 1 x := fun h => by rw [Poly, pow_one]; omega
  have ha := var (x := a) (by omega)
  have hN := var (x := N) (by omega)
  have hd := var (x := d) (by omega)
  have matrix_linear_eq_lem_13958 := ha.polynomialRingsDef_1234
  have coreArithmeticDef_782 := hN.polynomialRingsDef_1234
  have core_arithmetic_exists_lem_920 := hd.polynomialRingsDef_1234
  generalize a + N + d = y at ha hN hd matrix_linear_eq_lem_13958 coreArithmeticDef_782 core_arithmetic_exists_lem_920 ⊢
  have h : Poly y 190 (blockSize (polynomialRingsDef_92 a N d)) ∧ AbelianHeightsNs380 y 100 (coreArithmeticDef_2850 IsAbelianHeightsLePred40 a N d) := by
    delta blockSize cRel normFormConstant primitiveElementConstant polynomialRingsDef_92 polynomialRingsDef_192 coreArithmeticDef_2850 wittSubspaceDef_410 IsAbelianHeightsLePred62 IsCombinatoricsGraphLePred84 mvpolyPolyInjDef_10 matrixLinearDef_1178 mvpolyPolyDef_704 abelianHeightsDef_626
      combinatoricsGraphDef_424 IsAbelianHeightsLePred40 combinatoricsGraphDef_468 combinatoricsGraphDef_656 matrixLinearDef_1194 polynomialRingsDef_742 polynomialRingsDef_518 matrixDef_812
      polynomial_rings_ne_zero_lem_12 MatrixLinearNs1090
    refine ⟨?_, ?_⟩
    all_goals
      first | with_reducible apply Poly.mono | with_reducible apply AbelianHeightsNs380.mono
      case h =>
        repeat' with_reducible first
          | assumption | apply Poly.add | apply Poly.mul | apply Poly.core_arithmetic_prop_lem_12 | apply Poly.pow | apply AbelianHeightsNs380.add
          | apply AbelianHeightsNs380.mul | apply AbelianHeightsNs380.core_arithmetic_prop_lem_12 | apply AbelianHeightsNs380.pow | apply AbelianHeightsNs380.factorial_2 | apply Poly.polynomialRingsDef_1234
          | exact Poly.const 1 (by decide) | exact Poly.const 3 (by decide) | exact Poly.const 7 (by decide)
      decide
  have hB : AbelianHeightsNs380 y _ (CoreArithmeticNs200.artinGaloisDef_10 (blockSize (polynomialRingsDef_92 a N d))) := (h.1.add (Poly.const 1 le_rfl)).pow.core_arithmetic_eq_lem_12598
  have one : AbelianHeightsNs380 y 1 1 := (Poly.const 1 one_le_two).polynomialRingsDef_1234
  exact (h.2.mul ((hB.add ((hB.add one).mul h.1.polynomialRingsDef_1234)).add one)).mono (by norm_num)

end Arithmetic2.D.ExplicitConstantsForm

namespace Arithmetic2.D

theorem abelian_heights_le_lem_1160 : IsPolynomialRingsEqPred228 fun a N d => 2 ^ (a + N + d + 2) ^ 16000 :=
  fun a N d F _ _ hF G α β lam hD s t hst =>
    (polynomial_rings_prop_lem_1460 CoreArithmeticNs200.core_arithmetic_eq_lem_12952 core_arithmetic_prop_lem_326 (core_arithmetic_eq_lem_9600 finrank_le_lem_106) core_arithmetic_eq_lem_774 witt_subspace_le_lem_786 a N d F hF G α β lam hD s t
      hst).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ExplicitConstantsForm.abelian_heights_le_lem_322 a N d)) (by
        have h₀ : ∀ x : F, 0 ≤ AbcStatement.ht x := fun x => div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
        have h₁ : 0 ≤ suppCoeffSumDef G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h₀ _
        have h₂ : 0 ≤ hP_2 lam := Finset.sum_nonneg fun _ _ => h₀ _
        have h₃ : 1 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := WittSubspaceNs70.discr_abs_le_lem_18 F
        linarith [h₀ α, h₀ β]))

end Arithmetic2.D
