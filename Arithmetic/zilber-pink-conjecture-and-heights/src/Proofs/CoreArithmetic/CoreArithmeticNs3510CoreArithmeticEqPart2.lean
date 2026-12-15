import Mathlib
import Proofs.AbelianHeights.VAbs186
import Proofs.SchemesCurves.AbelianHeightsNs60SchemesCurvesEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.V.CoreArithmeticNs3510

open Polynomial

noncomputable section

variable {towerBound : Type} [Field towerBound]

theorem core_arithmetic_eq_lem_506 (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (M : Submonoid A) [IsLocalization M B]
    (D : Derivation R A A) :
    ∃ φ : B →+ B, (∀ a : A, φ (algebraMap A B a) = algebraMap A B (D a)) ∧
      ∀ x y : B, φ (x * y) = x * φ y + y * φ x := by
  obtain ⟨D', hD', -⟩ := AbelianHeightsNs446.G.schemes_curves_eq_lem_3456 R A B M D
  exact ⟨D'.toLinearMap.toAddMonoidHom, hD', fun x y => by simp⟩

theorem core_arithmetic_eq_lem_6968 (D : Derivation ℤ towerBound[X] towerBound[X]) :
    ∃ φ : RatFunc towerBound →+ RatFunc towerBound,
      (∀ a : towerBound[X], φ (algebraMap towerBound[X] (RatFunc towerBound) a) = algebraMap towerBound[X] (RatFunc towerBound) (D a)) ∧
      ∀ x y : RatFunc towerBound, φ (x * y) = x * φ y + y * φ x :=
  @core_arithmetic_eq_lem_506 ℤ towerBound[X] (RatFunc towerBound) _ _ _ _ (Ring.toIntAlgebra _) _ _ (nonZeroDivisors towerBound[X]) _ D

def coreArithmeticDef_920 (φ : RatFunc towerBound →+ RatFunc towerBound) (h : ∀ a b, φ (a * b) = a * φ b + b * φ a) :
    Derivation ℤ (RatFunc towerBound) (RatFunc towerBound) where
  toFun := φ
  map_add' := φ.map_add
  map_smul' n z := by
    rw [RingHom.id_apply, Algebra.smul_def, eq_intCast, ← zsmul_eq_mul]
    exact map_zsmul φ n z
  map_one_eq_zero' := by
    have h1 := h 1 1
    simp only [mul_one, one_mul] at h1
    change φ 1 = 0
    linear_combination -h1
  leibniz' a b := by
    change φ (a * b) = a * φ b + b * φ a
    exact h a b

def derivDef_58 : Derivation ℤ (RatFunc towerBound) (RatFunc towerBound) :=
  coreArithmeticDef_920 (core_arithmetic_eq_lem_6968 ((derivative' (R := towerBound)).restrictScalars ℤ)).choose
    (core_arithmetic_eq_lem_6968 ((derivative' (R := towerBound)).restrictScalars ℤ)).choose_spec.2

theorem deriv_eq_lem_412 (p : towerBound[X]) :
    derivDef_58 (algebraMap towerBound[X] (RatFunc towerBound) p) = algebraMap towerBound[X] (RatFunc towerBound) (derivative p) :=
  (core_arithmetic_eq_lem_6968 ((derivative' (R := towerBound)).restrictScalars ℤ)).choose_spec.1 p

def coeffDef_30 (δ : Derivation ℤ towerBound towerBound) : Derivation ℤ towerBound[X] towerBound[X] :=
  @Differential.mapCoeffs towerBound _ ⟨δ⟩

theorem coeff_eq_lem_202 (δ : Derivation ℤ towerBound towerBound) (p : towerBound[X]) (i : ℕ) :
    (coeffDef_30 δ p).coeff i = δ (p.coeff i) :=
  @Differential.coeff_mapCoeffs towerBound _ ⟨δ⟩ p i

def deriv_eq_zero_lem (δ : Derivation ℤ towerBound towerBound) : Derivation ℤ (RatFunc towerBound) (RatFunc towerBound) :=
  coreArithmeticDef_920 (core_arithmetic_eq_lem_6968 (coeffDef_30 δ)).choose (core_arithmetic_eq_lem_6968 (coeffDef_30 δ)).choose_spec.2

theorem core_arithmetic_eq_lem_19776 (δ : Derivation ℤ towerBound towerBound) (p : towerBound[X]) :
    deriv_eq_zero_lem δ (algebraMap towerBound[X] (RatFunc towerBound) p) = algebraMap towerBound[X] (RatFunc towerBound) (coeffDef_30 δ p) :=
  (core_arithmetic_eq_lem_6968 (coeffDef_30 δ)).choose_spec.1 p

theorem poly_eq_lem_210 (c : towerBound) :
    algebraMap towerBound[X] (RatFunc towerBound) (Polynomial.C c) = algebraMap towerBound (RatFunc towerBound) c := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem deriv_eq_zero_lem_62 : derivDef_58 (RatFunc.X : RatFunc towerBound) = 1 := by
  rw [← RatFunc.algebraMap_X, deriv_eq_lem_412, derivative_X, map_one]

theorem deriv_eq_zero_lem_24 (c : towerBound) : derivDef_58 (algebraMap towerBound (RatFunc towerBound) c) = 0 := by
  rw [← poly_eq_lem_210, deriv_eq_lem_412, derivative_C, map_zero]

theorem core_arithmetic_eq_zero_lem_690 (δ : Derivation ℤ towerBound towerBound) : deriv_eq_zero_lem δ (RatFunc.X : RatFunc towerBound) = 0 := by
  have h : coeffDef_30 δ (X : towerBound[X]) = 0 := by
    ext i; rw [coeff_eq_lem_202, coeff_X]; split_ifs <;> simp
  rw [← RatFunc.algebraMap_X, core_arithmetic_eq_lem_19776, h, map_zero]

theorem core_arithmetic_eq_lem_16474 (δ : Derivation ℤ towerBound towerBound) (c : towerBound) :
    deriv_eq_zero_lem δ (algebraMap towerBound (RatFunc towerBound) c) = algebraMap towerBound (RatFunc towerBound) (δ c) := by
  have h : coeffDef_30 δ (Polynomial.C c) = Polynomial.C (δ c) := by
    ext i; rw [coeff_eq_lem_202, coeff_C, coeff_C]; split_ifs <;> simp
  rw [← poly_eq_lem_210, core_arithmetic_eq_lem_19776, h, poly_eq_lem_210]

theorem deriv_eq_lem_92 (δ : Derivation ℤ towerBound towerBound) (p : towerBound[X]) :
    derivative (coeffDef_30 δ p) = coeffDef_30 δ (derivative p) := by
  ext i
  rw [coeff_derivative, coeff_eq_lem_202, coeff_eq_lem_202, coeff_derivative, Derivation.leibniz]
  have h : δ ((i : towerBound) + 1) = 0 := by
    rw [← Nat.cast_succ]; exact δ.map_natCast _
  rw [h, smul_zero, zero_add, smul_eq_mul, mul_comm]

theorem matrix_linear_mem_lem_14 (δ : Derivation ℤ towerBound towerBound) (z : RatFunc towerBound) : derivDef_58 (deriv_eq_zero_lem δ z) = deriv_eq_zero_lem δ (derivDef_58 z) := by
  have hC : ∀ a b : RatFunc towerBound, derivDef_58 (deriv_eq_zero_lem δ (a * b)) - deriv_eq_zero_lem δ (derivDef_58 (a * b)) =
      a * (derivDef_58 (deriv_eq_zero_lem δ b) - deriv_eq_zero_lem δ (derivDef_58 b)) + b * (derivDef_58 (deriv_eq_zero_lem δ a) - deriv_eq_zero_lem δ (derivDef_58 a)) := by
    intro a b
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    ring
  have hP : ∀ p : towerBound[X], derivDef_58 (deriv_eq_zero_lem δ (algebraMap towerBound[X] (RatFunc towerBound) p)) -
      deriv_eq_zero_lem δ (derivDef_58 (algebraMap towerBound[X] (RatFunc towerBound) p)) = 0 := by
    intro p
    rw [core_arithmetic_eq_lem_19776, deriv_eq_lem_412, deriv_eq_lem_412, core_arithmetic_eq_lem_19776, deriv_eq_lem_92, sub_self]
  have hd : algebraMap towerBound[X] (RatFunc towerBound) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hz : algebraMap towerBound[X] (RatFunc towerBound) z.num = z * algebraMap towerBound[X] (RatFunc towerBound) z.denom :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have h := hC z (algebraMap towerBound[X] (RatFunc towerBound) z.denom)
  rw [← hz, hP, hP, mul_zero, zero_add] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hd)

theorem core_arithmetic_ne_zero_lem_56 (z : RatFunc towerBound) : AbelianHeightsNs446.derivDef_24 z = derivDef_58 z := by
  have hd : algebraMap towerBound[X] (RatFunc towerBound) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hz : algebraMap towerBound[X] (RatFunc towerBound) z.num = z * algebraMap towerBound[X] (RatFunc towerBound) z.denom :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have h := congrArg derivDef_58 hz
  rw [Derivation.leibniz, deriv_eq_lem_412, deriv_eq_lem_412, smul_eq_mul, smul_eq_mul] at h
  rw [AbelianHeightsNs446.derivDef_24, map_sub, map_mul, map_mul, div_eq_iff (pow_ne_zero 2 hd)]
  linear_combination (algebraMap towerBound[X] (RatFunc towerBound) z.denom) * h -
    (algebraMap towerBound[X] (RatFunc towerBound) (derivative z.denom)) * hz

theorem core_arithmetic_eq_lem_18710 [CharZero towerBound] (z : RatFunc towerBound) (hz : derivDef_58 z = 0) :
    ∃ c : towerBound, z = algebraMap towerBound (RatFunc towerBound) c := by
  by_cases h_step_hyp_21172 : z = 0
  · exact ⟨0, by rw [h_step_hyp_21172, map_zero]⟩
  have h_step_hyp_35132 : z.num ≠ 0 := fun h => h_step_hyp_21172 (RatFunc.num_eq_zero_iff.mp h)
  rw [← core_arithmetic_ne_zero_lem_56, AbelianHeightsNs446.derivDef_24, div_eq_zero_iff] at hz
  have h1 : derivative z.num * z.denom - z.num * derivative z.denom = 0 := by
    rcases hz with h | h
    · exact (map_eq_zero_iff _ (RatFunc.algebraMap_injective towerBound)).mp h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h)
        (RatFunc.algebraMap_ne_zero z.denom_ne_zero)
  have h_mem_hyp_3568 : derivative z.num = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have hdvd : z.num ∣ derivative z.num :=
      (RatFunc.isCoprime_num_denom z).dvd_of_dvd_mul_right ⟨derivative z.denom, sub_eq_zero.mp h1⟩
    have hle := natDegree_le_of_dvd hdvd coeff_ne_zero_of_val_lem
    have IsPolyCoeffNatDegLePred6 : z.num.natDegree ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by rw [eq_C_of_natDegree_eq_zero h0]; simp)
    exact absurd (natDegree_derivative_lt IsPolyCoeffNatDegLePred6) (not_lt.mpr hle)
  have h_le_hyp_9414 : derivative z.denom = 0 := by
    rw [h_mem_hyp_3568, zero_mul, zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left h_step_hyp_35132
  obtain ⟨a, ha⟩ : ∃ a, z.num = Polynomial.C a := ⟨_, eq_C_of_derivative_eq_zero h_mem_hyp_3568⟩
  obtain ⟨b, hb⟩ : ∃ b, z.denom = Polynomial.C b := ⟨_, eq_C_of_derivative_eq_zero h_le_hyp_9414⟩
  refine ⟨a / b, ?_⟩
  rw [← RatFunc.num_div_denom z, ha, hb, poly_eq_lem_210, poly_eq_lem_210, map_div₀]

end

end AbelianHeightsNs446.V.CoreArithmeticNs3510
