import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4
import Proofs.Derivation.DerivationKaehlerLinearMapEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.V.AuxNs6003

open Polynomial

noncomputable section

variable {aux_sym_1797 : Type} [Field aux_sym_1797]

theorem alg_hom_eq_of_derivation_localization_lem (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (M : Submonoid A) [IsLocalization M B]
    (D : Derivation R A A) :
    ∃ φ : B →+ B, (∀ a : A, φ (algebraMap A B a) = algebraMap A B (D a)) ∧
      ∀ x y : B, φ (x * y) = x * φ y + y * φ x := by
  obtain ⟨D', hD', -⟩ := aux_sym_8266.G.aux_lem_28559 R A B M D
  exact ⟨D'.toLinearMap.toAddMonoidHom, hD', fun x y => by simp⟩

theorem poly_alg_hom_eq_of_derivation_lem (D : Derivation ℤ aux_sym_1797[X] aux_sym_1797[X]) :
    ∃ φ : RatFunc aux_sym_1797 →+ RatFunc aux_sym_1797,
      (∀ a : aux_sym_1797[X], φ (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) a) = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (D a)) ∧
      ∀ x y : RatFunc aux_sym_1797, φ (x * y) = x * φ y + y * φ x :=
  @alg_hom_eq_of_derivation_localization_lem ℤ aux_sym_1797[X] (RatFunc aux_sym_1797) _ _ _ _ (Ring.toIntAlgebra _) _ _ (nonZeroDivisors aux_sym_1797[X]) _ D

def aux_decl_622 (φ : RatFunc aux_sym_1797 →+ RatFunc aux_sym_1797) (h : ∀ a b, φ (a * b) = a * φ b + b * φ a) :
    Derivation ℤ (RatFunc aux_sym_1797) (RatFunc aux_sym_1797) where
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

def aux_sym_3501 : Derivation ℤ (RatFunc aux_sym_1797) (RatFunc aux_sym_1797) :=
  aux_decl_622 (poly_alg_hom_eq_of_derivation_lem ((derivative' (R := aux_sym_1797)).restrictScalars ℤ)).choose
    (poly_alg_hom_eq_of_derivation_lem ((derivative' (R := aux_sym_1797)).restrictScalars ℤ)).choose_spec.2

theorem poly_alg_hom_eq_lem_34 (p : aux_sym_1797[X]) :
    aux_sym_3501 (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) p) = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative p) :=
  (poly_alg_hom_eq_of_derivation_lem ((derivative' (R := aux_sym_1797)).restrictScalars ℤ)).choose_spec.1 p

def aux_sym_2935 (δ : Derivation ℤ aux_sym_1797 aux_sym_1797) : Derivation ℤ aux_sym_1797[X] aux_sym_1797[X] :=
  @Differential.mapCoeffs aux_sym_1797 _ ⟨δ⟩

theorem coeff_eq_of_derivation_poly_lem_2 (δ : Derivation ℤ aux_sym_1797 aux_sym_1797) (p : aux_sym_1797[X]) (i : ℕ) :
    (aux_sym_2935 δ p).coeff i = δ (p.coeff i) :=
  @Differential.coeff_mapCoeffs aux_sym_1797 _ ⟨δ⟩ p i

def aux_decl_190 (δ : Derivation ℤ aux_sym_1797 aux_sym_1797) : Derivation ℤ (RatFunc aux_sym_1797) (RatFunc aux_sym_1797) :=
  aux_decl_622 (poly_alg_hom_eq_of_derivation_lem (aux_sym_2935 δ)).choose (poly_alg_hom_eq_of_derivation_lem (aux_sym_2935 δ)).choose_spec.2

theorem poly_alg_hom_eq_of_derivation_lem_2 (δ : Derivation ℤ aux_sym_1797 aux_sym_1797) (p : aux_sym_1797[X]) :
    aux_decl_190 δ (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) p) = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (aux_sym_2935 δ p) :=
  (poly_alg_hom_eq_of_derivation_lem (aux_sym_2935 δ)).choose_spec.1 p

theorem aux_sym_6773 (c : aux_sym_1797) :
    algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (Polynomial.C c) = algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem aux_eq_lem_7376 : aux_sym_3501 (RatFunc.X : RatFunc aux_sym_1797) = 1 := by
  rw [← RatFunc.algebraMap_X, poly_alg_hom_eq_lem_34, derivative_X, map_one]

theorem alg_hom_eq_zero_lem_5 (c : aux_sym_1797) : aux_sym_3501 (algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c) = 0 := by
  rw [← aux_sym_6773, poly_alg_hom_eq_lem_34, derivative_C, map_zero]

theorem eq_zero_of_derivation_lem_72 (δ : Derivation ℤ aux_sym_1797 aux_sym_1797) : aux_decl_190 δ (RatFunc.X : RatFunc aux_sym_1797) = 0 := by
  have h : aux_sym_2935 δ (X : aux_sym_1797[X]) = 0 := by
    ext i; rw [coeff_eq_of_derivation_poly_lem_2, coeff_X]; split_ifs <;> simp
  rw [← RatFunc.algebraMap_X, poly_alg_hom_eq_of_derivation_lem_2, h, map_zero]

theorem alg_hom_eq_of_derivation_lem_24 (δ : Derivation ℤ aux_sym_1797 aux_sym_1797) (c : aux_sym_1797) :
    aux_decl_190 δ (algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c) = algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (δ c) := by
  have h : aux_sym_2935 δ (Polynomial.C c) = Polynomial.C (δ c) := by
    ext i; rw [coeff_eq_of_derivation_poly_lem_2, coeff_C, coeff_C]; split_ifs <;> simp
  rw [← aux_sym_6773, poly_alg_hom_eq_of_derivation_lem_2, h, aux_sym_6773]

theorem eq_of_derivation_poly_lem_2 (δ : Derivation ℤ aux_sym_1797 aux_sym_1797) (p : aux_sym_1797[X]) :
    derivative (aux_sym_2935 δ p) = aux_sym_2935 δ (derivative p) := by
  ext i
  rw [coeff_derivative, coeff_eq_of_derivation_poly_lem_2, coeff_eq_of_derivation_poly_lem_2, coeff_derivative, Derivation.leibniz]
  have h : δ ((i : aux_sym_1797) + 1) = 0 := by
    rw [← Nat.cast_succ]; exact δ.map_natCast _
  rw [h, smul_zero, zero_add, smul_eq_mul, mul_comm]

theorem aux_lem_290 (δ : Derivation ℤ aux_sym_1797 aux_sym_1797) (z : RatFunc aux_sym_1797) : aux_sym_3501 (aux_decl_190 δ z) = aux_decl_190 δ (aux_sym_3501 z) := by
  have hC : ∀ a b : RatFunc aux_sym_1797, aux_sym_3501 (aux_decl_190 δ (a * b)) - aux_decl_190 δ (aux_sym_3501 (a * b)) =
      a * (aux_sym_3501 (aux_decl_190 δ b) - aux_decl_190 δ (aux_sym_3501 b)) + b * (aux_sym_3501 (aux_decl_190 δ a) - aux_decl_190 δ (aux_sym_3501 a)) := by
    intro a b
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    ring
  have hP : ∀ p : aux_sym_1797[X], aux_sym_3501 (aux_decl_190 δ (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) p)) -
      aux_decl_190 δ (aux_sym_3501 (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) p)) = 0 := by
    intro p
    rw [poly_alg_hom_eq_of_derivation_lem_2, poly_alg_hom_eq_lem_34, poly_alg_hom_eq_lem_34, poly_alg_hom_eq_of_derivation_lem_2, eq_of_derivation_poly_lem_2, sub_self]
  have hd : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hz : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) z.num = z * algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) z.denom :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have h := hC z (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) z.denom)
  rw [← hz, hP, hP, mul_zero, zero_add] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hd)

theorem aux_sym_730 (z : RatFunc aux_sym_1797) : aux_sym_8266.polyAlgHomDef z = aux_sym_3501 z := by
  have hd : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hz : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) z.num = z * algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) z.denom :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have h := congrArg aux_sym_3501 hz
  rw [Derivation.leibniz, poly_alg_hom_eq_lem_34, poly_alg_hom_eq_lem_34, smul_eq_mul, smul_eq_mul] at h
  rw [aux_sym_8266.polyAlgHomDef, map_sub, map_mul, map_mul, div_eq_iff (pow_ne_zero 2 hd)]
  linear_combination (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) z.denom) * h -
    (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative z.denom)) * hz

theorem alg_hom_eq_lem_292 [CharZero aux_sym_1797] (z : RatFunc aux_sym_1797) (hz : aux_sym_3501 z = 0) :
    ∃ c : aux_sym_1797, z = algebraMap aux_sym_1797 (RatFunc aux_sym_1797) c := by
  by_cases h_step_18726 : z = 0
  · exact ⟨0, by rw [h_step_18726, map_zero]⟩
  have h_step_30978 : z.num ≠ 0 := fun h => h_step_18726 (RatFunc.num_eq_zero_iff.mp h)
  rw [← aux_sym_730, aux_sym_8266.polyAlgHomDef, div_eq_zero_iff] at hz
  have h1 : derivative z.num * z.denom - z.num * derivative z.denom = 0 := by
    rcases hz with h | h
    · exact (map_eq_zero_iff _ (RatFunc.algebraMap_injective aux_sym_1797)).mp h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h)
        (RatFunc.algebraMap_ne_zero z.denom_ne_zero)
  have h_step_45989 : derivative z.num = 0 := by
    by_contra aux_sym_8036
    have hdvd : z.num ∣ derivative z.num :=
      (RatFunc.isCoprime_num_denom z).dvd_of_dvd_mul_right ⟨derivative z.denom, sub_eq_zero.mp h1⟩
    have hle := natDegree_le_of_dvd hdvd aux_sym_8036
    have aux_sym_8921 : z.num.natDegree ≠ 0 := fun h0 => aux_sym_8036 (by rw [eq_C_of_natDegree_eq_zero h0]; simp)
    exact absurd (natDegree_derivative_lt aux_sym_8921) (not_lt.mpr hle)
  have h_step_33510 : derivative z.denom = 0 := by
    rw [h_step_45989, zero_mul, zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left h_step_30978
  obtain ⟨a, ha⟩ : ∃ a, z.num = Polynomial.C a := ⟨_, eq_C_of_derivative_eq_zero h_step_45989⟩
  obtain ⟨b, hb⟩ : ∃ b, z.denom = Polynomial.C b := ⟨_, eq_C_of_derivative_eq_zero h_step_33510⟩
  refine ⟨a / b, ?_⟩
  rw [← RatFunc.num_div_denom z, ha, hb, aux_sym_6773, aux_sym_6773, map_div₀]

end

end aux_sym_8266.V.AuxNs6003
