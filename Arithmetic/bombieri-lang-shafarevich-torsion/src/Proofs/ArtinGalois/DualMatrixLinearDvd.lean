module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
public import Proofs.CoreArithmetic.ArtinGaloisNs258CoeffEq752

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open scoped NNReal
open Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs258

namespace ArtinGaloisNs2006

variable {E : Type} [Field E] {g : ℕ} (u : Valuation E ℝ≥0)

def matrix_linear_dvd_of_ideal_prime_lem (P : MvPolynomial (Fin g) E) : ℝ≥0 := P.support.sup fun d => u (P.coeff d)

theorem supp_coeff_le_of_mvpoly_poly_lem_20 (P : MvPolynomial (Fin g) E) (d : Fin g →₀ ℕ) : u (P.coeff d) ≤ matrix_linear_dvd_of_ideal_prime_lem u P := by
  by_cases hd : d ∈ P.support
  · exact Finset.le_sup (f := fun d => u (P.coeff d)) hd
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le

theorem artin_galois_prop_of_mvpoly_poly_lem_386 (P : MvPolynomial (Fin g) E) :
    CoreArithmeticNs3328 u (P : MvPowerSeries (Fin g) E) (matrix_linear_dvd_of_ideal_prime_lem u P) := by
  refine ⟨fun β => by rw [MvPolynomial.coeff_coe]; exact supp_coeff_le_of_mvpoly_poly_lem_20 u P β, ?_⟩
  by_cases hP : P.support.Nonempty
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup P.support hP fun d => u (P.coeff d)
    exact ⟨d, by rw [MvPolynomial.coeff_coe]; exact hd.symm⟩
  · have h0 : P = 0 := MvPolynomial.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 hP)
    subst h0
    exact ⟨0, by simp [matrix_linear_dvd_of_ideal_prime_lem]⟩

theorem artin_galois_eq_lem_2324 {G : MvPowerSeries (Fin g) E} {a b : ℝ≥0} (ha : CoreArithmeticNs3328 u G a)
    (hb : CoreArithmeticNs3328 u G b) : a = b := by
  obtain ⟨α, hα⟩ := ha.2
  obtain ⟨β, hβ⟩ := hb.2
  refine le_antisymm ?_ ?_
  · rw [← hα]
    exact hb.1 α
  · rw [← hβ]
    exact ha.1 β

theorem artin_galois_eq_of_mvpoly_poly_lem_312 (P Q : MvPolynomial (Fin g) E) : matrix_linear_dvd_of_ideal_prime_lem u (P * Q) = matrix_linear_dvd_of_ideal_prime_lem u P * matrix_linear_dvd_of_ideal_prime_lem u Q := by
  have h1 := artin_galois_prop_of_mvpoly_poly_lem_386 u (P * Q)
  rw [MvPolynomial.coe_mul] at h1
  exact artin_galois_eq_lem_2324 u h1 (coeff_eq_lem_752 E ℝ≥0 g u _ _ _ _ (artin_galois_prop_of_mvpoly_poly_lem_386 u P) (artin_galois_prop_of_mvpoly_poly_lem_386 u Q))

theorem mvpoly_poly_coeff_eq_zero_lem_68 (P Q : MvPolynomial (Fin g) E) : matrix_linear_dvd_of_ideal_prime_lem u (P + Q) ≤ max (matrix_linear_dvd_of_ideal_prime_lem u P) (matrix_linear_dvd_of_ideal_prime_lem u Q) :=
  Finset.sup_le fun d _ => by
    rw [MvPolynomial.coeff_add]
    exact (u.map_add _ _).trans (max_le_max (supp_coeff_le_of_mvpoly_poly_lem_20 u P d) (supp_coeff_le_of_mvpoly_poly_lem_20 u Q d))

theorem mvpoly_poly_coeff_eq_zero_lem_60 {P : MvPolynomial (Fin g) E} (h : matrix_linear_dvd_of_ideal_prime_lem u P = 0) : P = 0 :=
  MvPolynomial.ext _ _ fun d => by
    rw [MvPolynomial.coeff_zero]
    have hd := supp_coeff_le_of_mvpoly_poly_lem_20 u P d
    rw [h] at hd
    exact u.zero_iff.1 (nonpos_iff_eq_zero.1 hd)

def mvpolyPolyDef_458 : Valuation (MvPolynomial (Fin g) E) ℝ≥0 where
  toFun := matrix_linear_dvd_of_ideal_prime_lem u
  map_zero' := by simp [matrix_linear_dvd_of_ideal_prime_lem]
  map_one' := by
    classical
    rw [matrix_linear_dvd_of_ideal_prime_lem, ← MvPolynomial.C_1, MvPolynomial.C_apply, MvPolynomial.support_monomial, if_neg one_ne_zero,
      Finset.sup_singleton, MvPolynomial.coeff_monomial, if_pos rfl, map_one]
  map_mul' := artin_galois_eq_of_mvpoly_poly_lem_312 u
  map_add_le_max' := mvpoly_poly_coeff_eq_zero_lem_68 u

end ArtinGaloisNs2006

open ArtinGaloisNs2006 in
public theorem mvpoly_poly_eq_lem_380 : MatrixLinearNs842 := by
  intro E F _ _ _ g T u hT hadj
  let v₀ : Valuation (MvPolynomial (Fin g) E) ℝ≥0 := mvpolyPolyDef_458 u
  have hS : nonZeroDivisors (MvPolynomial (Fin g) E) ≤ v₀.supp.primeCompl := fun x hx => by
    rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff]
    exact fun h0 => nonZeroDivisors.ne_zero hx (mvpoly_poly_coeff_eq_zero_lem_60 u h0)
  let v₁ := v₀.extendToLocalization hS (FractionRing (MvPolynomial (Fin g) E))
  let φ : F ≃ₐ[E] FractionRing (MvPolynomial (Fin g) E) :=
    (hT.aevalEquivField.trans ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv)).symm
  refine ⟨v₁.comap (φ : F →+* FractionRing (MvPolynomial (Fin g) E)), fun P => ?_⟩
  have hφ : φ (MvPolynomial.aeval T P) = algebraMap _ _ P := by
    apply φ.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    simp [φ, hT.aevalEquivField_algebraMap_apply_coe]
  show v₁ (φ (MvPolynomial.aeval T P)) = _
  rw [hφ, Valuation.extendToLocalization_apply_map_apply]
  rfl

end Arithmetic2.AbelianHeights.Dual
