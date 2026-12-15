import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1530
open ArtinGaloisNs1868.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem core_arithmetic_iff_lem_6 {D : CoreArithmeticNs1746 k F} {P : CoreArithmeticNs226 k F} {x : F} (hx : x ∈ matrixDef_200 D) :
    x ∉ matrixDef_200 (D - IsConvexMeasureExistsPred2 P) ↔ P.1 x = WithZero.exp (D P) := ⟨matrix_linear_eq_lem_12646 hx, matrix_linear_prop_lem_816⟩

theorem artin_galois_ne_zero_of_val_lem {P : CoreArithmeticNs226 k F} {x : F} {n : ℤ} (h : P.1 x = WithZero.exp n) : P.nat_deg_exists_lem x = -n := matrix_linear_eq_lem_5016 h

theorem core_arithmetic_ne_zero_lem_280 {P : CoreArithmeticNs226 k F} {x : F} {n : ℤ} (h : P.1 x = WithZero.exp n) : x ≠ 0 := by
  rintro rfl; simp only [map_zero] at h; exact WithZero.exp_ne_zero h.symm

theorem sum_prod_ne_zero_lem_10 {P : CoreArithmeticNs226 k F} {x y : F} (x0 : x ≠ 0) (sumDef_200 : y ≠ 0) : P.nat_deg_exists_lem (y / x) = P.nat_deg_exists_lem y - P.nat_deg_exists_lem x := by
  rw [div_eq_mul_inv, P.artin_galois_ne_zero_lem_4 sumDef_200 (inv_ne_zero x0), show x⁻¹ = x ^ (-1 : ℤ) by simp, P.artin_galois_eq_zero_lem_668]; ring

variable [IsAlgClosed k] [CoreArithmeticNs2252 k F]

theorem core_arithmetic_eq_lem_6764 {D : CoreArithmeticNs1746 k F} {x y : F} (hx : x ∈ matrixDef_200 D) (hy : y ∈ matrixDef_200 D) (x0 : x ≠ 0) (sumDef_200 : y ≠ 0)
    (h : ∀ P, P.1 x = WithZero.exp (D P) ∨ P.1 y = WithZero.exp (D P)) :
    (val_iff_lem_160 k (y / x))⁻ = val_iff_lem_160 k x + D := by
  ext P
  have ex := (artin_galois_iff_lem_798 x0).1 hx P
  have mvpolyPolyMvpolyDef_202 := (artin_galois_iff_lem_798 sumDef_200).1 hy P
  have e : P.nat_deg_exists_lem (y / x) = P.nat_deg_exists_lem y - P.nat_deg_exists_lem x := by
    rw [div_eq_mul_inv, P.artin_galois_ne_zero_lem_4 sumDef_200 (inv_ne_zero x0), show x⁻¹ = x ^ (-1 : ℤ) by simp, P.artin_galois_eq_zero_lem_668]; ring
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.add_apply, supp_eq_lem_4, supp_eq_lem_4, e,
    Finsupp.zero_apply]
  rcases h P with h | h
  · rw [artin_galois_ne_zero_of_val_lem h]; omega
  · rw [artin_galois_ne_zero_of_val_lem h]; omega

end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1530
