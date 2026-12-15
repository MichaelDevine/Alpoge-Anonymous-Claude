module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart5

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial
open scoped Polynomial.Bivariate

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}

theorem core_arithmetic_le_lem_6002 {a : R.matrixLinearDef_1540} (ha : R.polynomialRingsDef_1218 a ≠ 0) : IsUnit a := by
  have hle : R.artinGaloisDef_2 (algebraMap k L a) ≤ 1 := val_iff_lem_396.1 a.2
  have hlt : ¬ R.artinGaloisDef_2 (algebraMap k L a) < 1 := by
    rw [← artin_galois_iff_lem_876 a.2, artin_galois_eq_zero_lem_194]
    exact ha
  have h1 : R.artinGaloisDef_2 (algebraMap k L a) = 1 := le_antisymm hle (not_lt.1 hlt)
  have ha0 : (a : k) ≠ 0 := fun h => by
    rw [h, map_zero, map_zero] at h1
    exact zero_ne_one h1
  have hinv : (a : k)⁻¹ ∈ R.matrixLinearDef_1540 := by
    rw [ValuationSubring.mem_comap, val_iff_lem_396, map_inv₀, map_inv₀, h1, inv_one]
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem mvpoly_poly_eq_lem_1646 {P : F[X][Y]} (hP : ∀ j i, algebraMap F L ((P.coeff j).coeff i) ∈ R.W) :
    ∃ P' : R.matrixLinearDef_1540[X][Y], P'.map (mapRingHom (algebraMap R.matrixLinearDef_1540 k)) = P.map (mapRingHom (algebraMap F k)) := by
  refine artin_galois_eq_of_coeff_lem_4 fun j i => ?_
  rw [coeff_map, coe_mapRingHom, coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact hP j i

omit [Algebra F L] [IsScalarTower F k L] in
theorem coeff_eq_lem_32 {P : F[X][Y]} {P' : R.matrixLinearDef_1540[X][Y]}
    (h : P'.map (mapRingHom (algebraMap R.matrixLinearDef_1540 k)) = P.map (mapRingHom (algebraMap F k))) (j i : ℕ) :
    ((P'.map (mapRingHom R.polynomialRingsDef_1218)).coeff j).coeff i = R.submoduleDef_212 (algebraMap F k ((P.coeff j).coeff i)) := by
  have e := congrArg (fun Q : k[X][Y] => (Q.coeff j).coeff i) h
  simp only [coeff_map, coe_mapRingHom] at e
  rw [coeff_map, coe_mapRingHom, coeff_map, ← e]
  exact (artin_galois_eq_zero_lem_194 _).symm

theorem core_arithmetic_eq_lem_15544 {P : F[X][Y]} {P' : R.matrixLinearDef_1540[X][Y]}
    (h : P'.map (mapRingHom (algebraMap R.matrixLinearDef_1540 k)) = P.map (mapRingHom (algebraMap F k))) (x y : K) :
    algebraMap K L (aevalAeval x y P) = aevalAeval (algebraMap K L x) (algebraMap K L y) P' := by
  rw [artin_galois_eq_lem_4080, ← artin_galois_eq_lem_8688 (B := k), ← h, artin_galois_eq_lem_8688]

end MatrixLinearNs112

end Arithmetic2.CurveReduction
