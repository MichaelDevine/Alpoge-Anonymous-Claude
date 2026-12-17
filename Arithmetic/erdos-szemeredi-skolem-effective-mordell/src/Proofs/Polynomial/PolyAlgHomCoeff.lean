module
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq4

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 Polynomial
open scoped Polynomial.Bivariate

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}

theorem aux_lem_29478 {a : R.algHomComapDef_15} (ha : R.aux_sym_10811 a ≠ 0) : IsUnit a := by
  have hle : R.valuationDef (algebraMap k L a) ≤ 1 := aux_iff_lem_1694.1 a.2
  have hlt : ¬ R.valuationDef (algebraMap k L a) < 1 := by
    rw [← alg_hom_iff_lem_69 a.2, aux_eq_lem_3715]
    exact ha
  have h1 : R.valuationDef (algebraMap k L a) = 1 := le_antisymm hle (not_lt.1 hlt)
  have ha0 : (a : k) ≠ 0 := fun h => by
    rw [h, map_zero, map_zero] at h1
    exact zero_ne_one h1
  have hinv : (a : k)⁻¹ ∈ R.algHomComapDef_15 := by
    rw [ValuationSubring.mem_comap, aux_iff_lem_1694, map_inv₀, map_inv₀, h1, inv_one]
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem alg_hom_eq_of_coeff_lem {P : F[X][Y]} (hP : ∀ j i, algebraMap F L ((P.coeff j).coeff i) ∈ R.W) :
    ∃ P' : R.algHomComapDef_15[X][Y], P'.map (mapRingHom (algebraMap R.algHomComapDef_15 k)) = P.map (mapRingHom (algebraMap F k)) := by
  refine poly_alg_hom_eq_of_coeff_lem_2 fun j i => ?_
  rw [coeff_map, coe_mapRingHom, coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact hP j i

omit [Algebra F L] [IsScalarTower F k L] in
theorem alg_hom_coeff_eq_of_poly_lem {P : F[X][Y]} {P' : R.algHomComapDef_15[X][Y]}
    (h : P'.map (mapRingHom (algebraMap R.algHomComapDef_15 k)) = P.map (mapRingHom (algebraMap F k))) (j i : ℕ) :
    ((P'.map (mapRingHom R.aux_sym_10811)).coeff j).coeff i = R.auxDef_8635 (algebraMap F k ((P.coeff j).coeff i)) := by
  have e := congrArg (fun Q : k[X][Y] => (Q.coeff j).coeff i) h
  simp only [coeff_map, coe_mapRingHom] at e
  rw [coeff_map, coe_mapRingHom, coeff_map, ← e]
  exact (aux_eq_lem_3715 _).symm

theorem alg_hom_eq_of_poly_lem_10 {P : F[X][Y]} {P' : R.algHomComapDef_15[X][Y]}
    (h : P'.map (mapRingHom (algebraMap R.algHomComapDef_15 k)) = P.map (mapRingHom (algebraMap F k))) (x y : K) :
    algebraMap K L (aevalAeval x y P) = aevalAeval (algebraMap K L x) (algebraMap K L y) P' := by
  rw [alg_hom_eq_of_poly_lem_7, ← alg_hom_of_poly_lem_10 (B := k), ← h, alg_hom_of_poly_lem_10]

end AuxNs353

end aux_sym_5167.aux_sym_3096
