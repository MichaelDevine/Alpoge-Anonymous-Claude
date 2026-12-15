module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618VecCoeffNatDeg
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic160

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.ArtinGaloisNs1896.ArtinGaloisNs2712
open PlacedTensorLiouville Polynomial
open AnalyticZeroFree.CoreArithmeticVecNs (mvpolyPolySuppDef_44 sumDef_36 sum_mem_lem_1612 nat_deg_sum_le_lem_4 sum_eq_lem_2398 coeff_eq_lem_706 coeff_eq_lem_840 nat_deg_sum_prod_le_lem_6 nat_deg_sum_prod_le_lem_4 core_arithmetic_eq_lem_25740 abs_sum_prod_mem_lem_4 sum_prod_mem_lem_242 coprime_ne_zero_lem_4 core_arithmetic_dvd_lem_8 core_arithmetic_eq_zero_of_coprime_sum_lem_2)

section IsMonoLtPred
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ} (E : h.ArtinGaloisNs1830 k) (s : Fin k → ℕ)
  (e : ℕ)

def coreArithmeticDef_1212 (v : Fin k) (a : Fin 2) : L × L := (E.g v a 0, E.g v a 1)

def IsMatrixCoeffSumLePred2 : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) L := fun r c =>
  Sum.elim (fun j : Fin e => (sumProdDef_20 E s * X ^ (j : ℕ)).coeff r)
    (fun p => (mvpolyPolySuppDef_44 s e (coreArithmeticDef_1212 E) p).coeff r) c

theorem sum_prod_eq_lem_144 : sumProdDef_20 E s = ∏ v, IsNatDegLePred6 (coreArithmeticDef_1212 E v 0) ^ s v := rfl

theorem sum_eq_lem_850 (r : Fin (e + ∑ v, s v)) (j : Fin e) :
    IsMatrixCoeffSumLePred2 E s e r (Sum.inl j) = ConvexMeasureNs2026.matrixCoeffDef_6 (sumProdDef_20 E s) e (e + ∑ v, s v) r j := rfl

theorem coeff_eq_of_sum_lem (r : Fin (e + ∑ v, s v)) (p : Σ v, Fin (s v)) :
    IsMatrixCoeffSumLePred2 E s e r (Sum.inr p) = (mvpolyPolySuppDef_44 s e (coreArithmeticDef_1212 E) p).coeff r := rfl

theorem sum_eq_lem_2382 (x : Fin e ⊕ (Σ v, Fin (s v)) → h.W.M.W) :
    arithmeticAction h.W.M.W (IsMatrixCoeffSumLePred2 E s e) x =
      arithmeticAction h.W.M.W (ConvexMeasureNs2026.matrixCoeffDef_6 (sumProdDef_20 E s) e (e + ∑ v, s v)) (fun j => x (Sum.inl j)) +
        ∑ p, IsCoeffNatDegLtPred (e + ∑ v, s v) (mvpolyPolySuppDef_44 s e (coreArithmeticDef_1212 E) p) (x (Sum.inr p)) := by
  funext r
  simp only [matrix_sum_iff_lem_12, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, IsCoeffNatDegLtPred, sum_eq_lem_850, coeff_eq_of_sum_lem]

end IsMonoLtPred

end AnalyticZeroFree.Field.ArtinGaloisNs1896.ArtinGaloisNs2712
