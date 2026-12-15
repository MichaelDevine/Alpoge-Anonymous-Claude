module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618MatrixMatrix212

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2886

open Classical in
def matrixMatrixDef_212 {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) : OnePoint K :=
  if f (g 0 0) = 0 then OnePoint.infty else ((-(f (g 0 1)) / f (g 0 0) : K) : OnePoint K)

theorem artin_galois_eq_zero_of_matrix_lem_4 {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) :
    f (g 0 0) * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (matrixMatrixDef_212 f g)).1 + f (g 0 1) * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (matrixMatrixDef_212 f g)).2 = 0 := by
  unfold matrixMatrixDef_212
  split_ifs with h
  · simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2, h]
  · simp only [ConvexMeasureNs2026.IsConvexMeasureExistsPred2, OnePoint.elim_some]
    field_simp
    ring

theorem artin_galois_eq_zero_of_matrix_lem_2 {K : Type} [Field K] (f : 𝓞 L →+* K) {g h : Matrix (Fin 2) (Fin 2) (𝓞 L)} {x : K × K}
    (hx : x ≠ 0) (hg : f (g 0 0) * x.1 + f (g 0 1) * x.2 = 0) (hh : f (h 0 0) * x.1 + f (h 0 1) * x.2 = 0) :
    f (g 0 0 * h 0 1 - g 0 1 * h 0 0) = 0 := by
  rw [map_sub, map_mul, map_mul]
  have h1 : (f (g 0 0) * f (h 0 1) - f (g 0 1) * f (h 0 0)) * x.1 = 0 := by
    linear_combination f (h 0 1) * hg - f (g 0 1) * hh
  have h2 : (f (g 0 0) * f (h 0 1) - f (g 0 1) * f (h 0 0)) * x.2 = 0 := by
    linear_combination f (g 0 0) * hh - f (h 0 0) * hg
  by_contra coeff_ne_zero_of_val_lem
  apply hx
  ext
  · exact (mul_eq_zero.1 h1).resolve_left coeff_ne_zero_of_val_lem
  · exact (mul_eq_zero.1 h2).resolve_left coeff_ne_zero_of_val_lem

theorem inj_eq_of_matrix_lem_2 {k : ℕ} {submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)}
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0) :
    Function.Injective fun v => matrixMatrixDef_212 (algebraMap (𝓞 L) L) (submoduleZmodDef_2 v) := by
  intro v v' h_eq_hyp_9068
  by_contra coeff_ne_zero_of_val_lem
  apply hap coeff_ne_zero_of_val_lem
  have hw := artin_galois_eq_zero_of_matrix_lem_4 (algebraMap (𝓞 L) L) (submoduleZmodDef_2 v')
  rw [← show matrixMatrixDef_212 (algebraMap (𝓞 L) L) (submoduleZmodDef_2 v) = matrixMatrixDef_212 (algebraMap (𝓞 L) L) (submoduleZmodDef_2 v') from h_eq_hyp_9068] at hw
  have := artin_galois_eq_zero_of_matrix_lem_2 (algebraMap (𝓞 L) L) (ConvexMeasureNs2026.convex_measure_ne_zero_lem_80 _) (artin_galois_eq_zero_of_matrix_lem_4 _ (submoduleZmodDef_2 v)) hw
  exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)).1 this

end ArtinGaloisNs2886

end AnalyticZeroFree.Field.Quantitative
