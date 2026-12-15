module
public import Proofs.ArtinGalois.ArtinGaloisNs730Ideal168
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart84
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart7

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace AnalyticZeroFree.Field.ArtinGaloisNs730
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace ArtinGaloisNs1776

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {W : Type} [AddCommGroup W] [Module ℚ W]

theorem artin_galois_prop_of_matrix_sum_lem_4 (b : Module.Basis D ℚ L) (a : L) (z : Unit × D → W) (p : Unit × D) :
    arithmeticAction W (matrixDef_8 b (a • (1 : Matrix Unit Unit L))) z p = ∑ i : D, b.repr (a * b i) p.2 • z ((), i) := by
  rw [matrix_sum_iff_lem_12, Fintype.sum_prod_type]
  simp [matrixDef_8]

theorem artin_galois_prop_of_sum_lem_40 (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (p : Unit × D) (σ : L ≃ₐ[ℚ] L) :
    arithmeticAction W (matrixLinearDef_20 b) x (p, σ) = ∑ i : D, ∑ c : D, b.repr (σ (b c) * b i) p.2 • x (((), i), ((), c)) := by
  rw [matrix_sum_iff_lem_12, Fintype.sum_prod_type]
  simp [matrixLinearDef_20, Fintype.sum_prod_type]

theorem artin_galois_eq_of_sum_lem (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) (z : L) (p : D) :
    ∑ q : D, b.repr (σ (b q)) p * b.repr z q = b.repr (σ z) p := by
  symm
  conv_lhs => rw [← b.sum_repr z]
  rw [map_sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_rat_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem matrix_eq_of_sum_lem_6 (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (σ : L ≃ₐ[ℚ] L) :
    (fun r => arithmeticAction W (matrixLinearDef_20 b) x (r, σ)) =
      ∑ c : D, arithmeticAction W (matrixDef_8 b (σ (b c) • (1 : Matrix Unit Unit L))) (fun i => x (i, ((), c))) := by
  funext p
  rw [artin_galois_prop_of_sum_lem_40, Finset.sum_apply]
  simp only [artin_galois_prop_of_matrix_sum_lem_4]
  exact Finset.sum_comm

theorem matrix_sum_eq_lem_160 (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (σ : L ≃ₐ[ℚ] L) :
    (fun r => arithmeticAction W (matrixLinearDef_20 b) x (r, σ)) =
      arithmeticAction W ((1 : Matrix Unit Unit ℚ) ⊗ₖ matrixDef_662 b σ)
        (∑ i : D, arithmeticAction W (matrixDef_8 b (σ.symm (b i) • (1 : Matrix Unit Unit L))) (fun k => x (((), i), k))) := by
  funext ⟨⟨⟩, p⟩
  rw [artin_galois_prop_of_sum_lem_40, matrix_sum_iff_lem_12, Fintype.sum_prod_type]
  simp only [Fintype.univ_punit, Finset.sum_singleton, Finset.sum_apply, artin_galois_prop_of_matrix_sum_lem_4,
    Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, matrixDef_662, Finset.smul_sum, smul_smul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_smul, artin_galois_eq_of_sum_lem, map_mul, AlgEquiv.apply_symm_apply, mul_comm]

end ArtinGaloisNs1776

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

namespace ArtinGaloisNs1776

theorem matrix_le_lem_212 (S : h.W.M.Sub Unit) (a : L) : S.map (a • (1 : Matrix Unit Unit L)) ≤ S := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨u, hu, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 core_arithmetic_eq_lem_15176
  rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]
  exact S.1.smul_mem a hu

theorem matrix_mem_lem_98 (S : h.W.M.Sub Unit) (a : L) {z} (hz : z ∈ (h.e Unit S).1) :
    arithmeticAction _ (matrixDef_8 h.b (a • (1 : Matrix Unit Unit L))) z ∈ (h.e Unit S).1 := by
  have hle : (h.e Unit S).map (matrixDef_8 h.b (a • (1 : Matrix Unit Unit L))) ≤ h.e Unit S := by
    rw [← h.e_map]
    exact OrderHomClass.mono (h.e Unit) (matrix_le_lem_212 h S a)
  exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 hle (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨z, hz, rfl⟩)

end ArtinGaloisNs1776

theorem artin_galois_eq_lem_4116 (S T : h.W.M.Sub Unit) :
    ((h.e Unit S).convexMeasureDef_624 (h.e Unit T)).map (matrixLinearDef_20 h.b) ≤
      CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.galois_mem_lem_4 σ Unit T) := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  obtain ⟨hcol, artin_galois_le_lem_3434⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_832.1 hx
  refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun σ => ?_
  rw [map_inf, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, h.prop_fld_336]
  refine ⟨?_, ?_⟩
  · rw [ArtinGaloisNs1776.matrix_eq_of_sum_lem_6]
    exact Submodule.sum_mem _ fun c _ => ArtinGaloisNs1776.matrix_mem_lem_98 h S _ (hcol ((), c))
  · rw [ArtinGaloisNs1776.matrix_sum_eq_lem_160]
    exact CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2
      ⟨_, Submodule.sum_mem _ fun i _ => ArtinGaloisNs1776.matrix_mem_lem_98 h T _ (artin_galois_le_lem_3434 ((), i)), rfl⟩

end AnalyticZeroFree.Field.ArtinGaloisNs730
