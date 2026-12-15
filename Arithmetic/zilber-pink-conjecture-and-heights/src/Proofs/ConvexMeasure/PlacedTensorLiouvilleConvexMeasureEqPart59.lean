module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart4
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqPred48Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCombinatoricsGraphEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

namespace MatrixLinearNs1896
variable (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M)
theorem convex_measure_eq_of_matrix_det_lem_18 (S : M.Sub Unit) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (const S).mvpoly_poly_ideal_eq_zero_lem_10 g q = sum_eq_of_has_deriv_lem fun _ => S := MatrixLinearNs254.convex_measure_eq_of_matrix_det_lem_18 hg S q
section
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem mono_eq_lem_88 (q : ℕ) : Monotone fun e => ((𝔟.b e).tensorLiouvilleDef_10 (matrixDef_736 g e)).map (trunc K q e) :=
  MatrixLinearNs254.mono_eq_lem_32 (MatrixLinearNs254.artin_galois_eq_lem_7100 𝔟 hg) q
theorem convex_measure_eq_lem_3672 (q : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q) = q * 𝔟.artinGaloisDef_56 := MatrixLinearNs254.convex_measure_eq_lem_3672 𝔟 hg q
theorem convex_measure_le_lem_962 : (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g 1).map (artinGaloisDef_50 K 1 0) = 𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) := MatrixLinearNs254.convex_measure_le_lem_962 𝔟 hg
theorem convex_measure_eq_lem_1282 {q q' : ℕ} (h : q ≤ q') : (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q').map (trunc K q q') = 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q := by
  simpa only [MatrixLinearNs254.exp_norm_sum_eq_lem 𝔟 hg] using MatrixLinearNs254.matrix_linear_le_lem_2398 _ h
theorem convex_measure_le_lem_2844 (q i : ℕ) : (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (q + i)).tensorLiouvilleDef_10 (matrixCoeffDef_6 (X ^ i) q (q + i)) = 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q := by
  simpa only [MatrixLinearNs254.exp_norm_sum_eq_lem 𝔟 hg] using MatrixLinearNs254.matrix_linear_eq_lem_11866 _ q i
theorem matrix_le_lem_232 (r : K[X]) (q : ℕ) : (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q).map (matrixCoeffDef_6 r q q) ≤ 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q := by
  simpa only [MatrixLinearNs254.exp_norm_sum_eq_lem 𝔟 hg] using MatrixLinearNs254.matrix_linear_le_lem_1448 _ r q
end
theorem matrix_det_tendsto_ne_zero_lem {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : 𝔟 ≤ h_step_hyp_22880) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q ≤ h_step_hyp_22880.mvpoly_poly_ideal_eq_zero_lem_10 g q :=
  iSup_mono fun e => CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (convex_measure_iff_lem.1 h e))
theorem tendsto_eq_of_matrix_det_lem {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (IsMatrixLePred24 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ)
    (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).tensorLiouvilleDef_10 (matrixMatrixDef_86 (g v) (q v) _)) -
      ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e)) atTop (𝓝 (∑ v, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (g v) (q v) ⊓ Λ v))) :=
  MatrixLinearNs254.tendsto_eq_of_matrix_det_lem 𝔟 q hg IsMatrixLePred24 Λ
section
variable {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
  (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
include hφ
theorem _root_.PlacedTensorLiouville.ConvexMeasureNs2026.convex_measure_eq_lem_4046 (ι : Type) [Fintype ι] (A : M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A :=
  MatrixLinearNs254.convex_measure_eq_lem_4046 φ hφ A
theorem matrix_eq_lem_2718 (p : K × K) : (𝔟.hom φ).convex_measure_eq_lem_120 p = φ.app Unit (𝔟.convex_measure_eq_lem_120 p) :=
  (iSup_congr fun _ => (φ.core_arithmetic_eq_lem_4674 _ _).symm).trans (MatrixLinearNs254.matrix_linear_eq_lem_13568 φ hφ _).symm
theorem convex_measure_iff_of_matrix_lem_10 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (𝔟.hom φ).mvpoly_poly_ideal_eq_zero_lem_10 g q = φ.app (Fin q) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q) := by
  exact (iSup_congr fun e => by rw [φ.core_arithmetic_eq_lem_4674, φ.matrix_fld_26]; rfl).trans (MatrixLinearNs254.matrix_linear_eq_lem_13568 φ hφ _).symm
theorem convex_measure_iff_lem_358 : (𝔟.hom φ).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 ∧ ((𝔟.hom φ).ConvexMeasureNs128 ↔ 𝔟.ConvexMeasureNs128) ∧ (𝔟.hom φ).matrix_linear_le_lem_12 = 𝔟.matrix_linear_le_lem_12 :=
  MatrixLinearNs254.matrix_linear_iff_lem_1234 fun e => MatrixLinearNs254.convex_measure_eq_lem_4046 φ hφ (𝔟.b e)
end
theorem convex_measure_eq_lem_1338 (γ : GL (Fin 2) K) (p : K × K) :
    (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).convex_measure_eq_lem_120 p = 𝔟.convex_measure_eq_lem_120 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  iSup_congr fun e => by
    change ((𝔟.b e).map (matrixDef_736 (γ : Matrix (Fin 2) (Fin 2) K) e)).map _ = _
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, polynomial_rings_eq_of_matrix_lem_176]
theorem convex_measure_eq_of_matrix_lem_134 (γ : GL (Fin 2) K) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).mvpoly_poly_ideal_eq_zero_lem_10 (g * γ) q = 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q :=
  iSup_congr fun e => by
    change (((𝔟.b e).map (matrixDef_736 (γ : Matrix (Fin 2) (Fin 2) K) e)).tensorLiouvilleDef_10 _).map _ = _
    rw [polynomial_rings_eq_of_matrix_lem_104, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, MatrixLinearNs254.matrix_linear_eq_of_matrix_det_lem_36 (det_ne_zero_of_matrix_lem_50 γ.det_ne_zero e)]
theorem convex_measure_iff_lem_18 (γ : GL (Fin 2) K) :
    (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 ∧ ((𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).ConvexMeasureNs128 ↔ 𝔟.ConvexMeasureNs128) ∧ (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).matrix_linear_le_lem_12 = 𝔟.matrix_linear_le_lem_12 :=
  MatrixLinearNs254.matrix_linear_iff_lem_1234 fun e =>
    MatrixLinearNs254.core_arithmetic_prop_of_matrix_lem_88 (MatrixLinearNs254.matrix_det_ne_zero_lem_46 (det_ne_zero_of_matrix_lem_50 γ.det_ne_zero e)) _
theorem matrix_eq_lem_2380 (Λ : ConvexMeasureNs412 K) (p : K × K) (hp : p ≠ 0) : (𝔟.pull Λ).convex_measure_eq_lem_120 p = 𝔟.convex_measure_eq_lem_120 (Λ.φ p.1, Λ.φ p.2) :=
  MatrixLinearNs254.matrix_eq_lem_2380 𝔟 Λ hp
theorem combinatorics_graph_eq_lem_660 (Λ : ConvexMeasureNs412 K) :
    (𝔟.pull Λ).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 ∧ ((𝔟.pull Λ).ConvexMeasureNs128 ↔ 𝔟.ConvexMeasureNs128) ∧ (𝔟.pull Λ).matrix_linear_le_lem_12 = Λ.q * 𝔟.matrix_linear_le_lem_12 :=
  ⟨MatrixLinearNs254.surj_eq_lem_32 𝔟 Λ, MatrixLinearNs254.combinatorics_graph_iff_lem_120 𝔟 Λ, MatrixLinearNs254.combinatorics_graph_eq_lem_660 𝔟 Λ⟩
theorem combinatorics_graph_eq_of_matrix_det_lem (Λ : ConvexMeasureNs412 K) (s : OnePoint K) (n : ℕ) :
    (𝔟.pull Λ).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 s) n = ConvexMeasureNs1988.pull Λ.q (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 (Λ.up 1 s))) n := by
  rw [MatrixLinearNs254.combinatorics_graph_eq_of_matrix_det_lem 𝔟 Λ (by rw [det_ne_zero_lem_108]; exact one_ne_zero), MatrixLinearNs254.combinatorics_graph_lt_lem_378]
end MatrixLinearNs1896
end ConvexMeasureNs2026
end PlacedTensorLiouville
