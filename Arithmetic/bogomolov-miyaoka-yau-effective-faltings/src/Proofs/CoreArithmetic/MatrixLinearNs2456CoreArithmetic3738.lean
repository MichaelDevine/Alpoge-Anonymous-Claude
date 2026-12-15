import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50
import Proofs.AbelianHeights.CoreArithmeticNs1714LogHeightLe
import Proofs.MatrixLinear.PolynomialRingsNs10LinIndepSubmodule
import Proofs.MatrixLinear.MatrixLinearNs710CombinatoricsGraphEq
import Proofs.MatrixLinear.MatrixLinearNs2456Matrix10

noncomputable section

namespace Arithmetic2.MatrixLinearNs136.MatrixLinearNs2456

open AbcStatement Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs768 Arithmetic2.Variants.PolynomialRingsNs966
open Fintype (card)

variable {G : ℕ → ℕ} {X : ComplexAnalyticNs64} (A : PolynomialRingsNs1428 X)

theorem core_arithmetic_prop_lem_3738 (h_mem_hyp_2498 : PolynomialRingsNs10.CoreArithmeticNs1630 G) (hD : PolynomialRingsNs10.IsArtinGaloisEqPred4 G) {g : ℕ} (hy : AlgebraicIndependent ℚ X.y)
    (hms : X.m + X.s ≤ g) (r : Fin (X.m + X.s)) {x : X.K} (hx : AlgOfSize (g + 2) X.y x) :
    AlgOfSize (G (G (g + 2))) X.y (A.deriv_sum_eq_of_coeff_lem r x / x) := by
  let E := CoreArithmeticNs1714.ComplexAnalyticNs64.artinGaloisDef_576 X hy
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have sumDef_588 : E.ConvexMeasureNs1988 (g + 2) fun i => A.deriv_sum_eq_of_coeff_lem r (E.y i) := by
    refine ⟨hcard, hcard, fun (i : Fin X.m ⊕ Fin X.s) => ?_⟩
    change AlgOfSize (g + 2) X.y (A.deriv_sum_eq_of_coeff_lem r (X.y i))
    rw [matrix_linear_eq_lem_7308]
    split_ifs
    · exact CoreArithmeticNs1714.artin_galois_prop_lem_3028 (TensorLiouvilleTellNs.MatrixLinearNs710.polynomial_rings_prop_lem_778 X.y) (by omega)
    · exact PolynomialRingsNs10.MatrixLinearNs724.matrix_linear_le_lem_1434 X.y (by omega)
  have hd : AlgOfSize (G (g + 2)) X.y (A.deriv_sum_eq_of_coeff_lem r x) := hD E (g + 2) (A.deriv_sum_eq_of_coeff_lem r) x sumDef_588 hx
  have hi : AlgOfSize (G (g + 2)) X.y x⁻¹ := (h_mem_hyp_2498 E (g + 2) x x hx hx).2.2.2.1
  rw [div_eq_mul_inv]
  exact (h_mem_hyp_2498 E (G (g + 2)) _ _ hd hi).2.1

theorem core_arithmetic_eq_lem_18248 (hG : CoreArithmeticNs3170 G) (h_mem_hyp_2498 : PolynomialRingsNs10.CoreArithmeticNs1630 G) (hD : PolynomialRingsNs10.IsArtinGaloisEqPred4 G) (hR : PolynomialRingsNs10.WittSubspaceNs60 G) {g : ℕ}
    (hy : AlgebraicIndependent ℚ X.y) (hms : X.m + X.s ≤ g) {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : ι → Fin (X.m + X.s)) (u : ι → X.K) (hι : card ι ≤ g) (hu : ∀ i, AlgOfSize (g + 2) X.y (u i)) :
    AlgOfSize (G (G (G (g + 2)))) X.y (abelianHeightsDef_608 (fun a => A.deriv_sum_eq_of_coeff_lem (σ a)) u) := by
  let E := CoreArithmeticNs1714.ComplexAnalyticNs64.artinGaloisDef_576 X hy
  unfold abelianHeightsDef_608
  refine (hR E (G (G (g + 2))) ι).2 _ ?_ fun a i => core_arithmetic_prop_lem_3738 A h_mem_hyp_2498 hD hy hms (σ a) (hu i)
  exact hι.trans ((by omega : g ≤ g + 2).trans (hG.core_arithmetic_le_lem_262 2 (g + 2)))

theorem core_arithmetic_le_lem_5772 (hG : CoreArithmeticNs3170 G) {g mvpolyPolySumDef_62 n s : ℕ} (hn : n ≤ g) (hs : s ≤ g) (hmn : mvpolyPolySumDef_62 ≤ g) :
    G (G (G (g + 2))) + mvpolyPolySumDef_62 + n ^ s * n ≤ G^[6] g := by
  have h1 : G^[3] (g + 2) ≤ G^[3] (G g) := hG.core_arithmetic_le_lem_2330 le_rfl (hG.witt_subspace_le_lem_236 g)
  have h_eq_hyp_8490 : G (G (G (g + 2))) ≤ G^[4] g := h1
  have h2 : mvpolyPolySumDef_62 ≤ G^[4] g := hmn.trans (hG.core_arithmetic_le_lem_262 4 g)
  have h3 : n ^ s * n ≤ G^[4] g := by
    have e1 : n ^ s * n = n ^ (s + 1) := (pow_succ n s).symm
    have e2 : n ^ (s + 1) ≤ (g + 2) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
    have matrix_linear_eq_lem_9940 : (g + 2) ^ (s + 1) ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have matrix_linear_eq_lem_662 : G^[1] g ≤ G^[4] g := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
    have matrix_linear_eq_lem_8308 : (g + 2) ^ (g + 2) ≤ G^[1] g := hG.2 g
    rw [e1]
    exact e2.trans (matrix_linear_eq_lem_9940.trans (matrix_linear_eq_lem_8308.trans matrix_linear_eq_lem_662))
  exact hG.log_le_lem_14 (hG.up (hG.log_le_lem_14 h_eq_hyp_8490 h2) le_rfl) (hG.up h3 (by norm_num))

theorem convex_measure_le_lem_604 (M N g : ℕ) (P J σ : ℝ) (hM : 1 ≤ M) (hP : 0 < P) (hPJ : P ≤ J)
    (hσ : σ ≤ M * (N * (1 + g * (J / P)))) (hQ : ((g : ℝ) + 1) * (M + M * N * (g + 1)) ≤ P) :
    (M : ℝ) * Real.exp σ ≤ Real.exp (J / (g + 1)) := by
  have hr : 1 ≤ J / P := (one_le_div hP).2 hPJ
  have prop_fld_1538 : (0 : ℝ) < M := by exact_mod_cast hM
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hg : (0 : ℝ) < g + 1 := by positivity
  rw [← Real.exp_log prop_fld_1538, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hMN : (0 : ℝ) ≤ M * N := mul_nonneg prop_fld_1538.le val_fld_4070
  have e1 : (M : ℝ) * N * 1 ≤ M * N * (J / P) := mul_le_mul_of_nonneg_left hr hMN
  have e2 : (M : ℝ) * 1 ≤ M * (J / P) := mul_le_mul_of_nonneg_left hr prop_fld_1538.le
  have matrix_linear_eq_lem_9940 : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos prop_fld_1538
  have matrix_linear_eq_lem_662 : (M : ℝ) + M * N * (g + 1) ≤ P / (g + 1) := by
    rw [le_div_iff₀ hg]
    linarith
  have matrix_linear_eq_lem_8308 : Real.log M + σ ≤ (M + M * N * (g + 1)) * (J / P) := by
    have : σ ≤ M * N + M * N * g * (J / P) := by linarith
    nlinarith
  calc Real.log M + σ ≤ (M + M * N * (g + 1)) * (J / P) := matrix_linear_eq_lem_8308
    _ ≤ P / (g + 1) * (J / P) := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_662 (by positivity)
    _ = J / (g + 1) := by rw [div_mul_div_comm, mul_comm P J, mul_div_mul_right _ _ hP.ne']

end Arithmetic2.MatrixLinearNs136.MatrixLinearNs2456
