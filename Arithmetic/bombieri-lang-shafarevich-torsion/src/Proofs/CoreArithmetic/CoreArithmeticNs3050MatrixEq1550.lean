import Proofs.CoreArithmetic.CoreArithmeticNs3050MatrixLt26
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs1270Matrix2

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.CoreArithmeticNs3050
open Matrix
open scoped Kronecker
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10)
open Fintype (card)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem matrix_eq_lem_1550 {R : Type} [CommRing R] {m n : Type} (A : Matrix m n R) :
    blockDiagonal (fun _ : κ => A) = A ⊗ₖ (1 : Matrix κ κ R) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [blockDiagonal_apply, one_apply, mul_ite]

theorem core_arithmetic_eq_of_matrix_lem_22 {R : Type} [CommRing R] {μ m : Type} [Fintype μ] [DecidableEq μ] [Fintype m] [DecidableEq m]
    (e : μ ≃ m × κ) (A : Matrix m m R) : PureShimura.MatrixLinearNs1270.matrixDef_2 e R A = (blockDiagonal fun _ : κ => A).submatrix e e := by
  rw [PureShimura.MatrixLinearNs1270.matrix_eq_lem_1230, matrix_eq_lem_1550]

theorem core_arithmetic_eq_of_matrix_lem_628 {R : Type} [Semiring R] {l m n o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (c : o → n) : X * Y.submatrix id c = (X * Y).submatrix id c := submatrix_mul_equiv X Y id (Equiv.refl m) c

theorem core_arithmetic_eq_of_matrix_lem_334 {R : Type} [Semiring R] {l m n o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (r : o → l) : X.submatrix r id * Y = (X * Y).submatrix r id := submatrix_mul_equiv X Y r (Equiv.refl m) id

theorem core_arithmetic_eq_of_matrix_lem_482 {R : Type} [Semiring R] {l m n o p : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (r : o → l) (c : p → n) : X.submatrix r id * Y.submatrix id c = (X * Y).submatrix r c :=
  submatrix_mul_equiv X Y r (Equiv.refl m) c

theorem core_arithmetic_eq_of_matrix_lem_580 {R : Type} [Ring R] {n o : Type} (a : Matrix ι n ℤ) (c : o → n × κ) :
    IsAbsPropPred2 R ((blockDiagonal fun _ : κ => a).submatrix id c) = (blockDiagonal fun _ : κ => IsAbsPropPred2 R a).submatrix id c := by
  ext; simp only [IsAbsPropPred2, map_apply, submatrix_apply, blockDiagonal_apply, id]; split_ifs <;> simp

theorem pow (k : AlgClosureLoc10) (L : WittSubspaceNs1120 (SchemesCurvesNs450 k) ι) (hm : MatrixLinearNs2044 k L) : MatrixLinearNs2044 k (L.pow κ) := by
  obtain ⟨h, τ, E, φ, hh, hs, hE, matrix_eq_zero_lem_168, hj, hρ⟩ := hm
  let ε : Fin (4 * card (ι × κ)) ≃ Fin h × κ :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, hh, mul_assoc])
  obtain ⟨hs', hcx⟩ := PureShimura.MatrixLinearNs1270.matrix_det_prod_exists_lem_2 ε hs
  refine ⟨_, PureShimura.MatrixLinearNs1270.matrixDef_2 ε ℂ τ, blockDiagonal fun _ : κ => E,
    fun i => (blockDiagonal fun _ : κ => φ i).submatrix id (PureShimura.MatrixLinearNs1270.complexAnalyticDef_42 ε), rfl, hs', ?_, ?_, ?_, ?_⟩
  · rw [blockDiagonal_transpose]; simp only [hE]; exact blockDiagonal_neg _
  · rw [← PureShimura.MatrixLinearNs1270.matrix_linear_mem_lem_1696 ε ℚ, ← matrix_eq_zero_lem_168, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [core_arithmetic_eq_of_matrix_lem_22, core_arithmetic_eq_of_matrix_lem_580, transpose_submatrix, blockDiagonal_transpose, core_arithmetic_eq_of_matrix_lem_334, core_arithmetic_eq_of_matrix_lem_482]
    simp only [blockDiagonal_mul]
  · intro i
    have hp : (L.pow κ).j = blockDiagonal fun _ : κ => L.j := rfl
    dsimp only; rw [hp]
    rw [hcx, core_arithmetic_eq_of_matrix_lem_22, core_arithmetic_eq_of_matrix_lem_580, Matrix.mul_neg, submatrix_mul_equiv, core_arithmetic_eq_of_matrix_lem_628]
    simp only [← blockDiagonal_mul]
    have hk : (fun _ : κ => L.j * IsAbsPropPred2 ℝ (φ i)) = -(fun _ : κ => IsAbsPropPred2 ℝ (φ i) * MatrixLinearNs2372.artinGaloisDef_132 τ) :=
      funext fun _ => by rw [← hj i, Matrix.mul_neg]; rfl
    rw [hk, blockDiagonal_neg]; rfl
  · intro σ
    obtain ⟨u, ⟨u', hM, hr⟩, hu⟩ := hρ σ
    refine ⟨PureShimura.MatrixLinearNs1270.matrixDef_2 (PureShimura.MatrixLinearNs1270.complexAnalyticDef_42 ε) CoreArithmeticNs2548 u, ⟨fun N => PureShimura.MatrixLinearNs1270.matrixDef_2 (PureShimura.MatrixLinearNs1270.complexAnalyticDef_42 ε) ℤ (u' N),
      PureShimura.MatrixLinearNs1270.matrix_linear_eq_lem_5328 ε MatrixLinearNs2372.matrix_linear_eq_lem_7998 hM, fun N => ?_⟩, fun i => ?_⟩
    · show (PureShimura.MatrixLinearNs1270.matrixDef_2 _ CoreArithmeticNs2548 u).map (fun x : CoreArithmeticNs2548 => x.1 N) = (PureShimura.MatrixLinearNs1270.matrixDef_2 _ ℤ (u' N)).map (Int.cast : ℤ → ZMod (N : ℕ))
      rw [PureShimura.MatrixLinearNs1270.matrix_lt_lem_38 (PureShimura.MatrixLinearNs1270.complexAnalyticDef_42 ε) (fun x : CoreArithmeticNs2548 => x.1 N) rfl u, PureShimura.MatrixLinearNs1270.matrix_lt_lem_38 (PureShimura.MatrixLinearNs1270.complexAnalyticDef_42 ε) _ Int.cast_zero (u' N)]
      exact congrArg (PureShimura.MatrixLinearNs1270.matrixDef_2 (PureShimura.MatrixLinearNs1270.complexAnalyticDef_42 ε) (ZMod (N : ℕ))) (hr N)
    · have hp : (L.pow κ).ρ σ = blockDiagonal fun _ : κ => L.ρ σ := rfl
      dsimp only; rw [hp]
      rw [core_arithmetic_eq_of_matrix_lem_22, core_arithmetic_eq_of_matrix_lem_580, submatrix_mul_equiv, core_arithmetic_eq_of_matrix_lem_628]
      simp only [← blockDiagonal_mul, hu i]

end TorsionPoints.P.CoreArithmeticNs3050

theorem TorsionPoints.P.core_arithmetic_eq_lem_17670 (core_arithmetic_eq_lem_5790 : TorsionPoints.IsPolynomialRingsExistsPred32) : TorsionPoints.IsMatrixLinearEqPred972 := fun k _ _ _ _ _ _ L =>
  ⟨fun L' hi hm => TorsionPoints.P.CoreArithmeticNs3050.core_arithmetic_prop_lem_832 core_arithmetic_eq_lem_5790 k L L' hi hm, TorsionPoints.P.CoreArithmeticNs3050.pow k L⟩
