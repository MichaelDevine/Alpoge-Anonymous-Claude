module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs740PolyCoeffEq
public import Proofs.CoreArithmetic.CombinatoricsGraphPolyNsLogCardSum
public import Proofs.WittSubspace.CoreArithmeticNs1810PolyPadicPrime
public import Proofs.MatrixLinear.MatrixLinearNs1790MatrixLinearIff
public import Proofs.MatrixLinear.MatrixLinearNs1790MvpolyPoly248

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphPolyNs2

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem matrix_linear_le_of_prime_lem_6 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * F.MatrixLinearNs1918)
    {B : ℕ → MatrixLinearNs1896 A.M} (hB : Antitone B) (hfin : ∀ i, (B i).ConvexMeasureNs128) {t : ℕ} (ht : t < 2 * F.MatrixLinearNs1918 / b) :
    (log_card_sum_le_lem (A.pl ℓ).T ((A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B)).map F.MatrixLinearNs16) (fun s => polyMatrixCoeffDef F b (s * b)) t).map
        (polyMatrixCoeffDef F b (t * b)) ≤
      F.IsPolyPadicValPrimeExistsPred ℓ (B (2 * F.MatrixLinearNs1918 - t * b)) b (2 * F.MatrixLinearNs1918 - t * b) := by
  have hm : t * b + b ≤ 2 * F.MatrixLinearNs1918 := by
    have h1 : t + 1 ≤ 2 * F.MatrixLinearNs1918 / b := ht
    calc t * b + b = (t + 1) * b := by ring
      _ ≤ 2 * F.MatrixLinearNs1918 / b * b := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * F.MatrixLinearNs1918 := Nat.div_mul_le_self _ _
  have h_step_hyp_60428 : MatrixLinearNs1790.IsMatrixLePred10 F (t * b) = 1 - MatrixLinearNs1790.IsMatrixLtPred32 F (t * b) := by
    unfold MatrixLinearNs1790.IsMatrixLePred10 MatrixLinearNs1790.IsMatrixLtPred32
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext q
    split_ifs <;> omega
  have h_step_hyp_34514 : (A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (MatrixLinearNs1790.IsMatrixLtPred32 F (t * b)) ⊥).map
      (MatrixLinearNs1790.IsMatrixLePred10 F (t * b)) =
      A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (MatrixLinearNs1790.IsMatrixLtPred32 F (t * b)) ⊥ := by
    letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
    have key : ∀ y ∈ (A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (MatrixLinearNs1790.IsMatrixLtPred32 F (t * b)) ⊥).1,
        arithmeticAction (A.pl ℓ).T.W (MatrixLinearNs1790.IsMatrixLePred10 F (t * b)) y = y := by
      intro y hy
      have h0 := CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 inf_le_right hy)
      simp only [CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot] at h0
      rw [h_step_hyp_60428, matrix_eq_lem_788, core_arithmetic_eq_lem_248, h0, sub_zero]
    ext x
    rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [key y hy]; exact hy
    · intro hx
      exact ⟨x, hx, key x hx⟩
  calc _ ≤ ((A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (MatrixLinearNs1790.IsMatrixLtPred32 F (t * b)) ⊥).map F.MatrixLinearNs16).map
          (polyMatrixCoeffDef F b (t * b)) :=
        CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (MatrixLinearNs1790.matrix_linear_le_of_prime_lem_42 F ℓ hb h_step_hyp_29220 hB hfin ht)
    _ = (A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (MatrixLinearNs1790.IsMatrixLtPred32 F (t * b)) ⊥).map
          (MatrixLinearNs1790.IsPolyMatrixCoeffLePred F b (t * b)) := by
        conv_lhs => rw [← h_step_hyp_34514]
        rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_eq_lem_46,
          MatrixLinearNs1790.combinatorics_graph_eq_lem_198 F hm]
    _ ≤ _ := MatrixLinearNs1790.matrix_linear_le_of_prime_lem_22 F ℓ hb h_step_hyp_29220 hB hfin ht

end ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphPolyNs2
