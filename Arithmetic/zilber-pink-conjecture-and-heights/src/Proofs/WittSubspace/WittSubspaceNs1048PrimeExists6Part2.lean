module
public import Proofs.MatrixLinear.WittSubspaceNs1048Prime54
public import Foundations.WittJets.WittJetPolynomialsPolyPolynomialRings952Part2
public import Foundations.WittJets.WittJetPolynomialsZmodZmod172Part2
import Proofs.WittSubspace.WittSubspaceNs404Matrix228Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

theorem prime_exists_lem_6 : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ),
      r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ TensorLiouvilleNs122 p K m r l T s₀ := by
  obtain ⟨c, hc⟩ := WittJetPolynomials.prime_exists_lem_6 2 3
  refine ⟨c + 2, fun l => (hc l).imp fun m hm p _ K _ _ _ r T hr hT => ?_⟩
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨P, hP⟩ :=
    hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (WittSubspaceNs404.matrixDef_228 (WittVector p K))
  obtain ⟨Q, rfl⟩ := WittSubspaceNs404.combinatorics_graph_iff_lem_18 hP.supp
  refine ⟨Q, fun h0 => hP.ne (by simp [h0]), witt_subspace_iff_lem_44.2 ⟨fun i => supp_iff_lem_50.2 fun a ha => ?_,
    fun v e he matrix_linear_eq_lem_4016 => witt_subspace_iff_lem_34.2 fun I a ha => ?_⟩⟩
  ·
    have mvpoly_poly_ideal_exists_lem_42 := hP.up 0 i
    rw [show WittSubspaceNs404.matrixDef_228 (WittVector p K) 0 = 1 from rfl, WittJetPolynomials.core_arithmetic_eq_lem_248, WittJetPolynomials.witt_subspace_eq_lem_1172] at mvpoly_poly_ideal_exists_lem_42
    have hinj : Function.Injective fun w : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => w.1 := Subtype.val_injective
    have hw := (Nat.cast_le (α := ℝ)).2
      (mvpoly_poly_ideal_exists_lem_42 _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha))
    push_cast at hw
    rw [WittSubspaceNs404.witt_subspace_eq_lem_2946, div_le_iff₀ matrix_linear_eq_lem_7668]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg T) matrix_linear_eq_lem_7668.le]
  ·
    have hx := WittSubspaceNs404.witt_subspace_le_of_witt_supp_lem hP v (Nat.not_dvd_of_pos_of_lt he (matrix_linear_eq_lem_4016.trans_lt hr)) I ha
    have hx' := (Nat.cast_le (α := ℝ)).2 (tsub_le_iff_right.1 (tsub_le_iff_right.1 hx))
    push_cast at hx'
    have hc0 : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg T) matrix_linear_eq_lem_7668.le)
        (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    have hwt : ((e : ℝ) + m + 1) * ((WittSubspaceNs404.wt p I : ℝ) / (p : ℝ) ^ m) * (p : ℝ) ^ m =
        ((e : ℝ) + m + 1) * (WittSubspaceNs404.wt p I : ℝ) := by field_simp
    rw [Set.mem_ofPred_eq, WittSubspaceNs404.witt_subspace_eq_lem_3048, le_div_iff₀ matrix_linear_eq_lem_7668]
    push_cast
    nlinarith

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
