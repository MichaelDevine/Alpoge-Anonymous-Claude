module

public import Proofs.CoreArithmetic.WittSubspaceNs702ZmodEqPred34Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650

namespace WittSubspaceNs658

variable {p : ℕ} [Fact p.Prime]

theorem sum_eq_lem_496 {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) (l : ℕ) :
    sumZmodDef_2 r l = ∑ k, if IsCoreArithmeticExistsPred320 A k = l then r k else 0 := by
  unfold sumZmodDef_2
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem witt_subspace_eq_zero_lem_44 {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) : sumZmodDef_2 r 0 = 0 := by
  rw [sum_eq_lem_496]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : IsCoreArithmeticExistsPred320 A k ≠ 0 := by simp [IsCoreArithmeticExistsPred320]
  simp [this]

theorem witt_subspace_exists_lem_146 {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) (k : A) : sumZmodDef_2 r (IsCoreArithmeticExistsPred320 A k) = r k := by
  rw [sum_eq_lem_496, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(IsCoreArithmeticExistsPred320 A).injective.ne hb]
  · simp

theorem witt_subspace_prop_lem_546 {A : Type} [Fintype A] (n : ℕ) (r r' : A → WittSubspaceNs46 p)
    (h : ∀ k, (p : WittSubspaceNs46 p) ^ n ∣ r k - r' k) : (sumZmodDef_2 r).IsAbsEqPred2 n (sumZmodDef_2 r') := by
  intro l
  rw [sum_eq_lem_496, sum_eq_lem_496, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem witt_subspace_prop_of_matrix_lem_36 {A σ : Type} [Fintype A] {w : Matrix σ A (WittSubspaceNs46 p)} (hw : IsFrame w) (α : σ) :
    (sumZmodDef_2 (w α)).IsWittSubspaceExistsPred4 := by
  have coeff_ne_zero_of_val_lem : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp coeff_ne_zero_of_val_lem
  exact ⟨IsCoreArithmeticExistsPred320 A l, by rw [witt_subspace_exists_lem_146]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end WittSubspaceNs658

open WittSubspaceNs658 in
theorem witt_subspace_eq_lem_1944 : WittSubspaceNs658 := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have h_step_hyp_45128 : ∀ α (j : Fin (m + 1)), R.Λ.line (sumZmodDef_2 (w α)) ((j : ℕ) + 1) =
      R.Λ.line (sumZmodDef_2 (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (witt_subspace_eq_zero_lem_44 _) (witt_subspace_eq_zero_lem_44 _) (witt_subspace_prop_of_matrix_lem_36 hw α) (by omega)
      (witt_subspace_prop_lem_546 _ _ _ (hc α))
  unfold coreArithmeticDef_1760
  simp only [h_step_hyp_45128]

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
