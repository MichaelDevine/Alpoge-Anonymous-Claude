module

public import Proofs.CoreArithmetic.WittSubspaceNs702ZmodEqPred34Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs1650LowPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace WittSubspaceNs166

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_eq_lem_1874 {Γ : Type} (a b : SchemesCurvesNs400) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 (a * b) Z = convex_measure_eq_lem_1760 a (convex_measure_eq_lem_1760 b Z) :=
  rfl

theorem zmod_eq_lem_864 {m : ℕ} (v : WittSubspaceAbstractNs p) : wittSubspaceDef_1040 (1 : MatrixLinearNs806 p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : WittSubspaceNs46 p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold wittSubspaceDef_1040
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [mvpolyPolyMvpolyDef_18, convexMeasureDef_40, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem witt_subspace_eq_zero_lem_44 {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) : sumZmodDef_2 r 0 = 0 := by
  simp [sumZmodDef_2, Finsupp.finsetSum_apply, IsCoreArithmeticExistsPred320]

theorem witt_subspace_exists_lem_146 {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) (k : A) : sumZmodDef_2 r (IsCoreArithmeticExistsPred320 A k) = r k := by
  simp only [sumZmodDef_2, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((IsCoreArithmeticExistsPred320 A).injective.ne hb)) (by simp), ite_eq_left rfl]

theorem witt_subspace_exists_lem_50 {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) (l : ℕ) (h : sumZmodDef_2 r l ≠ 0) :
    ∃ k, IsCoreArithmeticExistsPred320 A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [sumZmodDef_2, Finsupp.finsetSum_apply, hl]

theorem witt_subspace_prop_of_matrix_lem_36 {A σ : Type} [Fintype A] {w : Matrix σ A (WittSubspaceNs46 p)} (hw : IsFrame w) (α : σ) :
    (sumZmodDef_2 (w α)).IsWittSubspaceExistsPred4 := by
  have coeff_ne_zero_of_val_lem : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact coeff_ne_zero_of_val_lem (funext h)
  exact ⟨IsCoreArithmeticExistsPred320 A l, by rw [witt_subspace_exists_lem_146]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end WittSubspaceNs166

open WittSubspaceNs166 in
theorem witt_subspace_eq_lem_3076 : WittSubspaceNs166 := by
  intro hC hM p _ _ W _ D S U lam m hU hUI h_step_hyp_7150 R A σ _ _ _ Z w a g IsConvexMeasureExistsPred82 hw
  have hZ' : MatrixLinearNs1134 (fun ω α => convex_measure_eq_lem_1760 g (fun ω α => Z α ω) ω α) := IsConvexMeasureExistsPred82.convex_measure_eq_lem_1760 g
  have line : ∀ α (j : Fin (m + 1)), (g * matrix_linear_prop_lem_30 m Z) • artin_galois_eq_lem_1890 R.hφ (R.Λ.line (sumZmodDef_2 (w α)) ((j : ℕ) + 1)) =
      matrix_linear_prop_lem_30 m (fun α => convex_measure_eq_lem_1760 g (Z α)) • artin_galois_eq_lem_1890 R.hφ (R.Λ.line (sumZmodDef_2 (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI h_step_hyp_7150 R (matrix_linear_prop_lem_30 m fun α => convex_measure_eq_lem_1760 g (Z α)) (g * matrix_linear_prop_lem_30 m Z) 1 (sumZmodDef_2 (w α))
      ((j : ℕ) + 1) (witt_subspace_eq_zero_lem_44 _) (witt_subspace_prop_of_matrix_lem_36 hw α) (by omega) rfl (submodule_eq_lem_66 _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := witt_subspace_exists_lem_50 _ l hl
        rw [witt_subspace_eq_lem_1874, hC p m Z IsConvexMeasureExistsPred82 k]
        exact (hC p m (fun α => convex_measure_eq_lem_1760 g (Z α)) hZ' k).symm)
    rwa [zmod_eq_lem_864] at key
  unfold coreArithmeticDef_1760
  rw [smul_smul, MatrixLinearNs370.abs_eq_lem_178, MatrixLinearNs370.abs_eq_lem_178]
  congr 1
  funext α
  rw [MatrixLinearNs370.abs_eq_lem_178, MatrixLinearNs370.abs_eq_lem_178]
  congr 1
  funext j
  rw [smul_comm (g * matrix_linear_prop_lem_30 m Z), smul_comm (matrix_linear_prop_lem_30 m _), line α j]

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
