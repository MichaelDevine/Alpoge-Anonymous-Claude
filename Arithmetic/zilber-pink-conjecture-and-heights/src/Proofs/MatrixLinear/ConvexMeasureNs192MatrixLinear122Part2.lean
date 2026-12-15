module

public import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs2354SubmoduleSuppEqPart2
import Proofs.MatrixLinear.MatrixLinearNs1184CombinatoricsGraph2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureNs192
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime]

abbrev matrixLinearDef_122 (p m : ℕ) : CoreArithmeticNs3798 p m := mvpolyPolyDef_42 (convexMeasureDef_40 0) m ⊔ mvpolyPolyDef_42 (convexMeasureDef_40 1) 1

theorem prime_le_lem_112 : (matrixLinearDef_122 p m).FG := (submodule_eq_lem_286 _ _).sup (submodule_eq_lem_286 _ _)

omit [Fact p.Prime] in
theorem submodule_prime_ne_lem (a : IsSubmoduleIffPred42 p m) (i : ℕ) : mvpolyPolyDef_42 a i ≤ .span _ {a} :=
  Submodule.span_singleton_smul_le _ _ _

omit [Fact p.Prime] in
theorem submodule_disjoint_le_lem {a b : ℕ} (h : a ≠ b) (i : ℕ) : mvpolyPolyDef_42 (convexMeasureDef_40 a : IsSubmoduleIffPred42 p m) i ≤ hyp 1 b :=
  (submodule_prime_ne_lem _ i).trans <| Submodule.span_le.2 <| Set.singleton_subset_iff.2 <|
    MatrixLinearNs2354.supp_iff_lem_42.2 (Finsupp.single_eq_of_ne' h)

theorem disjoint_zmod_eq_lem (i i' : ℕ) : Disjoint (mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) i) (mvpolyPolyDef_42 (convexMeasureDef_40 1) i') :=
  (matrix_linear_eq_lem_7954 1 0).disjoint.mono (submodule_prime_ne_lem _ i) (submodule_disjoint_le_lem one_ne_zero i')

theorem zmod_eq_lem_552 :
    mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1) ⊔ mvpolyPolyDef_42 (convexMeasureDef_40 0 + (p ^ m : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1) (m + 1) =
    matrixLinearDef_122 p m ⊔ mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1) := by
  rw [matrixLinearDef_122, sup_right_comm, sup_eq_right.2 (matrix_linear_le_lem_1470 _ m.le_succ), matrix_linear_eq_lem_1652, matrix_linear_eq_lem_1652, mvpolyPolyDef_42,
    Nat.add_sub_cancel]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
  · exact add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup.2 ⟨_, neg_mem (Submodule.mem_span_singleton_self _), _,
      Submodule.mem_span_singleton_self _, neg_add_cancel_left _ _⟩

theorem zmod_eq_lem_326 :
    mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1) ⊓ mvpolyPolyDef_42 (convexMeasureDef_40 0 + (p ^ m : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1) (m + 1) =
    matrixLinearDef_122 p m ⊓ mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1) := by
  have e : (p : ZMod (p ^ (m + 1))) • (convexMeasureDef_40 0 + (p : ZMod (p ^ (m + 1))) ^ m • convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) =
      (p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 0 := by
    rw [smul_add, smul_smul, ← pow_succ', MatrixLinearNs1184.witt_subspace_eq_zero_lem_4 le_rfl, zero_smul, add_zero]
  rw [matrixLinearDef_122, sup_inf_assoc_of_le _ (matrix_linear_le_lem_1470 _ m.le_succ), (disjoint_zmod_eq_lem _ _).symm.eq_bot, sup_bot_eq,
    matrix_linear_eq_lem_1652, matrix_linear_eq_lem_1652, mvpolyPolyDef_42, Nat.add_sub_cancel_left, pow_one]
  refine le_antisymm (fun v ⟨h0, h1⟩ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by
      rw [← e]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h0
  have h1 := congrArg (· 1) hb
  simp at h1
  obtain ⟨c, rfl⟩ := (MatrixLinearNs1184.zmod_iff_lem le_rfl m a).1
    (MatrixLinearNs1184.zmod_iff_lem_46.2 (by simpa [mul_comm] using h1.symm))
  rw [Nat.add_sub_cancel_left, pow_one, mul_comm, mul_smul, e]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {ζ : CoreArithmeticNs3798 p m → M.F} (h : MatrixLinearNs722 m κ ζ)
include h

theorem zmod_eq_lem_964 : ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) m) ⊞₂ ζ (mvpolyPolyDef_42 (convexMeasureDef_40 1) 1) = ζ (matrixLinearDef_122 p m) :=
  h.matrix_linear_eq_of_disjoint_lem_4 (.inl (submodule_eq_lem_286 _ _)) (.inl (submodule_eq_lem_286 _ _)) (disjoint_zmod_eq_lem _ _)

theorem zmod_eq_lem_718 :
    ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1)) ⊞₂ ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0 + (p ^ m : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1) (m + 1)) =
    ζ (matrixLinearDef_122 p m) ⊞₂ ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1)) := by
  rw [h.mod _ _ (.inl (submodule_eq_lem_286 _ _)) (.inl (submodule_eq_lem_286 _ _)), zmod_eq_lem_552, zmod_eq_lem_326,
    ← h.mod _ _ (.inl prime_le_lem_112) (.inl (submodule_eq_lem_286 _ _))]

theorem matrix_linear_prop_lem_648 {l : ℕ} (hl : l = 0 ∨ l = 1) :
    FilteredRingGrading.WittSubspacePointsNs4 (ζ (mvpolyPolyDef_42 (convexMeasureDef_40 l) (m + 1))) (ζ (hyp 1 l)) (ζ (matrixLinearDef_122 p m)) := by
  refine h.polynomial_rings_prop_lem_2038 (submodule_eq_lem_286 _ _) (submodule_eq_lem_464 1 l) (by rw [matrix_linear_eq_lem_1652]; exact matrix_linear_eq_lem_7954 1 l) (.inl prime_le_lem_112)
    (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases hl with rfl | rfl
  · exact sup_le_sup (le_inf le_sup_left (matrix_linear_le_lem_1470 _ m.le_succ))
      (le_inf le_sup_right (submodule_disjoint_le_lem one_ne_zero 1))
  · rw [sup_comm (matrixLinearDef_122 p m ⊓ _)]
    exact sup_le_sup (le_inf le_sup_left (submodule_disjoint_le_lem zero_ne_one m))
      (le_inf le_sup_right (matrix_linear_le_lem_1470 _ (by omega)))

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureNs192
