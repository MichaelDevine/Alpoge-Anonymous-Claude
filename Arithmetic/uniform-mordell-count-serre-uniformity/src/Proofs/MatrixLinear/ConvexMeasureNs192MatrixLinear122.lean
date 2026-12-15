module

public import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEq
public import Proofs.MatrixLinear.MatrixLinearNs2354SubmoduleSuppEq
import Proofs.MatrixLinear.MatrixLinearNs1184WittSubspaceEq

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
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a))

omit [Fact p.Prime] in
theorem submodule_disjoint_le_lem {a b : ℕ} (h : a ≠ b) (i : ℕ) : mvpolyPolyDef_42 (convexMeasureDef_40 a : IsSubmoduleIffPred42 p m) i ≤ hyp 1 b :=
  (submodule_prime_ne_lem _ i).trans ((Submodule.span_singleton_le_iff_mem _ _).2 (MatrixLinearNs2354.supp_iff_lem_42.2 (by simp [h])))

theorem disjoint_zmod_eq_lem (i i' : ℕ) : Disjoint (mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) i) (mvpolyPolyDef_42 (convexMeasureDef_40 1) i') :=
  (matrix_linear_eq_lem_7954 (1 : MatrixLinearNs806 p m) 0).disjoint.mono (submodule_prime_ne_lem _ i) (submodule_disjoint_le_lem one_ne_zero i')

theorem zmod_eq_lem_552 : mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1) ⊔ mvpolyPolyDef_42 (convexMeasureDef_40 0 + (p ^ m : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1) (m + 1) =
    matrixLinearDef_122 p m ⊔ mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1) := by
  rw [matrixLinearDef_122, sup_right_comm, sup_eq_right.2 (matrix_linear_le_lem_1470 _ m.le_succ), matrix_linear_eq_lem_1652, matrix_linear_eq_lem_1652, mvpolyPolyDef_42, Nat.add_sub_cancel]
  have self := fun v : IsSubmoduleIffPred42 p m => Submodule.mem_span_singleton_self (R := ZMod (p ^ (m + 1))) v
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact add_mem (Submodule.mem_sup_left (self _)) (Submodule.mem_sup_right (self _))
  · exact (add_mem_cancel_left (Submodule.mem_sup_left (self _))).1 (Submodule.mem_sup_right (self _))

theorem zmod_eq_lem_326 : mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1) ⊓ mvpolyPolyDef_42 (convexMeasureDef_40 0 + (p ^ m : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1) (m + 1) =
    matrixLinearDef_122 p m ⊓ mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1) := by
  rw [matrixLinearDef_122, sup_inf_assoc_of_le _ (matrix_linear_le_lem_1470 _ m.le_succ), (disjoint_zmod_eq_lem (m + 1) 1).symm.eq_bot, sup_bot_eq]
  refine le_antisymm ?_ (le_inf (matrix_linear_le_lem_1470 _ m.le_succ) ?_)
  · rw [matrix_linear_eq_lem_1652, matrix_linear_eq_lem_1652]
    rintro _ ⟨hw, hw'⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw'
    have one : (p : ZMod (p ^ (m + 1))) ^ m * c = 0 := by
      have off := MatrixLinearNs2354.supp_iff_lem_42.1 (submodule_disjoint_le_lem zero_ne_one (m + 1) (matrix_linear_eq_lem_1652 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) ▸ hw))
      rw [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply] at off
      simpa [mul_comm] using off
    obtain ⟨e, rfl⟩ := (MatrixLinearNs1184.zmod_iff_lem le_rfl m c).1 (MatrixLinearNs1184.zmod_iff_lem_46.2 one)
    rw [smul_add, smul_smul, mul_comm _ (_ ^ m), one, _root_.zero_smul, add_zero, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [matrix_linear_eq_lem_1652, mvpolyPolyDef_42, Nat.add_sub_cancel_left, pow_one, Submodule.span_singleton_le_iff_mem,
      Submodule.mem_span_singleton]
    refine ⟨p, ?_⟩
    rw [smul_add, smul_smul, ← pow_succ', MatrixLinearNs1184.witt_subspace_eq_zero_lem_4 le_rfl, _root_.zero_smul, add_zero]

variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {ζ : CoreArithmeticNs3798 p m → M.F} (h : MatrixLinearNs722 m κ ζ)
include h

theorem zmod_eq_lem_964 : ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) m) ⊞₂ ζ (mvpolyPolyDef_42 (convexMeasureDef_40 1) 1) = ζ (matrixLinearDef_122 p m) :=
  h.matrix_linear_eq_of_disjoint_lem_4 (.inl (submodule_eq_lem_286 _ _)) (.inl (submodule_eq_lem_286 _ _)) (disjoint_zmod_eq_lem _ _)

theorem zmod_eq_lem_718 : ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1)) ⊞₂ ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0 + (p ^ m : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1) (m + 1)) =
    ζ (matrixLinearDef_122 p m) ⊞₂ ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1)) := by
  rw [h.mod _ _ (.inl (submodule_eq_lem_286 _ _)) (.inl (submodule_eq_lem_286 _ _)), h.mod _ _ (.inl prime_le_lem_112) (.inl (submodule_eq_lem_286 _ _)), zmod_eq_lem_552,
    zmod_eq_lem_326]

theorem matrix_linear_prop_lem_648 {l : ℕ} (hl : l = 0 ∨ l = 1) :
    FilteredRingGrading.WittSubspacePointsNs4 (ζ (mvpolyPolyDef_42 (convexMeasureDef_40 l) (m + 1))) (ζ (hyp 1 l)) (ζ (matrixLinearDef_122 p m)) := by
  rw [matrix_linear_eq_lem_1652]
  refine h.polynomial_rings_prop_lem_2038 (Submodule.fg_span_singleton _) (submodule_eq_lem_464 1 l) (matrix_linear_eq_lem_7954 1 l) (.inl prime_le_lem_112)
    (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases hl with rfl | rfl
  · exact sup_le_sup (le_inf le_sup_left (submodule_prime_ne_lem _ _)) (le_inf le_sup_right (submodule_disjoint_le_lem one_ne_zero _))
  · rw [sup_comm (matrixLinearDef_122 p m ⊓ _)]
    exact sup_le_sup (le_inf le_sup_left (submodule_disjoint_le_lem zero_ne_one _)) (le_inf le_sup_right (submodule_prime_ne_lem _ _))

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureNs192
