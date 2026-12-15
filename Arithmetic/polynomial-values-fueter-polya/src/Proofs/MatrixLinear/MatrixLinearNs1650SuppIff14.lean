module

public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62
public import Proofs.MatrixLinear.MatrixLinearNs1650Low
public import Proofs.MatrixLinear.MatrixLinearNs2036RingCoreArithmetic62

@[expose] public section

open Filter
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} {k k' : ℕ →₀ ℤ} {g : MatrixLinearNs806 p m}

theorem supp_iff_lem_14 {c : ℤ} {v : IsSubmoduleIffPred42 p m} : v ∈ suppAbsDef p m k c ↔ ∀ l, k l ≠ c → v l = 0 := Finsupp.mem_supported' _ _

theorem submodule_iff_lem_114 {N : CoreArithmeticNs3798 p m} {v : IsSubmoduleIffPred42 p m} : v ∈ matrix_linear_eq_lem_120 g N ↔ g.1.symm v ∈ N := Submodule.mem_map_equiv _

theorem submodule_eq_lem_230 {N N' : CoreArithmeticNs3798 p m} (h : ∀ v, g.1 v ∈ N' ↔ v ∈ N) : matrix_linear_eq_lem_120 g N = N' :=
  Submodule.ext fun v => by rw [submodule_iff_lem_114, ← h, LinearEquiv.apply_symm_apply]

theorem submodule_eq_lem_302 (g : MatrixLinearNs806 p m) (v : IsSubmoduleIffPred42 p m) : matrix_linear_eq_lem_120 g (coreArithmeticDef_62 v) = coreArithmeticDef_62 (g.1 v) := by
  rw [matrix_linear_eq_lem_120, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]

theorem matrix_linear_ne_zero_lem_858 (l : ℕ) : MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l = convexMeasureDef_40 l := rfl
theorem MatrixLinearNs806.matrix_linear_eq_lem_154 (g g' : MatrixLinearNs806 p m) (v : IsSubmoduleIffPred42 p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem MatrixLinearNs614.mul {g' : MatrixLinearNs806 p m} {k'' : ℕ →₀ ℤ} (h : MatrixLinearNs614 g k' k'') (h' : MatrixLinearNs614 g' k k') : MatrixLinearNs614 (g * g') k k'' :=
  fun c => by rw [← h c, ← h' c, matrix_linear_eq_lem_120, matrix_linear_eq_lem_120, matrix_linear_eq_lem_120, ← Submodule.map_comp]; rfl
theorem matrix_linear_eq_lem_6092 {N : CoreArithmeticNs3798 p m} {c : ℤ} (h : N ≤ suppAbsDef p m k c) : WittSubspaceNs908 k N :=
  le_antisymm (le_iSup_of_le c (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem matrix_linear_eq_zero_lem_1020 (a : ℕ) (u : IsSubmoduleIffPred42 p m) : (convexMeasureDef_476 a u).1 (convexMeasureDef_40 a) = convexMeasureDef_40 a + u.erase a := by
  rw [matrix_linear_eq_lem_12624, Finsupp.single_eq_same, one_smul]
theorem matrix_linear_ne_lem_112 {a : ℕ} (u : IsSubmoduleIffPred42 p m) {v : IsSubmoduleIffPred42 p m} (h : v a = 0) : (convexMeasureDef_476 a u).1 v = v := by
  rw [matrix_linear_eq_lem_12624, h, zero_smul, add_zero]
theorem matrix_linear_eq_lem_5404 {a l : ℕ} (u : IsSubmoduleIffPred42 p m) (h : l ≠ a) : (convexMeasureDef_476 a u).1 (convexMeasureDef_40 l) = convexMeasureDef_40 l :=
  matrix_linear_ne_lem_112 u (Finsupp.single_eq_of_ne h.symm)
theorem matrix_linear_mem_lem_1276 (a : ℕ) (u v : IsSubmoduleIffPred42 p m) : (convexMeasureDef_476 a u).1 v a = v a := by simp [matrix_linear_eq_lem_12624]
theorem submodule_abs_zmod_eq_lem {a : ℕ} {u : IsSubmoduleIffPred42 p m} (h : u.erase a ∈ suppAbsDef p m k (k a)) : MatrixLinearNs614 (convexMeasureDef_476 a u) k k := fun c =>
  submodule_eq_lem_230 fun v => by
    rcases eq_or_ne (k a) c with rfl | ne
    · rw [matrix_linear_eq_lem_12624, Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h)]
    · refine ⟨fun H => ?_, fun H => ?_⟩
      · rwa [matrix_linear_ne_lem_112 u ((matrix_linear_mem_lem_1276 a u v).symm.trans (supp_iff_lem_14.1 H a ne))] at H
      · rwa [matrix_linear_ne_lem_112 u (supp_iff_lem_14.1 H a ne)]

def zmodZmodDef_192 (b : ℕ) (u : (ZMod (p ^ (m + 1)))ˣ) : MatrixLinearNs806 p m :=
  MatrixLinearNs2036.matrixLinearDef_462 (Finsupp.lapply b) ((u.1 - 1) • convexMeasureDef_40 b) (by simp)
    ((eventually_gt_atTop b).mono fun l hl => by simp [Finsupp.single_eq_of_ne hl.ne])
variable {a b l : ℕ} (u : (ZMod (p ^ (m + 1)))ˣ)
theorem matrix_linear_eq_lem_10348 (v : IsSubmoduleIffPred42 p m) : (zmodZmodDef_192 b u).1 v = v + v b • (u.1 - 1) • convexMeasureDef_40 b := MatrixLinearNs2036.matrix_linear_eq_lem_7828 _ _ v
theorem matrix_linear_ne_lem_42 (v : IsSubmoduleIffPred42 p m) : (zmodZmodDef_192 b u).1 v b = u * v b := by
  simp [matrix_linear_eq_lem_10348, sub_mul, mul_comm (v b)]
theorem matrix_linear_eq_lem_10976 (h : l ≠ b) (v : IsSubmoduleIffPred42 p m) : (zmodZmodDef_192 b u).1 v l = v l := by
  simp [matrix_linear_eq_lem_10348, Finsupp.single_eq_of_ne h]
theorem matrix_linear_ne_lem_6 : (zmodZmodDef_192 b u).1 (convexMeasureDef_40 b) = u.1 • convexMeasureDef_40 b := by
  rw [matrix_linear_eq_lem_10348, Finsupp.single_eq_same, one_smul, sub_smul, one_smul, add_sub_cancel]
theorem matrix_linear_iff_lem_1036 (h : l ≠ b) : (zmodZmodDef_192 b u).1 (convexMeasureDef_40 l) = convexMeasureDef_40 l := by
  rw [matrix_linear_eq_lem_10348, Finsupp.single_eq_of_ne h.symm, zero_smul, add_zero]
theorem abs_iff_lem_134 (v : IsSubmoduleIffPred42 p m) (l : ℕ) : (zmodZmodDef_192 b u).1 v l = 0 ↔ v l = 0 := by
  rcases eq_or_ne l b with rfl | h
  · rw [matrix_linear_ne_lem_42, Units.mul_right_eq_zero]
  · rw [matrix_linear_eq_lem_10976 u h]
theorem matrix_linear_eq_lem_4356 (b : ℕ) (k : ℕ →₀ ℤ) : MatrixLinearNs614 (zmodZmodDef_192 b u) k k := fun _ =>
  submodule_eq_lem_230 fun v => by simp only [supp_iff_lem_14, abs_iff_lem_134]

def matrixLinearDef_956 (p m a b : ℕ) : MatrixLinearNs806 p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), ((eventually_ne_atTop a).and (eventually_ne_atTop b)).mono fun l hl => by
    rw [Finsupp.domLCongr_single, Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]⟩
theorem matrix_linear_exists_lem_1338 (a b l : ℕ) : (matrixLinearDef_956 p m a b).1 (convexMeasureDef_40 l) = convexMeasureDef_40 (Equiv.swap a b l) := Finsupp.domLCongr_single ..

theorem matrix_linear_ne_zero_lem_24 (h : a ≠ b) : ∃ g : MatrixLinearNs806 p m, MatrixLinearNs370.matrix_linear_exists_lem g 0 = convexMeasureDef_40 a ∧ MatrixLinearNs370.matrix_linear_exists_lem g 1 = convexMeasureDef_40 b := by
  refine ⟨matrixLinearDef_956 p m 0 a * matrixLinearDef_956 p m 1 (Equiv.swap 0 a b), ?_, ?_⟩
  · have : Equiv.swap 0 a b ≠ 0 := fun e => h (by simpa using (Equiv.swap_apply_eq_iff.1 e).symm)
    rw [MatrixLinearNs370.matrix_linear_exists_lem, MatrixLinearNs806.matrix_linear_eq_lem_154, matrix_linear_exists_lem_1338, Equiv.swap_apply_of_ne_of_ne zero_ne_one this.symm, matrix_linear_exists_lem_1338,
      Equiv.swap_apply_left]
  · rw [MatrixLinearNs370.matrix_linear_exists_lem, MatrixLinearNs806.matrix_linear_eq_lem_154, matrix_linear_exists_lem_1338, Equiv.swap_apply_left, matrix_linear_exists_lem_1338, Equiv.swap_apply_self]

end PlacedTensorLiouville.MatrixLinearNs1650
