module

public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650LowPart2
public import Proofs.MatrixLinear.MatrixLinearNs2036RingCoreArithmetic62Part2

@[expose] public section

open Filter
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} {k k' : ℕ →₀ ℤ} {g : MatrixLinearNs806 p m}

theorem supp_iff_lem_14 {c : ℤ} {v : IsSubmoduleIffPred42 p m} : v ∈ suppAbsDef p m k c ↔ ∀ l, k l ≠ c → v l = 0 :=
  Finsupp.mem_supported' _ _

theorem submodule_eq_lem_230 {N N' : CoreArithmeticNs3798 p m} (h : ∀ v, g.1 v ∈ N' ↔ v ∈ N) : matrix_linear_eq_lem_120 g N = N' := by
  ext v; rw [matrix_linear_eq_lem_120, Submodule.mem_map_equiv, ← h, LinearEquiv.apply_symm_apply]

theorem submodule_eq_lem_302 (g : MatrixLinearNs806 p m) (v : IsSubmoduleIffPred42 p m) : matrix_linear_eq_lem_120 g (coreArithmeticDef_62 v) = coreArithmeticDef_62 (g.1 v) := by
  rw [matrix_linear_eq_lem_120, Submodule.map_span, Set.image_singleton]; rfl

theorem matrix_linear_ne_zero_lem_858 (l : ℕ) : MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l = convexMeasureDef_40 l := rfl
theorem MatrixLinearNs806.matrix_linear_eq_lem_154 (g g' : MatrixLinearNs806 p m) (v : IsSubmoduleIffPred42 p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem MatrixLinearNs614.mul {g' : MatrixLinearNs806 p m} {k'' : ℕ →₀ ℤ} (h : MatrixLinearNs614 g k' k'') (h' : MatrixLinearNs614 g' k k') :
    MatrixLinearNs614 (g * g') k k'' := fun c => by
  rw [← h c, ← h' c]
  exact Submodule.map_comp (g'.1 : IsSubmoduleIffPred42 p m →ₗ[_] IsSubmoduleIffPred42 p m) g.1.toLinearMap _
theorem matrix_linear_eq_lem_6092 {N : CoreArithmeticNs3798 p m} {c : ℤ} (h : N ≤ suppAbsDef p m k c) : WittSubspaceNs908 k N :=
  le_antisymm (le_iSup_of_le c (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem matrix_linear_eq_zero_lem_1020 (a : ℕ) (u : IsSubmoduleIffPred42 p m) : (convexMeasureDef_476 a u).1 (convexMeasureDef_40 a) = convexMeasureDef_40 a + u.erase a := by
  simp [matrix_linear_eq_lem_12624]
theorem matrix_linear_ne_lem_112 {a : ℕ} (u : IsSubmoduleIffPred42 p m) {v : IsSubmoduleIffPred42 p m} (h : v a = 0) : (convexMeasureDef_476 a u).1 v = v := by
  simp [matrix_linear_eq_lem_12624, h]
theorem matrix_linear_eq_lem_5404 {a l : ℕ} (u : IsSubmoduleIffPred42 p m) (h : l ≠ a) : (convexMeasureDef_476 a u).1 (convexMeasureDef_40 l) = convexMeasureDef_40 l :=
  matrix_linear_ne_lem_112 u (by simp [h])
theorem submodule_abs_zmod_eq_lem {a : ℕ} {u : IsSubmoduleIffPred42 p m} (h : u.erase a ∈ suppAbsDef p m k (k a)) : MatrixLinearNs614 (convexMeasureDef_476 a u) k k :=
  fun c => submodule_eq_lem_230 fun v => by
  rw [matrix_linear_eq_lem_12624]
  rcases eq_or_ne (k a) c with rfl | hc
  · exact Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h)
  · have e : ∀ w ∈ suppAbsDef p m k c, w a = 0 := fun w hw => supp_iff_lem_14.1 hw a hc
    refine ⟨fun core_arithmetic_eq_lem_15176 => ?_, fun core_arithmetic_eq_lem_15176 => by simpa [e _ core_arithmetic_eq_lem_15176]⟩
    have := e _ core_arithmetic_eq_lem_15176
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_same, smul_zero,
      add_zero] at this
    simpa [this] using core_arithmetic_eq_lem_15176

def zmodZmodDef_192 (b : ℕ) (u : (ZMod (p ^ (m + 1)))ˣ) : MatrixLinearNs806 p m :=
  MatrixLinearNs2036.matrixLinearDef_462 (Finsupp.lapply b) ((u.1 - 1) • convexMeasureDef_40 b) (by simp)
    ((eventually_gt_atTop b).mono fun l hl => by simp [Finsupp.single_eq_of_ne hl.ne])
variable {a b l : ℕ} (u : (ZMod (p ^ (m + 1)))ˣ)
theorem matrix_linear_eq_lem_10348 (v : IsSubmoduleIffPred42 p m) : (zmodZmodDef_192 b u).1 v = v + v b • (u.1 - 1) • convexMeasureDef_40 b :=
  MatrixLinearNs2036.matrix_linear_eq_lem_7828 _ _ v
theorem matrix_linear_ne_lem_6 : (zmodZmodDef_192 b u).1 (convexMeasureDef_40 b) = u.1 • convexMeasureDef_40 b := by
  rw [matrix_linear_eq_lem_10348]; simp [sub_smul]
theorem matrix_linear_iff_lem_1036 (h : l ≠ b) : (zmodZmodDef_192 b u).1 (convexMeasureDef_40 l) = convexMeasureDef_40 l := by
  rw [matrix_linear_eq_lem_10348]; simp [h, h.symm]
theorem abs_iff_lem_134 (v : IsSubmoduleIffPred42 p m) (l : ℕ) : (zmodZmodDef_192 b u).1 v l = 0 ↔ v l = 0 := by
  rw [matrix_linear_eq_lem_10348]
  rcases eq_or_ne l b with rfl | h
  · simp [mul_sub, Units.mul_right_eq_zero]
  · simp [h, h.symm]
theorem matrix_linear_eq_lem_4356 (b : ℕ) (k : ℕ →₀ ℤ) : MatrixLinearNs614 (zmodZmodDef_192 b u) k k :=
  fun _ => submodule_eq_lem_230 fun _ => by simp only [supp_iff_lem_14, abs_iff_lem_134]

def matrixLinearDef_956 (p m a b : ℕ) : MatrixLinearNs806 p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b),
    ((eventually_ne_atTop a).and (eventually_ne_atTop b)).mono fun l hl => by
    rw [Finsupp.domLCongr_single, Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]⟩
theorem matrix_linear_exists_lem_1338 (a b l : ℕ) : (matrixLinearDef_956 p m a b).1 (convexMeasureDef_40 l) = convexMeasureDef_40 (Equiv.swap a b l) :=
  Finsupp.domLCongr_single _ _ _

theorem matrix_linear_ne_zero_lem_24 (h : a ≠ b) :
    ∃ g : MatrixLinearNs806 p m, MatrixLinearNs370.matrix_linear_exists_lem g 0 = convexMeasureDef_40 a ∧ MatrixLinearNs370.matrix_linear_exists_lem g 1 = convexMeasureDef_40 b := by
  have hc : Equiv.swap 0 a b ≠ 0 := by
    rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]; exact h.symm
  refine ⟨matrixLinearDef_956 p m 0 a * matrixLinearDef_956 p m 1 (Equiv.swap 0 a b), ?_, ?_⟩ <;>
    simp only [MatrixLinearNs370.matrix_linear_exists_lem, MatrixLinearNs806.matrix_linear_eq_lem_154, matrix_linear_exists_lem_1338, Equiv.swap_apply_left, Equiv.swap_apply_self,
      Equiv.swap_apply_of_ne_of_ne zero_ne_one hc.symm]

end PlacedTensorLiouville.MatrixLinearNs1650
