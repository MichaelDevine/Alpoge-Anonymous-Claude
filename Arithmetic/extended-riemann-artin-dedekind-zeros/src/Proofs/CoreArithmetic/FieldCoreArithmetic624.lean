module
public import Proofs.MatrixLinear.FieldSubmoduleAbsMem

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

attribute [local instance 2000] Pi.Function.module CoreArithmeticNs170.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : Closed2)
  {κ : Type} [Fintype κ]

def coreArithmeticDef_624 (f : ℕ) {κ : Type} [Fintype κ] (A B : (matrixLinearDef_1354 ω T).Sub κ) : ℝ≥0∞ :=
  T.rel (IsMatrixLinearIffPred54 ω T κ A) (IsMatrixLinearIffPred54 ω T κ B) / f

theorem core_arithmetic_prop_lem_682 (f : ℕ) : ConvexMeasureStruct74 (matrixLinearDef_1354 ω T) (coreArithmeticDef_624 ω T f) where
  convex_measure_eq_zero_lem_766 h := by
    rw [coreArithmeticDef_624, T.convex_measure_eq_zero_lem_766 ((submodule_iff_lem_36 ω T).mpr h), ENNReal.zero_div]
  prop_fld_2318 A B := by
    rw [coreArithmeticDef_624, coreArithmeticDef_624, submodule_eq_lem_296, T.prop_fld_2318]
  rel_add hCB hBA := by
    rw [coreArithmeticDef_624, coreArithmeticDef_624, coreArithmeticDef_624, T.rel_add ((submodule_iff_lem_36 ω T).mpr hCB) ((submodule_iff_lem_36 ω T).mpr hBA), ENNReal.add_div]
  rel_map t A B := by
    rw [coreArithmeticDef_624, coreArithmeticDef_624, submodule_matrix_eq_lem, matrix_linear_eq_of_matrix_lem_1152, matrix_linear_eq_of_matrix_lem_978, matrixMatrixDef_244, matrixDef_162, T.rel_map]

def IsTendstoEqPred24 (f : ℕ) : CoreArithmeticNs3730 ℤ := CoreArithmeticNs3730.convexMeasureDef_16 (matrixLinearDef_1354 ω T) (coreArithmeticDef_624 ω T f) (core_arithmetic_prop_lem_682 ω T f)

theorem core_arithmetic_prop_of_tendsto_lem_16 [DecidableEq κ] {S : T.Sub (κ × D)} (A : ℕ → T.Sub (κ × D))
    (hA : ∀ n, IsMatrixLePred38 T ω (A n))
    (h : Tendsto (fun n => T.rel S (A n) + T.rel (A n) S) atTop (𝓝 0)) : IsMatrixLePred38 T ω S := by
  intro a
  apply T.strict
  refine le_antisymm (ge_of_tendsto' h fun n => ?_) (zero_le)
  calc T.rel (matrixDef_708 T ω a S) S
      ≤ T.rel (matrixDef_708 T ω a S) (matrixDef_708 T ω a (A n)) + T.rel (matrixDef_708 T ω a (A n)) S :=
        CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
    _ ≤ T.rel S (A n) + (T.rel (matrixDef_708 T ω a (A n)) (A n) + T.rel (A n) S) :=
        add_le_add (CoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _ _) (CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _)
    _ = T.rel S (A n) + T.rel (A n) S := by
        rw [T.convex_measure_eq_zero_lem_766 (hA n a), zero_add]

theorem core_arithmetic_eq_lem_7206 {f : ℕ} (hf : 0 < f) (A B : (matrixLinearDef_1354 ω T).Sub κ) :
    T.rel (IsMatrixLinearIffPred54 ω T κ A) (IsMatrixLinearIffPred54 ω T κ B) = f * coreArithmeticDef_624 ω T f A B :=
  (ENNReal.mul_div_cancel (by exact_mod_cast hf.ne') (ENNReal.natCast_ne_top f)).symm

theorem abs_le_lem_744 {f : ℕ} (hf : 0 < f) {A B : (matrixLinearDef_1354 ω T).Sub κ} (h : coreArithmeticDef_624 ω T f A B = 0) : A ≤ B := by
  rw [coreArithmeticDef_624, ENNReal.div_eq_zero_iff] at h
  rcases h with h | h
  · exact (submodule_iff_lem_36 ω T).mp (T.strict h)
  · exact absurd h (ENNReal.natCast_ne_top f)

theorem core_arithmetic_prop_lem_1226 {f : ℕ} (hf : 0 < f) : (IsTendstoEqPred24 ω T f).CompleteVarieties where
  up {κ} _ A hA hb := by
    classical
    obtain ⟨S, h0, hl⟩ := T.complete.up (fun n => IsMatrixLinearIffPred54 ω T κ (A n))
      (fun m n h => (submodule_iff_lem_36 ω T).mpr (hA h)) (by
        rw [iSup_congr fun n => core_arithmetic_eq_lem_7206 ω T hf (A n) (A 0), ← ENNReal.mul_iSup]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    obtain ⟨B, rfl⟩ := (matrix_linear_iff_lem_434 ω T S).mpr (core_arithmetic_prop_of_tendsto_lem_16 ω T _
      (fun n => (matrix_linear_iff_lem_434 ω T _).mp ⟨A n, rfl⟩) (by simpa [h0] using hl))
    refine ⟨B, fun n => ?_, ?_⟩
    · change T.rel _ _ / f = 0
      rw [h0 n, ENNReal.zero_div]
    · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by exact_mod_cast hf.ne'))
      rwa [ENNReal.zero_div] at this
  down {κ} _ A hA hb := by
    classical
    obtain ⟨S, h0, hl⟩ := T.complete.down (fun n => IsMatrixLinearIffPred54 ω T κ (A n))
      (fun m n h => (submodule_iff_lem_36 ω T).mpr (hA h)) (by
        rw [iSup_congr fun n => core_arithmetic_eq_lem_7206 ω T hf (A 0) (A n), ← ENNReal.mul_iSup]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    obtain ⟨B, rfl⟩ := (matrix_linear_iff_lem_434 ω T S).mpr (core_arithmetic_prop_of_tendsto_lem_16 ω T _
      (fun n => (matrix_linear_iff_lem_434 ω T _).mp ⟨A n, rfl⟩) (by simpa [h0] using hl))
    refine ⟨B, fun n => ?_, ?_⟩
    · change T.rel _ _ / f = 0
      rw [h0 n, ENNReal.zero_div]
    · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by exact_mod_cast hf.ne'))
      rwa [ENNReal.zero_div] at this

def coreArithmeticDef_2730 (f : ℕ) (hf : 0 < f) : CoreArithmeticNs3872.{0} ℤ where
  toCoreArithmeticNs3730 := IsTendstoEqPred24 ω T f
  strict h := abs_le_lem_744 ω T hf h
  complete := core_arithmetic_prop_lem_1226 ω T hf

end AnalyticZeroFree.Field
