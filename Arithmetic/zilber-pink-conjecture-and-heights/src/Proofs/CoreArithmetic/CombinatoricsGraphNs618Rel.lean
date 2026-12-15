module
public import Proofs.MatrixLinear.CombinatoricsGraphNs618SubmoduleIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace MatrixLinearNs1390

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable (A : MatrixLinearNs110)

def rel {κ : Type} [Fintype κ] (S T : (absDef_112 b A).Sub κ) : ℝ≥0∞ :=
  A.M.rel (IsMatrixLinearIffPred b A S) (IsMatrixLinearIffPred b A T) / (Fintype.card D : ℝ≥0∞)

include b in
theorem card_ne_zero_lem : (Fintype.card D : ℝ≥0∞) ≠ 0 := by
  haveI := b.index_nonempty
  exact_mod_cast Fintype.card_ne_zero

theorem core_arithmetic_prop_lem_2148 : ConvexMeasureStruct74 (absDef_112 b A) (rel b A) where
  convex_measure_eq_zero_lem_766 h := by
    rw [rel, A.M.convex_measure_eq_zero_lem_766 (inj_iff_lem_6.2 h), ENNReal.zero_div]
  prop_fld_2318 S T := by
    rw [rel, rel, matrix_linear_eq_lem_2166, A.M.prop_fld_2318]
  rel_add hCB hBA := by
    rw [rel, rel, rel, A.M.rel_add (inj_iff_lem_6.2 hCB) (inj_iff_lem_6.2 hBA), ENNReal.add_div]
  rel_map t S T := by
    rw [rel, rel, matrix_linear_eq_lem_3712, matrix_linear_eq_of_matrix_lem_216, matrix_linear_eq_of_matrix_lem_1226, A.M.rel_map]

def IsCoreArithmeticIffPred98 : CoreArithmeticNs3730.{0} L := CoreArithmeticNs3730.convexMeasureDef_16 (absDef_112 b A) (rel b A) (core_arithmetic_prop_lem_2148 b A)

variable {b A}

theorem core_arithmetic_eq_zero_lem_190 {κ : Type} [Fintype κ] {S T : (absDef_112 b A).Sub κ} :
    rel b A S T = 0 ↔ A.M.rel (IsMatrixLinearIffPred b A S) (IsMatrixLinearIffPred b A T) = 0 := by
  rw [rel, ENNReal.div_eq_zero_iff]
  simp [ENNReal.natCast_ne_top]

theorem core_arithmetic_ne_lem_82 {κ : Type} [Fintype κ] (f g : ℕ → (absDef_112 b A).Sub κ)
    (h : (⨆ n, rel b A (f n) (g n)) ≠ ∞) : (⨆ n, A.M.rel (IsMatrixLinearIffPred b A (f n)) (IsMatrixLinearIffPred b A (g n))) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card D)) h) ?_
  refine iSup_le fun n => ?_
  calc A.M.rel (IsMatrixLinearIffPred b A (f n)) (IsMatrixLinearIffPred b A (g n))
      = (Fintype.card D : ℝ≥0∞) * rel b A (f n) (g n) := by
        rw [rel, ENNReal.mul_div_cancel (card_ne_zero_lem b) (ENNReal.natCast_ne_top _)]
    _ ≤ (Fintype.card D : ℝ≥0∞) * ⨆ n, rel b A (f n) (g n) := by
        gcongr
        exact le_iSup (fun n => rel b A (f n) (g n)) n

theorem core_arithmetic_prop_of_tendsto_lem_16 {κ : Type} [Fintype κ] [DecidableEq κ] (B : A.M.Sub (κ × D))
    (X : ℕ → (absDef_112 b A).Sub κ) (u : ℕ → ℝ≥0∞) (hu : Tendsto u atTop (𝓝 0))
    (hle : ∀ n, A.M.rel B (IsMatrixLinearIffPred b A (X n)) + A.M.rel (IsMatrixLinearIffPred b A (X n)) B ≤ u n) : CoreArithmeticNs50 b A B := by
  intro a
  have hX : ∀ n, (IsMatrixLinearIffPred b A (X n)).map (matrixDef_8 b (a • (1 : Matrix κ κ L))) ≤ IsMatrixLinearIffPred b A (X n) := fun n => by
    rw [← matrix_linear_eq_of_matrix_lem_216]; exact inj_iff_lem_6.2 (matrix_le_lem_238 a (X n))
  have hb : ∀ n, A.M.rel (B.map (matrixDef_8 b (a • (1 : Matrix κ κ L)))) B ≤ u n := fun n => by
    set t := matrixDef_8 b (a • (1 : Matrix κ κ L))
    calc A.M.rel (B.map t) B
        ≤ A.M.rel (B.map t) ((IsMatrixLinearIffPred b A (X n)).map t) + A.M.rel ((IsMatrixLinearIffPred b A (X n)).map t) B :=
          CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
      _ ≤ A.M.rel B (IsMatrixLinearIffPred b A (X n)) + (A.M.rel ((IsMatrixLinearIffPred b A (X n)).map t) (IsMatrixLinearIffPred b A (X n)) +
            A.M.rel (IsMatrixLinearIffPred b A (X n)) B) := by
          gcongr
          · exact CoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _ _
          · exact CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
      _ = A.M.rel B (IsMatrixLinearIffPred b A (X n)) + A.M.rel (IsMatrixLinearIffPred b A (X n)) B := by
          rw [A.M.convex_measure_eq_zero_lem_766 (hX n), zero_add]
      _ ≤ u n := hle n
  exact A.M.strict (le_antisymm (ge_of_tendsto' hu hb) (by simp))

include b in
theorem tendsto_card_iff_lem_2 {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => u n / (Fintype.card D : ℝ≥0∞)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.div_const hu (Or.inr (card_ne_zero_lem b))
  rwa [ENNReal.zero_div] at h

theorem core_arithmetic_prop_lem_1188 : (IsCoreArithmeticIffPred98 b A).CompleteVarieties where
  up := by
    intro κ _ X hX supp_coeff_le_of_mvpoly_poly_lem_80
    classical
    obtain ⟨B, hB0, hBt⟩ := A.M.complete.up (fun n => IsMatrixLinearIffPred b A (X n))
      (fun m n h => inj_iff_lem_6.2 (hX h)) (core_arithmetic_ne_lem_82 X (fun _ => X 0) supp_coeff_le_of_mvpoly_poly_lem_80)
    have hs : CoreArithmeticNs50 b A B := core_arithmetic_prop_of_tendsto_lem_16 B X _ hBt fun n => le_of_eq (by rw [hB0 n, add_zero])
    refine ⟨matrixLinearDef_1198 B hs, fun n => ?_, ?_⟩
    · show rel b A (X n) (matrixLinearDef_1198 B hs) = 0
      refine core_arithmetic_eq_zero_lem_190.2 ?_
      rw [matrix_linear_eq_lem_13578]; exact hB0 n
    · show Tendsto (fun n => rel b A (matrixLinearDef_1198 B hs) (X n)) atTop (𝓝 0)
      simp only [rel, matrix_linear_eq_lem_13578]
      exact tendsto_card_iff_lem_2 (b := b) hBt
  down := by
    intro κ _ X hX supp_coeff_le_of_mvpoly_poly_lem_80
    classical
    obtain ⟨B, hB0, hBt⟩ := A.M.complete.down (fun n => IsMatrixLinearIffPred b A (X n))
      (fun m n h => inj_iff_lem_6.2 (hX h)) (core_arithmetic_ne_lem_82 (fun _ => X 0) X supp_coeff_le_of_mvpoly_poly_lem_80)
    have hs : CoreArithmeticNs50 b A B := core_arithmetic_prop_of_tendsto_lem_16 B X _ hBt fun n => le_of_eq (by rw [hB0 n, zero_add])
    refine ⟨matrixLinearDef_1198 B hs, fun n => ?_, ?_⟩
    · show rel b A (matrixLinearDef_1198 B hs) (X n) = 0
      refine core_arithmetic_eq_zero_lem_190.2 ?_
      rw [matrix_linear_eq_lem_13578]; exact hB0 n
    · show Tendsto (fun n => rel b A (X n) (matrixLinearDef_1198 B hs)) atTop (𝓝 0)
      simp only [rel, matrix_linear_eq_lem_13578]
      exact tendsto_card_iff_lem_2 (b := b) hBt

theorem core_arithmetic_prop_lem_2730 : ConvexMeasureStruct120 (IsCoreArithmeticIffPred98 b A) where
  strict h := inj_iff_lem_6.1 (A.M.strict (core_arithmetic_eq_zero_lem_190.1 h))
  complete := core_arithmetic_prop_lem_1188
  fin := (ENNReal.div_lt_top (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) (card_ne_zero_lem b)).ne

variable (b A) in
def coreArithmeticDef_746 : ConvexMeasureNs826.{0} L := ConvexMeasureNs826.convexMeasureDef_16 (IsCoreArithmeticIffPred98 b A) core_arithmetic_prop_lem_2730

def coreArithmeticDef_978 (κ : Type) [Fintype κ] : BoundedLatticeHom ((coreArithmeticDef_746 b A).Sub κ) (A.M.Sub (κ × D)) where
  toFun := IsMatrixLinearIffPred b A
  map_sup' := matrix_linear_eq_lem_3712
  map_inf' := matrix_linear_eq_lem_2166
  map_top' := matrix_eq_lem_832
  map_bot' := matrix_linear_eq_lem_13018

include b in
theorem card_ne_zero_lem_38 : (Fintype.card D : ℝ) ≠ 0 := by
  haveI := b.index_nonempty
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem card_eq_lem_58 {κ : Type} [Fintype κ] (S : (coreArithmeticDef_746 b A).Sub κ) :
    ConvexMeasureNs826.matrixLinearDef_900 (IsMatrixLinearIffPred b A S) = Fintype.card D * ConvexMeasureNs826.matrixLinearDef_900 S := by
  show (A.M.rel (IsMatrixLinearIffPred b A S) ⊥).toReal = Fintype.card D *
    (A.M.rel (IsMatrixLinearIffPred b A S) (IsMatrixLinearIffPred b A ⊥) / (Fintype.card D : ℝ≥0∞)).toReal
  rw [matrix_linear_eq_lem_13018, ENNReal.toReal_div, ENNReal.toReal_natCast,
    mul_div_assoc', mul_div_cancel_left₀ _ (card_ne_zero_lem_38 (b := b))]

theorem core_arithmetic_eq_lem_3622 : (coreArithmeticDef_746 b A).mass_2 = 1 := by
  have h := card_eq_lem_58 (⊤ : (coreArithmeticDef_746 b A).Sub Unit)
  have ht : IsMatrixLinearIffPred b A (⊤ : (coreArithmeticDef_746 b A).Sub Unit) = ⊤ := matrix_eq_lem_832
  rw [ht, ConvexMeasureNs826.card_eq_lem_38, A.mass, Fintype.card_prod, Fintype.card_unit, one_mul] at h
  exact (mul_left_cancel₀ (card_ne_zero_lem_38 (b := b)) h).symm

end MatrixLinearNs1390

end AnalyticZeroFree.Field
