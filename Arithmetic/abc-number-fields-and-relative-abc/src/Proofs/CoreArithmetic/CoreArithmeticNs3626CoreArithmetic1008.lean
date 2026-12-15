import Proofs.WittSubspace.CoreArithmeticNs3626WittSubspaceEq

open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (primeZmodDef_40)

namespace CoreArithmeticNs382

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

abbrev coreArithmeticDef_1008 (V : Type) [Zero V] : G.CoreArithmeticModNs dep Unit → G.CoreArithmeticModNs dep V := G.CoreArithmeticModNs.map fun _ => (0 : V)

theorem core_arithmetic_eq_lem_13098 {α β : Type} (f : α → β) (x : ArtinGaloisJoinNs α) (l : List (ArtinGaloisJoinNs α)) :
    (ArtinGaloisJoinNs.coreArithmeticDef_104 x l).map f = ArtinGaloisJoinNs.coreArithmeticDef_104 (x.map f) (l.map (ArtinGaloisJoinNs.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (ArtinGaloisJoinNs.inf (y.map f)) ih

theorem core_arithmetic_eq_lem_7822 {α β : Type} (f : α → β) (x : ArtinGaloisJoinNs α) (l : List (ArtinGaloisJoinNs α)) :
    (ArtinGaloisJoinNs.coreArithmeticDef_30 x l).map f = ArtinGaloisJoinNs.coreArithmeticDef_30 (x.map f) (l.map (ArtinGaloisJoinNs.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (ArtinGaloisJoinNs.sup (y.map f)) ih

variable (dep) (s : CoreArithmeticNs3364) (V : Type) [Zero V]

theorem abs_eq_lem_394 : (G.CoreArithmeticNs3364.M dep s (V := Unit)).map (coreArithmeticDef_1008 V) = G.CoreArithmeticNs3364.M dep s (V := V) := by
  unfold G.CoreArithmeticNs3364.M
  split
  · rfl
  · rw [core_arithmetic_eq_lem_13098, List.map_map]
    rfl

theorem core_arithmetic_eq_lem_18718 : (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := Unit)).map (coreArithmeticDef_1008 V) = G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := V) := by
  show ArtinGaloisJoinNs.inf (ArtinGaloisJoinNs.map _ _) (ArtinGaloisJoinNs.map _ _) = _
  rw [abs_eq_lem_394, core_arithmetic_eq_lem_7822, List.map_map]
  rfl

theorem core_arithmetic_prop_lem_908 (ω : ι → ℝ≥0) (γ : ℝ) :
    (G.CoreArithmeticNs3364.S dep s (V := Unit) (.c ω γ)).map (coreArithmeticDef_1008 V) = G.CoreArithmeticNs3364.S dep s (V := V) (.c ω γ) := by
  show ArtinGaloisJoinNs.sup (ArtinGaloisJoinNs.inf (ArtinGaloisJoinNs.map _ _) _) (ArtinGaloisJoinNs.map _ _) = _
  rw [abs_eq_lem_394, core_arithmetic_eq_lem_18718]
  rfl

variable {dep} {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n}
  {κ : ℝ} {l : ℝ≥0} {E : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n)}

omit [Fintype ι] [DecidableEq ι] in
theorem abs_lt_lem_332 {A M : Type} [Zero A] [AddZeroClass M] [SMulWithZero A M] (w : G.MatrixLinearNs1586 dep → M) :
    G.matrix_linear_exists_lem dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.matrix_linear_exists_lem]

omit [Fintype ι] [NeZero p] in
theorem matrix_zmod_eq_lem_30 : Matrix.of (zmodDef_304 dep p) = 1 := by
  ext α γ
  simp [zmodDef_304, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem zmod_eq_lem_140 (hc : WittSubspaceNs702 ζ ξ κ l) (hE : MatrixLinearNs1134 fun ω α => E α ω) (σ : ℝ) :
    matrixDef_172 ξ E (zmodDef_304 dep p) σ ∘ coreArithmeticDef_1008 (ι → WittSubspaceNs46 p) = G.primeZmodDef_38 ζ E σ ∘ coreArithmeticDef_1008 (ι → ZMod (p ^ n)) := by
  funext x
  simp only [Function.comp_apply, matrixDef_172, G.primeZmodDef_38, G.CoreArithmeticModNs.map]
  rw [abs_lt_lem_332, abs_lt_lem_332, matrix_zmod_eq_lem_30, hc.IsAbsExistsPred204.base E _ hE]

end CoreArithmeticNs382
open CoreArithmeticNs382 in
theorem core_arithmetic_eq_lem_11694 : CoreArithmeticNs382 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E hc hE σ s
  have key := zmod_eq_lem_140 hc hE σ
  have hM : (G.CoreArithmeticNs3364.M dep s (V := ι → WittSubspaceNs46 p)).eval (matrixDef_172 ξ E (zmodDef_304 dep p) σ) =
      (G.CoreArithmeticNs3364.M dep s (V := ι → ZMod (p ^ n))).eval (G.primeZmodDef_38 ζ E σ) := by
    rw [← abs_eq_lem_394 dep s (ι → WittSubspaceNs46 p), ← abs_eq_lem_394 dep s (ι → ZMod (p ^ n)), ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, key]
  have hO : (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := ι → WittSubspaceNs46 p)).eval (matrixDef_172 ξ E (zmodDef_304 dep p) σ) =
      (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := ι → ZMod (p ^ n))).eval (G.primeZmodDef_38 ζ E σ) := by
    rw [← core_arithmetic_eq_lem_18718 dep s (ι → WittSubspaceNs46 p), ← core_arithmetic_eq_lem_18718 dep s (ι → ZMod (p ^ n)), ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, key]
  refine ⟨hM, hO, ?_, fun ω γ => ?_⟩
  · simp only [wittSubspaceDef_712, G.zmodDef_352, hM, hO]
  · rw [← core_arithmetic_prop_lem_908 dep s (ι → WittSubspaceNs46 p), ← core_arithmetic_prop_lem_908 dep s (ι → ZMod (p ^ n)), ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, key]

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
