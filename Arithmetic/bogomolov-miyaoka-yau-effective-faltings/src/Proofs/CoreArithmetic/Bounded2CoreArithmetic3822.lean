import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 IsCoreArithmeticExistsPred358)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem core_arithmetic_prop_lem_3822 (hR : WittSubspaceNs928) (hF : CombinatoricsGraphNs776) {a : CoreArithmeticLawsNs2 K dep τ} (hK : K.CoreArithmeticNs1444)
    (V : a.CoreArithmeticLawsNs8) {g : SchemesCurvesNs400} {z : ι → K.C → ℤ} {s t : WittSubspaceNs122 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : MatrixLinearNs2764 (convexMeasureDef_90 g a.F) (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep z) a.F) K.π) :
    K.CoreArithmeticNs3162 a.F (coreArithmeticDef_1100 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.coreArithmeticDef_1504 52)
      90 1 := by
  obtain ⟨h₀, -, -, analyticMatrixDef, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at analyticMatrixDef
  have h_step_hyp_20590 : MatrixLinearNs2764 (convexMeasureDef_90 g a.F) (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep))).carry a.F (coreArithmeticDef_356 K dep z) (coreArithmeticDef_1100 K dep z) g
    (G.wt dep s t) (V.x s t) (K.coreArithmeticDef_1504 60) 99 1 1 a.val_fld_160.1 h_step_hyp_20590 analyticMatrixDef (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (coreArithmeticDef_1100 K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.convex_measure_le_lem_3740 (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂

private theorem core_arithmetic_prop_lem_2328 (hS : IsAbsLePred196) {a : CoreArithmeticLawsNs2 K dep τ} (hK : K.CoreArithmeticNs1444)
    (h_eq_hyp_9522 : WittSubspaceNs8 K dep τ) (V : a.CoreArithmeticLawsNs8) {g : SchemesCurvesNs400} {z : ι → K.C → ℤ} {s t : WittSubspaceNs122 dep → ℝ≥0} (l : ℤ)
    (hw : IsCoreArithmeticExistsPred358 s t)
    (h : K.CoreArithmeticNs3162 a.F (coreArithmeticDef_1100 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.coreArithmeticDef_1504 52) 90 1) :
    a.MatrixLinearNs310 (A.convexMeasureDef_344 g ((V.x s t).step l)) (abs_sum_eq_lem_10 K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK h_eq_hyp_9522 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem core_arithmetic_le_lem_4328 : IsCoreArithmeticEqPred2378 := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK h_eq_hyp_9522 V
  have IsSumEqZeroPred6 : ∀ (g : SchemesCurvesNs400) z s t (l : ℤ), IsCoreArithmeticExistsPred358 s t →
      MatrixLinearNs2764 (convexMeasureDef_90 g a.F) (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep z) a.F) K.π →
      a.MatrixLinearNs310 (A.convexMeasureDef_344 g ((V.x s t).step l)) (abs_sum_eq_lem_10 K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.MatrixLinearNs310 (A.convexMeasureDef_344 g ((V.x s t).step l)) (abs_sum_eq_lem_10 K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := core_arithmetic_prop_lem_3822 hR hF hK V hw.1 hoff
    refine ⟨core_arithmetic_prop_lem_2328 hS hK h_eq_hyp_9522 V l hw hrp, fun hle => core_arithmetic_prop_lem_2328 hS hK h_eq_hyp_9522 V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.ConvexMeasureSitesNs2 x → IsExpAbsLePred8 K a.q a.CombinatoricsGraphNs978 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨IsSumEqZeroPred6, fun x hx => ⟨(IsSumEqZeroPred6 (a.mv x.y) x.y x.s x.t _ hx.2 (a.prop_fld_1470 x.y (hadm x hx))).1,
    ?_⟩⟩
  have hrp := core_arithmetic_prop_lem_3822 hR hF hK V hx.2.1 (a.prop_fld_1470 x.y (hadm x hx))
  have h_le_hyp_860 := V.coreArithmeticDef_804 x.s x.t x.β
  have hb : |((V.core_arithmetic_eq_of_matrix_lem_476 x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.coreArithmeticDef_1504 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [h_le_hyp_860.1, h_le_hyp_860.2]
  have h₁ := hS a hK h_eq_hyp_9522 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.coreArithmeticDef_1504 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
    field_simp [hK.tendsto_eventually_lem_46.ne', (hK.core_arithmetic_le_lem_4584 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.core_arithmetic_le_lem_4584 4) (hK.core_arithmetic_le_lem_48 (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.coreArithmeticDef_1504 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK h_eq_hyp_9522 _ (V.val x) _ (V.coreArithmeticDef_826 x) _ _ _ _ h₁).1 hle le_rfl

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
