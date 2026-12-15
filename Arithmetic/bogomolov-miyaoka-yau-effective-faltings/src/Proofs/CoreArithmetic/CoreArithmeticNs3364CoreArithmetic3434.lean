import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem CoreArithmeticLawsNs2.CoreArithmeticLawsNs8.core_arithmetic_prop_lem_3434 (hR : WittSubspaceNs928) {a : CoreArithmeticLawsNs2 K dep τ} (hK : K.CoreArithmeticNs1444) (V : a.CoreArithmeticLawsNs8)
    {g : SchemesCurvesNs400} {z : ι → ℤ} {s t : WittSubspaceNs122 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : MatrixLinearNs2764 (convexMeasureDef_90 g a.F) (G.matrix_linear_exists_lem dep z a.F) K.π) :
    K.CoreArithmeticNs3162 (G.matrix_linear_exists_lem dep z a.F) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.coreArithmeticDef_1504 52) 90 1 := by
  have L := hR K hK (MatrixLinearNs1586 dep)
  have h₁ := L.mv a.F _ _ _ _ _ g a.val_fld_160.1 (V.rep s t hst).2.1
  have h₂ := L.off _ _ _ _ _ 99 _ hoff h₁
  have h₃ := L.mono _ _ _ _ _ _ 90 _ 1 h₂ (hK.convex_measure_le_lem_3740 (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₃

theorem CoreArithmeticLawsNs2.CoreArithmeticLawsNs8.core_arithmetic_prop_lem_2328 (hS : IsAbsLePred196) {a : CoreArithmeticLawsNs2 K dep τ} (hK : K.CoreArithmeticNs1444)
    (h_eq_hyp_9522 : WittSubspaceNs8 K dep τ) (V : a.CoreArithmeticLawsNs8) {g : SchemesCurvesNs400} {z : ι → ℤ} {s t : WittSubspaceNs122 dep → ℝ≥0} (l : ℤ)
    (hw : IsCoreArithmeticExistsPred358 s t)
    (h : K.CoreArithmeticNs3162 (G.matrix_linear_exists_lem dep z a.F) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.coreArithmeticDef_1504 52) 90 1) :
    a.MatrixLinearNs310 (convexMeasureDef_344 A g ((V.x s t).step l)) (a.abs_sum_eq_lem_10 z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK h_eq_hyp_9522 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem core_arithmetic_le_lem_4328 : IsCoreArithmeticEqPred2378 := by
  intro _ hR hF hS hO A d n ι _ _ K dep τ a hK h_eq_hyp_9522 V
  have IsSumEqZeroPred6 : ∀ (g : SchemesCurvesNs400) z s t (l : ℤ), IsCoreArithmeticExistsPred358 s t → MatrixLinearNs2764 (convexMeasureDef_90 g a.F) (G.matrix_linear_exists_lem dep z a.F) K.π →
      a.MatrixLinearNs310 (convexMeasureDef_344 A g ((V.x s t).step l)) (a.abs_sum_eq_lem_10 z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.MatrixLinearNs310 (convexMeasureDef_344 A g ((V.x s t).step l)) (a.abs_sum_eq_lem_10 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := V.core_arithmetic_prop_lem_3434 hR hK hw.1 hoff
    refine ⟨V.core_arithmetic_prop_lem_2328 hS hK h_eq_hyp_9522 l hw hrp, fun hle => V.core_arithmetic_prop_lem_2328 hS hK h_eq_hyp_9522 l hw ?_⟩
    have h₀ := (hF K a.F z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hrp
    exact (hF K a.F 0 s t _ _ _ _ _ fun β => Or.inr rfl).2 h₀
  refine ⟨IsSumEqZeroPred6, fun x hx => ⟨(IsSumEqZeroPred6 (a.mv x.y) x.y x.s x.t _ hx.2 (a.prop_fld_1470 x.y hx.1)).1, ?_⟩⟩
  have hrp := V.core_arithmetic_prop_lem_3434 hR hK hx.2.1 (a.prop_fld_1470 x.y hx.1)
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

end Arithmetic2.E.CoreArithmeticNs3364
