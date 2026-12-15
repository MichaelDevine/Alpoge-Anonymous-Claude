module
public import Proofs.WittSubspace.CoreArithmeticNs156WittSubspaceNs630
import Proofs.WittSubspace.WittSubspaceNs404Matrix228Part2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem matrix_linear_eq_lem_13746 (hL : PolynomialRingsNs674) (hD : IsPrimeEqPred82) : IsWittSubspaceEqPred264 := by
  intro q c m l hc p _ K _ _ _ θ r T hr hT
  obtain ⟨P, hP⟩ := hc p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (fun v => matrixDef_690 (θ v))
  obtain ⟨Q, rfl⟩ := WittSubspaceNs404.combinatorics_graph_iff_lem_18 hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have val_fld_2864 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), ?_⟩
  simp only [IsWittSubmoduleWittLePred2, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨supp_iff_lem_50.2 fun a ha => ?_, fun v e he matrix_linear_eq_lem_4016 => ?_⟩
  · have hinj : Function.Injective fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hP.deg _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [hD, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · simp only [wittSubmoduleWittDef, Submodule.mem_iInf, Submodule.mem_comap]
    intro I
    refine (mem_restrictSupport_iff K).2 fun a ha => ?_
    have h := hL p K m q θ _ _ _ Q hP v e (Nat.not_dvd_of_pos_of_lt he (matrix_linear_eq_lem_4016.trans_lt hr)) I a ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg val_fld_2864 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change _ ≤ _
    rw [WittSubspaceNs404.witt_subspace_eq_lem_3048, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
