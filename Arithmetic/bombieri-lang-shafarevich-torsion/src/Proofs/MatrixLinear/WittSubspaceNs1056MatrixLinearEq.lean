import Proofs.MatrixLinear.WittSubspaceNs1056SubmodulePrime10
import Proofs.WittSubspace.WittSubspaceNs1056WittSubspaceMem

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 (IsSubmoduleAbsWittExistsPred wittSubspaceDef_772 wittSubspaceDef_568 IsCoeffNatDegTotDegLePred wittSubspaceDef_852 wittSubspaceDef_242 IsCardLePred44 absDef_528)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (wittMvpolyPolyDef_10)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.WittSubspaceNs244 (witt_subspace_mem_lem_182 witt_subspace_mem_of_submodule_lem_22 witt_subspace_mem_lem_394 witt_subspace_mem_lem_518 witt_subspace_mem_of_submodule_lem_24 witt_subspace_le_lem_780)

private theorem matrix_linear_eq_lem_13646 (q r s l m κ : ℕ) (τ : CoreArithmeticNs2806 r → ℝ) :
    absDef_528 1 q r s l m κ (τ ∘ mvpolyPolyAbsDef_48 r) 0 =
      (wittSubspaceDef_772 q s l m + IsCoeffNatDegTotDegLePred s l m) * wittSubspaceDef_260 q r τ - wittSubspaceDef_568 r s l m * τ CoreArithmeticNs2806.beta := by
  simp only [absDef_528, Arithmetic2.WittSubspaceNs82.wittSubspaceDef_260, wittSubspaceDef_260, Function.comp_apply, Nat.cast_one, one_mul]
  rfl

theorem matrix_linear_eq_lem_1334 : IsMvpolyPolyPrimeLePred58 := by
  intro h_step_hyp_42678 h_step_hyp_45034 h_eq_hyp_5814 h_step_hyp_25156 h_step_hyp_19804 q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ hh hδ h_step_hyp_40868 τ hτ
  obtain ⟨-, hS2, -⟩ := witt_subspace_le_lem_780 (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, ArtinGaloisNs1088, A, h1, h2⟩ := h_step_hyp_19804 h_step_hyp_42678 h_step_hyp_45034 h_eq_hyp_5814 h_step_hyp_25156 q s l m κ r k hq hr hl hk p (MatrixLinearNs370.AlgClosureLoc6 p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ h_step_hyp_40868
  have hc : 16 * wittMvpolyPolyDef_10 q r s l m κ ≤ IsCardLePred44 1 q r s l m κ := by unfold wittMvpolyPolyDef_10; omega
  have h_eq_hyp_9468 : (4 * wittMvpolyPolyDef_10 q r s l m κ : ℝ) ≤ k := by exact_mod_cast (show 4 * wittMvpolyPolyDef_10 q r s l m κ ≤ k by omega)
  have hN : (2 * wittMvpolyPolyDef_10 q r s l m κ : ℝ) + wittSubspaceDef_568 r s l m + κ ≤ ((IsCardLePred44 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * wittMvpolyPolyDef_10 q r s l m κ + wittSubspaceDef_568 r s l m + κ ≤ IsCardLePred44 1 q r s l m κ / 2 by omega)
  have h_step_hyp_29500 : ∀ j, ArtinGaloisNs1088 j ∈ submodulePrimeDef_10 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, h_step_hyp_3828, hlead⟩ := h2 j
    refine witt_subspace_mem_of_submodule_lem_24 (j := 0) (γ := absDef_528 1 q r s l m κ (τ ∘ mvpolyPolyAbsDef_48 r))
      (witt_subspace_mem_lem_182 hd (by linarith)) ?_ fun _ => witt_subspace_mem_of_submodule_lem_22 le_sup_left (witt_subspace_mem_lem_394 h_eq_hyp_9468) hlead
    rw [matrix_linear_eq_lem_13646]
    exact h_step_hyp_3828 τ hτ
  have hy : IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m *
        aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h) =
      mvpolyPolyDef_868 p (MatrixLinearNs370.AlgClosureLoc6 p) r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m *
        IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, mvpolyPolyDef_868 p (MatrixLinearNs370.AlgClosureLoc6 p) r m CoreArithmeticNs2806.beta ^ wittSubspaceDef_568 r s l m * ArtinGaloisNs1088 j * A j)]
  refine add_mem (witt_subspace_mem_of_submodule_lem_22 le_sup_right (witt_subspace_mem_lem_394 (by linarith)) h1) (Submodule.sum_mem _ fun j _ => ?_)
  rw [show mvpolyPolyDef_868 p (MatrixLinearNs370.AlgClosureLoc6 p) r m CoreArithmeticNs2806.beta ^ wittSubspaceDef_568 r s l m * ArtinGaloisNs1088 j * A j =
    ArtinGaloisNs1088 j * (mvpolyPolyDef_868 p (MatrixLinearNs370.AlgClosureLoc6 p) r m CoreArithmeticNs2806.beta ^ wittSubspaceDef_568 r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (h_step_hyp_29500 j))
    (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (witt_subspace_mem_lem_518 m CoreArithmeticNs2806.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
