import Proofs.CoreArithmetic.ConeCoreArithmetic132
import Proofs.CoreArithmetic.ConeCoreArithmetic2590
import Proofs.CoreArithmetic.PolynomialRingsNs966CoreArithmetic2590
import Proofs.CoreArithmetic.DivisorialModelsCoreArithmetic2590
import Proofs.CoreArithmetic.EffectiveFormComputableEq994
import Proofs.ArtinGalois.HeightTransferComputableDvd4
import Proofs.AbelianHeights.HeightTransferAbelianHeightsEq
import Proofs.ArtinGalois.HeightTransferPolynomialRingsEq
import Proofs.AbelianHeights.HeightTransferAbelianHeightsEqPart2
import Proofs.AbelianHeights.HeightTransferConvexMeasureEq
import Proofs.AbelianHeights.HeightTransferIdeal306

namespace Arithmetic2.HeightTransfer

open V.EffectiveForm MilnorWood MilnorWood.PolynomialRingsNs966

theorem polynomial_rings_eq_lem_6386 {G₀ G : ℕ → ℕ} (h₀ : CoreArithmeticNs3170 G) (h_le_hyp_12506 : ∀ b, G₀ b ≤ G b) (v : DivisorialModels.IsMvpolyPolyLogHeightLePred6 G₀) :
    CoreArithmeticNs3494 (jump^[11] G) fun H => IsMvpolyPolyLogHeightExistsPred2 H ∧ IsMvpolyPolyExistsPred86 H := by
  have t := witt_subspace_prop_of_witt_mvpoly_lem_78 (h₀.abs_le_lem_2052 3) fun _ h => core_arithmetic_eq_lem_17696 _ _ ⟨h₀, h⟩
  have le := fun b => ((h_le_hyp_12506 b).trans (h₀.core_arithmetic_le_lem_2706 0 3 b)).trans ((h₀.abs_le_lem_2052 3).core_arithmetic_le_lem_3312 b)
  have h_step_hyp_19636 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[11] G = f (f (f (f (f (f (f (f (f^[3] G)))))))) := fun _ => rfl
  rw [h_step_hyp_19636]
  generalize jump (jump^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.jump.jump.jump.jump
  have up := fun b => (((h₄.core_arithmetic_le_lem_3312 b).trans (h₄.jump.core_arithmetic_le_lem_3312 b)).trans (h₄.jump.jump.core_arithmetic_le_lem_3312 b)).trans
    (h₄.jump.jump.jump.core_arithmetic_le_lem_3312 b)
  have small := Cone.core_arithmetic_prop_lem_238 t PolynomialRingsNs966.core_arithmetic_prop_lem_2590 Cone.core_arithmetic_prop_lem_2590
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := (((t.witt_subspace_eq_of_mvpoly_poly_lem_350.next h₄).next h₄.jump).next h₄.jump.jump).next h₄.jump.jump.jump
  generalize jump (jump (jump (jump H))) = K at h₈ up small witt_subspace_eq_of_mvpoly_poly_lem_350
  have sum_eq_lem_636 := h₈.core_arithmetic_eq_lem_22326 0 fun _ h => abelian_heights_eq_lem_1726 G₀ _ _ (fun b => (le b).trans (up b)) h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₈ 0) v
  have matrix_linear_le_lem_2338 := h₈.core_arithmetic_eq_lem_22326 1 fun _ h => artin_galois_eq_lem_2762 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₈ 1) (small.at h₈ 1)
  have core_arithmetic_eq_lem_15206 := (h₈.core_arithmetic_eq_lem_22326 2 fun _ h => abelian_heights_eq_lem_3134 _ _ h (sum_eq_lem_636.at h₈ 2) (matrix_linear_le_lem_2338.at h₈ 2)).next h₈
  have h₉ := h₈.jump
  have h_eq_hyp_8590 := (witt_subspace_eq_of_mvpoly_poly_lem_350.next h₈).at h₉ 0
  have tr := h₉.jump.core_arithmetic_eq_lem_22326 0 fun _ h => abelian_heights_eq_lem_2468 _ _ _ h₉ h h_eq_hyp_8590
    (CoreArithmeticNs1490 _ _ (MatrixLinearNs1574 t.lift t.etale t.dual t.ext _ h₉ h_eq_hyp_8590)) (core_arithmetic_eq_lem_15206.at h₉ 0)
  exact fun H' h => ⟨((core_arithmetic_eq_lem_15206.next h₉).next h₉.jump) H' h, (tr.next h₉.jump) H' h⟩

theorem schemes_curves_prop_lem_20 : ExplicitInequalities := by
  have eq : const = jump^[11] DivisorialModels.linearRecurrenceDef_166 := by
    rw [const, DivisorialModels.linearRecurrenceDef_166, V.MatrixLinearNs768.coreArithmeticDef_2614, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (jump^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact linear_recurrence_eq_lem_118 _ ih
  have h := polynomial_rings_eq_lem_6386 (G := DivisorialModels.linearRecurrenceDef_166) (Variants.PolynomialRingsNs966.CoreArithmeticNs1848.core_arithmetic_eq_lem_10502.1.abs_le_lem_2052 3) (fun _ => le_rfl)
    DivisorialModels.schemes_curves_prop_lem_20.2.2.1
  rw [ExplicitInequalities, eq]
  exact ⟨all _ DivisorialModels.schemes_curves_prop_lem_20.2.1 11, h _ fun _ => le_rfl⟩

end Arithmetic2.HeightTransfer
