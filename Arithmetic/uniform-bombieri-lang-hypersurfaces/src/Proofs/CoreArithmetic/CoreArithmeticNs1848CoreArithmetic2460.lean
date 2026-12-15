module
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEq
public import Proofs.AbelianHeights.ExplicitInequalitiesWittSubspaceMvpoly
public import Proofs.ArtinGalois.ExplicitInequalitiesAbelianHeights178
public import Proofs.AbelianHeights.ExplicitInequalitiesAbelianHeightsLe
public import Proofs.ArtinGalois.FieldAbsLe1902Part2
public import Proofs.AbelianHeights.EffectiveFormLogHeightFinrank
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.Bounded2.ExplicitInequalities

namespace CoreArithmeticNs514

theorem core_arithmetic_prop_lem_2460 {G H : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (j : ℕ) (hH : ∀ b, jump^[j + 1] G b ≤ H b) :
    Lift (jump^[j] G) H := by
  refine ⟨hG.abs_le_lem_2052 j, fun b => ?_⟩
  have h := (hG.abs_le_lem_2052 j).core_arithmetic_le_lem_926 (i := 1) (by norm_num) b
  rw [pow_one] at h
  rw [Function.iterate_succ_apply'] at hH
  exact h.trans (hH b)

end CoreArithmeticNs514

open CoreArithmeticNs514 in
theorem core_arithmetic_eq_lem_18316 (size : IsCoreArithmeticEqPred2182) (all : IsCoreArithmeticEqPred2134) : CoreArithmeticNs514 := by
  intro G hG hC G' hG'
  have h_step_hyp_1576 : PolynomialRingsNs10.CoreArithmeticNs134 (jump^[5] G) := size G hG hC _ fun b => hG.core_arithmetic_le_lem_2706 3 2 b
  have h_step_hyp_12054 : PolynomialRingsNs10.CoreArithmeticNs134 (jump^[6] G) := size G hG hC _ fun b => hG.core_arithmetic_le_lem_2706 3 3 b
  have point : Field.IsMvpolyPolyExistsPred206 (jump^[6] G) := Field.artin_galois_mem_lem_264 _ _ (core_arithmetic_prop_lem_2460 hG 5 fun _ => le_rfl) h_step_hyp_1576
  have quot : IsSumLePred28 (jump^[5] G) := finrank_lt_lem_22 _ _ (core_arithmetic_prop_lem_2460 hG 4 fun _ => le_rfl)
  have root : Lang.AbelianHeightsNs158 (jump^[6] G) := mvpoly_poly_exists_lem_202 _ _ (core_arithmetic_prop_lem_2460 hG 5 fun _ => le_rfl) quot
  have sections : Lang.IsMvpolyPolyLogHeightExistsPred46 (jump^[7] G) :=
    artin_galois_eq_lem_434 _ _ (core_arithmetic_prop_lem_2460 hG 6 fun _ => le_rfl) h_step_hyp_12054 point root
  have core_arithmetic_eq_of_log_lem_2 : MatrixLinearNs1126 (jump^[7] G) (wittSubspaceDef_390 (jump^[7] G)) := (all G hG hC _ fun _ => le_rfl).2.2.2.2.2
  exact abelian_heights_eq_lem_2516 _ _ (core_arithmetic_prop_lem_2460 hG 7 hG') sections core_arithmetic_eq_of_log_lem_2

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
