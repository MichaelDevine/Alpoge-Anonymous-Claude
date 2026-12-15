module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart10
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3170CoreArithmeticLe

@[expose] public section

noncomputable section

open NumberField Polynomial
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

theorem core_arithmetic_le_lem_2956 {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b n r : ℕ}
    (hn : n ≤ b) (hr : r ≤ b) {E : F[X][Y]} (hE : (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size E ≤ b) :
    (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size (absDef_494 r (natDegDef_2 r (derivDef_84 n E))) ≤ jump^[2] G b ∧
      ∀ a, (coreArithmeticDef_1356 F J).size (absDef_94 r (natDegDef_2 r (derivDef_84 n E)) a) ≤ jump^[2] G b := by
  have hd : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size (derivDef_84 n E) ≤ G^[9] b :=
    (coreArithmeticDef_1356 F J).linear_recurrence_le_lem_50 hG (hG.core_arithmetic_le_lem_78 0 hn) hE
  have hm : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size (natDegDef_2 r (derivDef_84 n E)) ≤ G^[9 + 8] b :=
    core_arithmetic_le_lem_4472 hG (hG.core_arithmetic_le_lem_78 9 hr) hd
  have hH : CoreArithmeticNs3170 (jump^[1] G) := hG.abs_le_lem_2052 1
  have hm' : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size (natDegDef_2 r (derivDef_84 n E)) ≤ (jump^[1] G)^[1] b :=
    hG.core_arithmetic_le_lem_386 (by norm_num) hm
  have hr' : r ≤ (jump^[1] G)^[1] b := hH.core_arithmetic_le_lem_78 1 hr
  obtain ⟨h₁, h₂⟩ := IsSubadditiveTensorNorm.linear_recurrence_le_lem_92 (coreArithmeticDef_1356 F J) hG log_le_lem_226 hr' hm'
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {x : ℕ}, x ≤ jump G ((jump^[1] G)^[1] b) → x ≤ jump^[2] G b := fun hx =>
    hG.core_arithmetic_le_lem_1664 (k := 1) (n := 2) (by norm_num) (hG.core_arithmetic_le_lem_6656 (k := 1) (l := 1) (i := 1) le_rfl hx)
  exact ⟨mvpoly_poly_ideal_exists_lem_42 h₁, fun a => mvpoly_poly_ideal_exists_lem_42 (h₂ a)⟩

end Arithmetic2.CurveReduction
