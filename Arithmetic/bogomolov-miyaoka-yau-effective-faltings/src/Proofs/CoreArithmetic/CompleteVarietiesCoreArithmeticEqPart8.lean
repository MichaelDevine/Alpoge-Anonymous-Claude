import Proofs.CoreArithmetic.CompleteVarietiesCoreArithmeticStruct526
import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEqPart24
import Proofs.CoreArithmetic.EffectiveFormComputableEq994
import Proofs.SchemesCurves.SchemeSettingMatrixDetSum
import Proofs.MatrixLinear.SchemeSettingSchemesCurvesEq
import Proofs.SchemesCurves.SchemeSettingSchemesCurvesEq
import Proofs.ArtinGalois.SchemeSettingArtinGaloisEq

namespace Arithmetic2.CompleteVarieties
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.SchemeSetting

theorem core_arithmetic_eq_lem_13762 : CoreArithmeticStruct526 where
  wedge := matrix_det_sum_eq_lem_20
  evaluation := matrix_linear_eq_lem_948
  basis := schemes_curves_eq_lem_320
  contDef_14 := artin_galois_eq_lem_9918
  dual := MatrixLinearNs2526.mvpoly_poly_eq_lem_608
  combinatorics_graph_eq_lem_5172 := HeightTransfer.combinatorics_graph_eq_lem_5880
  transfer := HeightTransfer.artin_galois_eq_lem_5012
  sections := V.Bounded2.ExplicitInequalities.artin_galois_eq_lem_434
  prime_eq_of_computable_lem_2 := linear_recurrence_eq_lem_118

theorem core_arithmetic_le_lem_560 (s : CoreArithmeticNs908) : ExplicitInequalities :=
  core_arithmetic_prop_lem_242 core_arithmetic_eq_lem_13762 s Variants.PolynomialRingsNs966.CoreArithmeticNs1848.core_arithmetic_eq_lem_18332 Variants.PolynomialRingsNs966.CoreArithmeticNs1848.core_arithmetic_eq_lem_10502

theorem core_arithmetic_le_lem_6440 (g : ℕ) : coreArithmeticDef_2840 g ≤ ack 16 (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have zmod_exists_lem_60 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have all : ∀ i b, jump^[i] MatrixLinearNs768.coreArithmeticDef_2840 b ≤ (ack (13 + i))^[5] b := fun i => by
    induction i with
    | zero => exact zmod_exists_lem_60 _ (ack_mono_right 13) step
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc]
      exact combinatorics_graph_le_lem_828 (by omega) ih
  rw [Nat.add_comm g]
  exact (all 2 g).trans (abs_le_lem_322 15 5 g)

end Arithmetic2.CompleteVarieties
