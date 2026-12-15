import Proofs.CoreArithmetic.PolynomialRingsNs264CoreArithmetic1022
import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEqPart24
import Proofs.CoreArithmetic.Closed2CoreArithmeticEq
import Proofs.CoreArithmetic.EffectiveFormComputableEq994
import Proofs.CoreArithmetic.AbelianHeightsStateNsSchemesCurves20

namespace Arithmetic2.CoreArithmeticNs342
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848 Arithmetic2.PolynomialRingsNs264

theorem tendsto_norm_exists_lem : IsWittSubspaceEqPred4 := core_arithmetic_prop_lem_1022 HeightTransfer.combinatorics_graph_eq_lem_5880 HeightTransfer.artin_galois_eq_lem_5012 V.Bounded2.ExplicitInequalities.artin_galois_eq_lem_434
  linear_recurrence_eq_lem_118 core_arithmetic_eq_lem_18332

theorem core_arithmetic_eq_lem_20108 : MatrixLinearNs1664 := core_arithmetic_prop_lem_1570 HeightTransfer.combinatorics_graph_eq_lem_5880 HeightTransfer.artin_galois_eq_lem_5012 V.Bounded2.ExplicitInequalities.artin_galois_eq_lem_434
  linear_recurrence_eq_lem_118 core_arithmetic_eq_lem_10502

theorem core_arithmetic_eq_lem_17060 : IsComputableEqPred48 := core_arithmetic_prop_lem_656 AbelianHeightsStateNs.schemes_curves_prop_lem_20 AbelianHeightsStateNs.abelian_heights_eq_lem_114 VojtaEffective.Closed2.core_arithmetic_eq_lem_24926

theorem core_arithmetic_le_lem_458 (g : ℕ) : coreArithmeticDef_2072 g ≤ ack 15 (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have mono := ack_mono_right 13
  have zmod_exists_lem_60 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  rw [Nat.add_comm]
  exact (combinatorics_graph_le_lem_828 (G := coreArithmeticDef_2840) (m := 13) (by norm_num) (zmod_exists_lem_60 _ mono step) g).trans (abs_le_lem_322 14 5 g)

end Arithmetic2.CoreArithmeticNs342
