import Proofs.CoreArithmetic.PolynomialRingsNs264CoreArithmeticExists
import Proofs.CombinatoricsGraph.PolynomialRingsNs264SumProdEq
import Proofs.WittSubspace.PolynomialRingsNs264WittSubspaceMvpoly
import Proofs.PolynomialRings.PolynomialRingsNs264PolynomialRingsLt
import Proofs.AbelianHeights.PolynomialRingsNs264AbelianHeightsLe
import Proofs.PolynomialRings.PolynomialRingsNs264WittSubspaceMvpoly
import Proofs.AbelianHeights.PolynomialRingsNs264LogHeightLe
import Proofs.AbelianHeights.PolynomialRingsNs264AbelianHeightsEq
import Proofs.AbelianHeights.PolynomialRingsNs858AbelianHeights252
import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEqPart24
import Proofs.CoreArithmetic.SchemeSettingCoreArithmetic1382

namespace Arithmetic2.CoreArithmeticNs676
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.SchemeSetting Arithmetic2.PolynomialRingsNs858 Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848

theorem core_arithmetic_eq_lem_13762 : PolynomialRingsNs858.CoreArithmeticStruct526 where
  pole := MatrixLinearNs2526.mvpoly_poly_inj_eq_lem_32
  dual := MatrixLinearNs2526.mvpoly_poly_eq_lem_608
  ext := MatrixLinearNs2526.artin_galois_eq_lem_1400
  combinatorics_graph_eq_lem_5172 := HeightTransfer.combinatorics_graph_eq_lem_5880
  root := HeightTransfer.polynomial_rings_eq_lem_4346
  minpoly := HeightTransfer.artin_galois_eq_lem_380
  factor := HeightTransfer.combinatorics_graph_eq_lem_1848
  core_arithmetic_prop_lem_1492 := HeightTransfer.combinatorics_graph_eq_lem_2596 CoreArithmeticNs144.core_arithmetic_eq_lem_23980 CoreArithmeticNs144.val_eq_lem_372 CoreArithmeticNs144.IsNormExistsPred96
  prime_eq_of_computable_lem_2 := linear_recurrence_eq_lem_118

theorem core_arithmetic_le_lem_1514 (i g : ℕ) : jump^[i] coreArithmeticDef_2840 g ≤ ack (14 + i) (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have zmod_exists_lem_60 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have all : ∀ b, jump^[i] coreArithmeticDef_2840 b ≤ (ack (13 + i))^[5] b := by
    induction i with
    | zero => exact zmod_exists_lem_60 _ (ack_mono_right 13) step
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc]
      exact combinatorics_graph_le_lem_828 (by omega) ih
  rw [Nat.add_comm g, show 14 + i = 13 + i + 1 by omega]
  exact (all g).trans (abs_le_lem_322 _ 5 g)

theorem core_arithmetic_le_lem_184 (g : ℕ) : polynomialRingsDef_126 g ≤ ack 17 (g + 5) := core_arithmetic_le_lem_1514 3 g

theorem core_arithmetic_le_lem_3028 (g : ℕ) : mvpolyPolyIdealDef_190 g ≤ ack 18 (g + 5) := by
  have h := core_arithmetic_le_lem_1514 (3 + 1) g
  rw [Function.iterate_succ_apply'] at h
  exact h

open PolynomialRingsNs264 in
theorem core_arithmetic_le_lem_3634 (s : WittSubspaceNs1034) : PolynomialRingsNs858.ExplicitInequalities ∧ IsComputableEqPred112 :=
  have l := core_arithmetic_exists_of_log_surj_lem HeightTransfer.combinatorics_graph_eq_lem_5880 HeightTransfer.artin_galois_eq_lem_5012 V.Bounded2.ExplicitInequalities.artin_galois_eq_lem_434 linear_recurrence_eq_lem_118
    combinatorics_graph_eq_lem_6170 witt_subspace_eq_lem_1654 polynomial_rings_lt_lem_84 abelian_heights_eq_lem_2846 polynomial_rings_eq_lem_3266 abelian_heights_eq_lem_2736 abelian_heights_eq_lem_3084
  have h := core_arithmetic_prop_lem_242 core_arithmetic_eq_lem_13762 s (l.1 core_arithmetic_eq_lem_18332) (l.2 core_arithmetic_eq_lem_10502) core_arithmetic_eq_lem_18332 core_arithmetic_eq_lem_10502
  ⟨h, core_arithmetic_eq_lem_24568 core_arithmetic_eq_lem_18332 core_arithmetic_eq_lem_10502 h⟩

theorem core_arithmetic_eq_lem_18944 (h : PolynomialRingsNs858.ExplicitInequalities) : AbcStatement.IsAbelianHeightsExistsPred188 ∧ AbcStatement.IsAbelianHeightsExistsPred258 ∧ AbcStatement.IsLogHeightFinrankExistsPred22 :=
  ⟨abelian_heights_prop_lem_252 _ h.1.2.2.1, abelian_heights_prop_lem_414 _ h.2.2.1, abelian_heights_prop_lem_624 _ h.1.2.2.2⟩

end Arithmetic2.CoreArithmeticNs676
