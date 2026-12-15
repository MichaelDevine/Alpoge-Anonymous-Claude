module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogCardSumPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExp2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSum48
public import Proofs.TensorLiouville.PlacedTensorLiouvilleEuclid2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart6
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCardAbsSum

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs552 CoreArithmeticNs1708

private theorem core_arithmetic_le_lem_2328 {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {X Y₁ Y₂ : Λ → Type}
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ}
    {T₂ : (∀ v, Y₂ v) → ℚ} {F : LogPlacedTensorCost Λ} (hF : F.IsTensorLiouvilleEqPred18) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0)
    {a β : ℕ} (h : CoreArithmeticNs2010 TensorLiouvilleNs156.tensorLiouvilleDef_2 S (tensorKronecker (tensorPower a T₁) (tensorPower β T₂))) :
    F.val (core_arithmetic_eq_lem_4396 S id) ≤ a * F.val (core_arithmetic_eq_lem_4396 T₁ id) + β * F.val (core_arithmetic_eq_lem_4396 T₂ id) := by
  rw [← F.pow, ← F.pow]
  exact (LogPlacedTensorCost.TensorLiouvilleNs16.le' hF ((h₁.1.tensorPower _).tensorKronecker (h₂.1.tensorPower _)) (core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_650 h₁.2 _) (core_arithmetic_ne_zero_lem_650 h₂.2 _)) h id).trans
    (F.tensor_liouville_le_lem_8 ..)

private theorem core_arithmetic_prop_of_log_card_lem_18 {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ} {ε e b c : ℝ}
    {L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ} (hL : MatrixLinearNs30 L e b) (h_sum_hyp_8 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hb : IsLogCardSumLePred4 ε m q) (hm : 0 < m) (hε : 0 ≤ ε) (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q))
    (hβ : IsCoreArithmeticLePred472 ε m q (ρ + 2) + 1 ≤ β) (F : Flat) (hF : F.IsTensorLiouvilleEqPred18)
    (hc₁ : ∀ D : (CoreArithmeticNs2748 → Q) → ℚ, (F.tensorLiouvilleDef_10 coreArithmeticDef_968).val (core_arithmetic_eq_lem_4396 (card_le_lem_4 m D) id) ≤ F.val (core_arithmetic_eq_lem_4396 D euclidDef_2) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u → (F.tensorLiouvilleDef_10 coreArithmeticDef_968).val (core_arithmetic_eq_lem_4396 (expDef_2 (IsAbsIffPred6 m) IsTensorLiouvilleLtPred6 u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (core_arithmetic_eq_lem_4396 (L 0) euclidDef_2) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, hint, hD0, hD⟩ := matrix_eq_lem_1502 (L 0)
  have h₁ : Integral (card_le_lem_4 m D) ∧ card_le_lem_4 m D ≠ 0 := ⟨tensor_liouville_ne_zero_lem_18 hint, tensor_liouville_ne_zero_lem_4 hm hD0⟩
  have h₂ := And.intro (core_arithmetic_ne_zero_lem_584 (E := IsAbsIffPred6 m) (len := IsTensorLiouvilleLtPred6) (ρ := Real.log (Fintype.card Q)))
    (core_arithmetic_ne_zero_lem_422 (len := IsTensorLiouvilleLtPred6) (ρ := Real.log (Fintype.card Q)) (core_arithmetic_ne_zero_lem_218 hm))
  have hle := core_arithmetic_prop_lem_74 hL h_sum_hyp_8 (fun h k hh => core_arithmetic_prop_of_sum_lem_52 hb hm hh hε hu L fun G y => (hD _ G y).ge) h₁ h₂ hε hm hβ
  have zmodDef_48 := core_arithmetic_le_lem_2328 (F := F.tensorLiouvilleDef_10 coreArithmeticDef_968) (LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_10 hF coreArithmeticDef_968) h₁ h₂ hle
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := log_card_le_lem_2 (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  have h1 := mul_le_mul_of_nonneg_left (hc₁ D) (2 * m + 1).cast_nonneg
  have h2 := mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) β.cast_nonneg
  rw [hD] at h1
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at polynomial_rings_le_of_mvpoly_poly_lem_152
  push_cast at *
  linarith

theorem log_card_abs_le_lem_4 (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.IsTensorLiouvilleEqPred18 → ∀ (D : (CoreArithmeticNs2748 → Q) → ℚ) (Z : (CoreArithmeticNs2748 → Q) → ℤ),
      (∀ z, |(coreArithmeticDef_1280 Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (core_arithmetic_eq_lem_4396 D euclidDef_2) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1 with hρ
  set ε' := ε / (10 * (ρ + 2 : ℕ)) with hε'
  have hε0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, h_step_hyp_14292⟩ := ((log_card_sum_le_lem_80 hε0).and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (7 / ε)))).exists
  obtain ⟨c, hc⟩ := witt_subspace_prop_lem_4 hm
  set β := ⌈IsCoreArithmeticLePred472 ε' m q (ρ + 2) + 1⌉₊
  have diff_on_diff_exists_lem_8 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (2 * 3 ^ (ρ + 2))).and
    ((diff_on_diff_exists_lem_8.eventually_ge_atTop (Real.log 2 / ε')).and (diff_on_diff_exists_lem_8.eventually_ge_atTop ((2 * m + 1 + β) * c))))
  refine ⟨q₀, fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  obtain ⟨hcard, h_step_hyp_49442, hconst⟩ := hq₀ _ hQ
  have h_le_hyp_5894 : 2 ≤ Fintype.card Q := (Nat.le_mul_of_pos_right 2 (by positivity)).trans hcard
  have : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have hD' : ∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ ⌈K⌉₊ := fun z => (hD z).trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_two.trans h_le_hyp_5894) (Nat.le_ceil K)
  have key := core_arithmetic_prop_of_log_card_lem_18 (card_prop_of_abs_lem_4 h_le_hyp_5894 hE hD') (exp_le_lem_82 (by exact_mod_cast hcard)) hb hm hε0.le
    ((div_le_iff₀' hε0).1 h_step_hyp_49442) (Nat.le_ceil _) F hF ((hc F).1 Q) (hc F).2
  have val_fld_5152 : F.val (core_arithmetic_eq_lem_4396 (IsCardAbsSumLePred2 D Z 0) euclidDef_2) = F.val (core_arithmetic_eq_lem_4396 D euclidDef_2) := F.smul two_ne_zero D euclidDef_2
  have h_step_hyp_42784 : IsCoreArithmeticLePred472 ε' m q (ρ + 2) = (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) - 8 * m + ε * m := by
    rw [IsCoreArithmeticLePred472, hε']
    field_simp
    ring
  have hβ : (β : ℝ) ≤ IsCoreArithmeticLePred472 ε' m q (ρ + 2) + 2 :=
    (Nat.ceil_lt_add_one (add_nonneg (core_arithmetic_le_lem_6084 hε0.le (by omega)) zero_le_one)).le.trans_eq (by ring)
  have hu : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [val_fld_5152, ← hρ] at key
  generalize Real.log (Fintype.card Q) = u at *
  have h1 := mul_le_mul_of_nonneg_right hβ hu
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 h_step_hyp_14292) hu
  rw [h_step_hyp_42784] at h1
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  linarith [mul_nonneg hε.le hu]

end PlacedTensorLiouville
